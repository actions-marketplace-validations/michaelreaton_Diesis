// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Numerics;
using System.Text;
using System.Text.Json;

namespace Diesis.LeanAgreement;

/// <summary>
/// What a field of a declaration holds. The fields are not listed anywhere here: they are the ones of the file, so a
/// field that a new version of Lean adds is written, read and changed without a line of code.
/// </summary>
internal abstract record Value
{
    /// <summary>Every field inside, with its path and the value that has something else there.</summary>
    public virtual IEnumerable<(string Path, Value Here, Func<Value, Value> Put)> Places() => [("", this, static other => other)];

    public Value Map(Func<string, Value, Value> change, string key = "") => this switch
    {
        Fields fields => new Fields([.. fields.All.Select(field => (field.Key, field.Value.Map(change, field.Key)))]),
        Items items => new Items([.. items.All.Select(item => (Fields)item.Map(change))]),
        _ => change(key, this),
    };
}

internal sealed record NameValue(Name Name) : Value;
internal sealed record NameList(Name[] Names) : Value;
internal sealed record TermValue(Term Term) : Value;
internal sealed record NumberValue(BigInteger Number) : Value;

/// <summary>Anything else, as it stands in the file: true, "safe", {"regular":3}.</summary>
internal sealed record Word(string Json) : Value;

internal sealed record Fields((string Key, Value Value)[] All) : Value
{
    public Value? this[string key] => All.FirstOrDefault(field => field.Key == key).Value;

    public Fields With(string key, Value value)
        => new([.. All.Select(field => field.Key == key ? (key, value) : field)]);

    public override IEnumerable<(string Path, Value Here, Func<Value, Value> Put)> Places()
        => base.Places().Concat(All.SelectMany(field => field.Value.Places().Select(place => (
            place.Path.Length == 0 ? field.Key : place.Path[0] == '[' ? field.Key + place.Path : field.Key + "." + place.Path,
            place.Here, (Func<Value, Value>)(other => With(field.Key, place.Put(other)))))));
}

internal sealed record Items(Fields[] All) : Value
{
    public Items With(int i, Fields item)
    {
        Fields[] all = [.. All];
        all[i] = item;
        return new(all);
    }

    public override IEnumerable<(string Path, Value Here, Func<Value, Value> Put)> Places()
        => base.Places().Concat(All.SelectMany((item, i) => item.Places().Select(place => (
            place.Path.Length == 0 ? "[]" : "[]." + place.Path,
            place.Here, (Func<Value, Value>)(other => With(i, (Fields)place.Put(other)))))));
}

/// <summary>One record of the file. <see cref="Kind"/> is its key: axiom, def, thm, opaque, quot or inductive.</summary>
internal sealed record Declaration(string Kind, Fields Body)
{
    /// <summary>The names it declares. A family declares its types, constructors and recursors.</summary>
    public IEnumerable<Name> Names => NamesWithPlaces.Select(static x => x.Name);

    public IEnumerable<(string Path, Name Name)> NamesWithPlaces => Body.Places().Where(static place => IsNameOfItsOwn(place.Path))
        .Select(static place => (place.Path, ((NameValue)place.Here).Name));

    public Name Name => ((Body["name"] ?? (Body["types"] as Items)?.All.FirstOrDefault()?["name"]) as NameValue)?.Name ?? Name.Anonymous;

    public IEnumerable<Term> Terms => Body.Places().Select(static place => place.Here).OfType<TermValue>().Select(static t => t.Term);

    private static bool IsNameOfItsOwn(string path) => path == "name" || path.EndsWith("].name", StringComparison.Ordinal);

    public Declaration MapTerms(Func<Term, Term> change)
        => this with { Body = (Fields)Body.Map((_, value) => value is TermValue t ? new TermValue(change(t.Term)) : value) };

    /// <summary>A declaration of the model's kind with this one's own fields, as far as it has them.</summary>
    public Declaration As(Declaration model)
        => new(model.Kind, new([.. model.Body.All.Select(field => (field.Key, Body[field.Key] ?? field.Value))]));

    /// <summary>Other names for constants, where they are declared and where they are used.</summary>
    public Declaration Rename(Func<Name, Name> names)
    {
        var known = new Dictionary<Term, Term>();
        return this with
        {
            Body = (Fields)Body.Map((key, value) => value switch
            {
                NameValue name => new NameValue(names(name.Name)),
                NameList list when key != "levelParams" => new NameList([.. list.Names.Select(names)]),
                TermValue term => new TermValue(term.Term.RenameConstants(names, known)),
                _ => value,
            }),
        };
    }

    /// <summary>Other names for universe parameters, with every use, in one record or a whole family.</summary>
    public static Fields RenameLevels(Fields fields, Func<Name, Name> names) => (Fields)fields.Map((key, value) => value switch
    {
        NameList list when key == "levelParams" => new NameList([.. list.Names.Select(names)]),
        TermValue term => new TermValue(term.Term.MapLevels(level => level.Rename(names))),
        _ => value,
    });

    public override string ToString() => Kind + " " + Show(Body);

    private static string Show(Value value) => value switch
    {
        Fields fields => "{" + string.Join(", ", fields.All.Select(field => field.Key + ": " + Show(field.Value))) + "}",
        Items items => "[" + string.Join(", ", items.All.Select(Show)) + "]",
        NameValue name => name.Name.ToString(),
        NameList list => "[" + string.Join(", ", (object[])list.Names) + "]",
        TermValue term => term.Term.ToString(),
        NumberValue number => number.Number.ToString(),
        _ => ((Word)value).Json,
    };
}

/// <summary>An export file: its header line and its declarations, with the numbers of names and terms resolved.</summary>
internal sealed record ExportFile(string Header, Declaration[] Declarations)
{
    private static readonly HashSet<string> s_names = ["name", "induct", "ctor", "typeName"];
    private static readonly HashSet<string> s_nameLists = ["levelParams", "all"];
    private static readonly HashSet<string> s_terms = ["type", "value", "rhs"];
    private static readonly string[] s_termKeys =
        ["bvar", "sort", "const", "app", "lam", "forallE", "letE", "proj", "natVal", "strVal", "byteArrayVal", "mdata"];

    public ExportFile With(IEnumerable<Declaration> declarations) => this with { Declarations = [.. declarations] };

    public ExportFile With(int i, Declaration declaration)
    {
        Declaration[] all = [.. Declarations];
        all[i] = declaration;
        return With(all);
    }

    public static ExportFile Read(string text)
    {
        string header = "";
        List<Name> names = [Name.Anonymous];
        List<Level> levels = [Level.Zero];
        List<Term> terms = [];
        List<Declaration> declarations = [];
        foreach (string line in text.Split('\n', StringSplitOptions.RemoveEmptyEntries))
        {
            using JsonDocument document = JsonDocument.Parse(line);
            JsonElement record = document.RootElement;
            if (record.TryGetProperty("meta", out _)) header = line;
            else if (record.TryGetProperty("in", out _)) names.Add(ReadName(record));
            else if (record.TryGetProperty("il", out _)) levels.Add(ReadLevel(record));
            else if (record.TryGetProperty("ie", out _)) terms.Add(ReadTerm(record));
            else
            {
                JsonProperty body = record.EnumerateObject().First();
                declarations.Add(new(body.Name, ReadFields(body.Value, body.Name)));
            }
        }
        return new(header, [.. declarations]);

        Name ReadName(JsonElement record) => record.TryGetProperty("str", out JsonElement s)
            ? names[Int(s.GetProperty("pre"))].Then(s.GetProperty("str").GetString()!)
            : names[Int(record.GetProperty("num").GetProperty("pre"))].Then(Big(record.GetProperty("num").GetProperty("i")));

        Level ReadLevel(JsonElement record)
        {
            if (record.TryGetProperty("succ", out JsonElement of)) return Level.Succ(levels[Int(of)]);
            if (record.TryGetProperty("param", out of)) return new(LevelKind.Param, Parameter: names[Int(of)]);
            LevelKind kind = record.TryGetProperty("max", out of) ? LevelKind.Max : LevelKind.IMax;
            if (kind == LevelKind.IMax) of = record.GetProperty("imax");
            return new(kind, levels[Int(of[0])], levels[Int(of[1])]);
        }

        Term ReadTerm(JsonElement record)
        {
            var kind = (TermKind)Array.FindIndex(s_termKeys, key => record.TryGetProperty(key, out _));
            JsonElement body = record.GetProperty(s_termKeys[(int)kind]);
            Term Part(string key) => terms[Int(body.GetProperty(key))];
            Name NameOf(string key) => names[Int(body.GetProperty(key))];
            return kind switch
            {
                TermKind.Variable => Term.Variable(Big(body)),
                TermKind.Sort => Term.Sort(levels[Int(body)]),
                TermKind.Constant => Term.Constant(NameOf("name"),
                    [.. body.GetProperty("us").EnumerateArray().Select(level => levels[Int(level)])]),
                TermKind.Apply => Term.Apply(Part("fn"), Part("arg")),
                TermKind.Let => new(kind, [Part("type"), Part("value"), Part("body")], NameOf("name"),
                    text: body.GetProperty("nondep").GetRawText()),
                TermKind.Projection => new(kind, [Part("struct")], NameOf("typeName"), number: Big(body.GetProperty("idx"))),
                TermKind.Number => new(kind, number: BigInteger.Parse(body.GetString()!)),
                TermKind.String or TermKind.Bytes => new(kind, text: body.GetString()!),
                TermKind.Annotated => new(kind, [Part("expr")], text: body.GetProperty("data").GetRawText()),
                _ => new(kind, [Part("type"), Part("body")], NameOf("name"), text: body.GetProperty("binderInfo").GetString()!),
            };
        }

        Fields ReadFields(JsonElement body, string parent) => new([.. body.EnumerateObject().Select(field =>
        {
            JsonElement value = field.Value;
            // Under "ctors" a family states the constructors, and each of its types their names.
            bool isNameList = s_nameLists.Contains(field.Name) || (field.Name == "ctors" && parent != "inductive");
            return (field.Name, (Value)(s_names.Contains(field.Name) ? new NameValue(names[Int(value)])
                : s_terms.Contains(field.Name) ? new TermValue(terms[Int(value)])
                : isNameList ? new NameList([.. value.EnumerateArray().Select(name => names[Int(name)])])
                : value.ValueKind == JsonValueKind.Array
                    ? new Items([.. value.EnumerateArray().Select(item => ReadFields(item, field.Name))])
                : value.ValueKind == JsonValueKind.Number ? new NumberValue(Big(value))
                : new Word(value.GetRawText())));
        })]);

        static int Int(JsonElement number) => (int)Big(number);

        // 1e0 is a number too, for Lean as well.
        static BigInteger Big(JsonElement number) => BigInteger.Parse(number.GetRawText(), NumberStyles.Float, CultureInfo.InvariantCulture);
    }

    public override string ToString()
    {
        var text = new StringBuilder(Header).Append('\n');
        var names = new Dictionary<Name, int> { [Name.Anonymous] = 0 };
        var levels = new Dictionary<Level, int> { [Level.Zero] = 0 };
        var terms = new Dictionary<Term, int>();
        foreach (Declaration declaration in Declarations)
        {
            string body = Write(declaration.Body);
            text.Append($"{{\"{declaration.Kind}\":{body}}}\n");
        }
        return text.ToString();

        string Write(Value value) => value switch
        {
            Fields fields => "{" + string.Join(",", fields.All.Select(field => $"\"{field.Key}\":{Write(field.Value)}")) + "}",
            Items items => "[" + string.Join(",", items.All.Select(Write)) + "]",
            NameValue name => $"{NumberOf(name.Name)}",
            NameList list => "[" + string.Join(",", list.Names.Select(NumberOf)) + "]",
            TermValue term => $"{NumberOfTerm(term.Term)}",
            NumberValue number => number.Number.ToString(),
            _ => ((Word)value).Json,
        };

        int NumberOf(Name name) => names.TryGetValue(name, out int known) ? known : Add(names, name, "in", name.Text is { } last
            ? $"\"str\":{{\"pre\":{NumberOf(name.Prefix!)},\"str\":{Quote(last)}}}"
            : $"\"num\":{{\"i\":{name.Number},\"pre\":{NumberOf(name.Prefix!)}}}");

        int NumberOfLevel(Level level) => levels.TryGetValue(level, out int known) ? known : Add(levels, level, "il", level.Kind switch
        {
            LevelKind.Succ => $"\"succ\":{NumberOfLevel(level.Left!)}",
            LevelKind.Param => $"\"param\":{NumberOf(level.Parameter!)}",
            _ => $"\"{(level.Kind == LevelKind.Max ? "max" : "imax")}\":[{NumberOfLevel(level.Left!)},{NumberOfLevel(level.Right!)}]",
        });

        int NumberOfTerm(Term term)
        {
            if (terms.TryGetValue(term, out int known)) return known;
            int[] parts = [.. term.Parts.Select(NumberOfTerm)];
            int name = term.Name is null ? 0 : NumberOf(term.Name);
            string body = term.Kind switch
            {
                TermKind.Variable => $"{term.Number}",
                TermKind.Sort => $"{NumberOfLevel(term.Levels[0])}",
                TermKind.Constant => $"{{\"name\":{name},\"us\":[{string.Join(",", term.Levels.Select(NumberOfLevel))}]}}",
                TermKind.Apply => $"{{\"arg\":{parts[1]},\"fn\":{parts[0]}}}",
                TermKind.Let => $"{{\"body\":{parts[2]},\"name\":{name},\"nondep\":{term.Text},\"type\":{parts[0]},\"value\":{parts[1]}}}",
                TermKind.Projection => $"{{\"idx\":{term.Number},\"struct\":{parts[0]},\"typeName\":{name}}}",
                TermKind.Number => $"\"{term.Number}\"",
                TermKind.String or TermKind.Bytes => Quote(term.Text),
                TermKind.Annotated => $"{{\"data\":{term.Text},\"expr\":{parts[0]}}}",
                _ => $"{{\"binderInfo\":\"{term.Text}\",\"body\":{parts[1]},\"name\":{name},\"type\":{parts[0]}}}",
            };
            return Add(terms, term, "ie", $"\"{s_termKeys[(int)term.Kind]}\":{body}");
        }

        int Add<T>(Dictionary<T, int> numbers, T what, string key, string body) where T : notnull
        {
            int number = numbers.Count;
            numbers[what] = number;
            text.Append($"{{\"{key}\":{number},{body}}}\n");
            return number;
        }

        static string Quote(string s) => '"' + JsonEncodedText.Encode(s).ToString() + '"';
    }
}

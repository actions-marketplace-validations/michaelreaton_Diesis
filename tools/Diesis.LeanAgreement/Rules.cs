// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Numerics;

namespace Diesis.LeanAgreement;

/// <summary>
/// A file to ask both programs about, and the rule that made it: the same rule on other samples has the same name.
/// It is made when it is needed. A change that only the text shows has no <see cref="File"/>.
/// </summary>
internal sealed class TestFile(string rule, string on, Func<ExportFile>? make, string? text = null)
{
    private ExportFile? _file;

    public string Rule { get; } = rule;
    public string On { get; } = on;
    public ExportFile? File => _file ??= make?.Invoke();
    public string Text => text ?? File!.ToString();
}

/// <summary>The changes that are made one at a time, all of them in every run.</summary>
internal static class Rules
{
    private const int LargeFile = 12_000;

    private static readonly Name s_new = Name.Of("somethingNew");

    /// <summary>Names that a checker could take for "none", for a name of its own, or for two names in one.</summary>
    public static readonly Name[] OddNames =
    [
        Name.Anonymous, Name.Anonymous.Then(""), Name.Anonymous.Then(0), Name.Anonymous.Then("a.b"), Name.Anonymous.Then("_nested"),
        Name.Anonymous.Then("rec"), Name.Of("x.rec"), Name.Anonymous.Then(BigInteger.One << 32), Name.Anonymous.Then(BigInteger.One << 64),
    ];

    private static readonly Dictionary<string, string[]> s_words = new()
    {
        ["safety"] = ["\"safe\"", "\"unsafe\"", "\"partial\""],
        ["kind"] = ["\"type\"", "\"ctor\"", "\"lift\"", "\"ind\""],
        ["hints"] = ["\"opaque\"", "\"abbrev\"", .. new[] { 0, 1, 1L << 31, (1L << 32) - 1, 1L << 32 }.Select(n => $"{{\"regular\":{n}}}")],
    };

    /// <summary>Every rule on its first sample, then every rule on its second: what is new shows early.</summary>
    public static IEnumerable<TestFile> All(Samples samples)
    {
        IEnumerable<(TestFile File, string Group)> ofSubjects = Subjects(samples)
            .SelectMany(x => OfSubject(samples, x.Subject, x.File).Select(file => (file, x.UsedBy + file.Rule)));
        // Of these no two are alike. They come first: what they find is a false theorem or a checker that never ends.
        IEnumerable<TestFile> single = NestedCalls(samples.FileOf().Header).Concat(StandIns(samples));
        IEnumerable<(TestFile File, string Group)> all = single.Select(static file => (file, file.Rule + file.On)).Concat(ofSubjects)
            .Concat(FileText.Changes(samples).Select(static file => (file, file.Rule)));
        var count = new Dictionary<string, int>();
        return all.Select(x => (x.File, Before: count[x.Group] = count.GetValueOrDefault(x.Group) + 1))
            .OrderBy(static x => x.Before).Select(static x => x.File);
    }

    /// <summary>
    /// The samples themselves and what they name, each in the smallest file where a theorem uses it, a quotient, a
    /// family and so on. A changed declaration shows more there than alone, but alone is better than in a large file.
    /// </summary>
    private static IEnumerable<(Declaration Subject, ExportFile File, string UsedBy)> Subjects(Samples samples)
    {
        (Declaration Last, ExportFile File, int Length)[] files = [.. samples.All.Select(last => (Last: last, File: samples.FileOf(last)))
            .Select(static x => (x.Last, x.File, x.File.ToString().Length)).OrderBy(static x => x.Length)];
        foreach (Declaration subject in samples.Own.Concat(samples.Own.SelectMany(samples.Uses).Select(samples.Find).OfType<Declaration>()).Distinct())
        {
            var users = files.Where(x => x.Length <= LargeFile && x.Last != subject && samples.Uses(x.Last).Any(subject.Names.Contains))
                .DistinctBy(static x => Use(x.Last)).ToArray();
            if (users.Length == 0) users = [files.First(x => x.Last == subject)];
            foreach ((Declaration last, ExportFile file, _) in users) yield return (subject, file, Use(last));
        }

        // A family that holds itself inside another one, a list of trees, makes the checker build new declarations.
        static string Use(Declaration last) => last.Body.Places().Any(static place => place.Path.EndsWith("numNested", StringComparison.Ordinal)
            && place.Here is NumberValue { Number.IsZero: false }) ? "nested" : last.Kind;
    }

    private static IEnumerable<TestFile> OfSubject(Samples samples, Declaration subject, ExportFile file)
    {
        yield return new("nothing", $"{subject.Name}", () => file);
        bool isLarge = file.ToString().Length > LargeFile;
        foreach (TestFile renamed in Renamed(file, subject, isLarge ? 3 : OddNames.Length)) yield return renamed;
        if (isLarge) yield break;
        int at = Array.IndexOf(file.Declarations, subject);
        foreach (TestFile changed in Fields(file, at)) yield return changed;
        if (subject.Kind == "inductive") yield break;
        foreach (Declaration model in samples.All.Where(other => other.Kind != "inductive" && other.Kind != subject.Kind).DistinctBy(static other => other.Kind))
            yield return new($"{subject.Kind} becomes {model.Kind}", $"{subject.Name}", () => file.With(at, subject.As(model)));
    }

    /// <summary>One name is another one everywhere: the file means the same.</summary>
    private static IEnumerable<TestFile> Renamed(ExportFile file, Declaration subject, int oddNames)
    {
        foreach ((string path, Name from) in subject.NamesWithPlaces)
            foreach (Name to in OddNames[..oddNames])
                yield return new($"{subject.Kind}.{path}: {to} everywhere", $"{from}", () => Rename(file, from, to));
    }

    private static ExportFile Rename(ExportFile file, Name from, Name to)
        => file.With(file.Declarations.Select(declaration => declaration.Rename(name => name == from ? to : name)));

    /// <summary>Each stated field of one declaration, changed in turn.</summary>
    public static IEnumerable<TestFile> Fields(ExportFile file, int at)
    {
        Declaration subject = file.Declarations[at];
        foreach ((string path, Value here, Func<Value, Value> put) in subject.Body.Places())
            foreach ((string what, Value other) in Others(path, here, subject, file.Declarations))
                yield return new($"{subject.Kind}.{path}: {what}", $"{subject.Name}",
                    () => file.With(at, subject with { Body = (Fields)put(other) }));
    }

    /// <summary>What could stand in a field instead. Some of it means the same, and Lean says which.</summary>
    public static IEnumerable<(string What, Value Other)> Others(string path, Value here, Declaration subject, IReadOnlyList<Declaration> file)
    {
        string key = path[(path.LastIndexOf('.') + 1)..];
        return here switch
        {
            NumberValue number => Numbers(number.Number).Select(static other => (other.What, (Value)new NumberValue(other.Other))),
            Word { Json: "true" } => [("false", new Word("false"))],
            Word { Json: "false" } => [("true", new Word("true"))],
            Word word => s_words.GetValueOrDefault(key, []).Where(other => other != word.Json).Select(other => (other, (Value)new Word(other))),
            NameValue name => subject.Names.Append(s_new).Append(Name.Anonymous).Where(other => other != name.Name).Distinct()
                .Select(other => (NameKind(other), (Value)new NameValue(other))),
            NameList list => Lists(list.Names).Concat(new[] { s_new, Name.Anonymous }
                    .Select(name => (What: NameKind(name) + " more", Other: (Name[])[.. list.Names, name])))
                .Select(static other => (other.What, (Value)new NameList(other.Other))),
            Items items => Lists(items.All).Select(static other => (other.What, (Value)new Items(other.Other))),
            TermValue term => Rewritten(term.Term, subject, file).Select(static other => (other.What, (Value)new TermValue(other.Other))),
            Fields fields => OtherLevelNames(fields, path.Length == 0 ? subject : null),
            _ => [],
        };
    }

    private static string NameKind(Name name)
        => name == s_new ? "a new name" : name == Name.Anonymous ? "anonymous" : "a name of the family";

    private static IEnumerable<(string What, BigInteger Other)> Numbers(BigInteger n)
    {
        yield return ("one more", n + 1);
        if (n > 0) yield return ("one less", n - 1);
        yield return ("2^20", 1 << 20);
        yield return ("2^32 more", n + (BigInteger.One << 32));
        yield return ("2^64 more", n + (BigInteger.One << 64));
    }

    private static IEnumerable<(string What, T[] Other)> Lists<T>(T[] all)
    {
        if (all.Length == 0) yield break;
        yield return ("without the last", all[..^1]);
        yield return ("the first twice", [all[0], .. all]);
        yield return ("the last twice", [.. all, all[^1]]);
        if (all.Length > 1) yield return ("in reverse", [.. all.Reverse()]);
    }

    /// <summary>A universe parameter of one record, or of the whole family, renamed with all its uses there.</summary>
    private static IEnumerable<(string What, Value Other)> OtherLevelNames(Fields fields, Declaration? whole)
    {
        Name[] levels = [.. fields.Places().Where(static place => place.Path.EndsWith("levelParams", StringComparison.Ordinal))
            .SelectMany(static place => ((NameList)place.Here).Names).Distinct()];
        if (whole is null && fields["levelParams"] is null) yield break;
        foreach (Name from in levels)
        {
            string which = from == levels[0] ? "the first universe" : "a later universe";
            foreach ((string what, Name to) in new[]
            {
                ("another name", s_new), ("anonymous", Name.Anonymous), ("the constant's name", whole?.Name ?? ((NameValue)fields["name"]!).Name),
                ("the name of the next", levels[(Array.IndexOf(levels, from) + 1) % levels.Length]),
            })
                if (to != from)
                    yield return ($"{which} is {what}", Declaration.RenameLevels(fields, name => name == from ? to : name));
        }
        if (levels.Length > 1)
            yield return ("two universes exchanged", Declaration.RenameLevels(fields,
                name => name == levels[0] ? levels[1] : name == levels[1] ? levels[0] : name));
    }

    /// <summary>The same term by the rules of the kernel, written another way.</summary>
    private static IEnumerable<(string What, Term Other)> Rewritten(Term term, Declaration subject, IReadOnlyList<Declaration> file)
    {
        foreach ((string what, Func<Term, Term> hide) in Hidings)
        {
            yield return (what, hide(term));
            if (term.Kind is not (TermKind.Pi or TermKind.Lambda)) continue;
            yield return (what + " at the end", AtTheEnd(term, hide));
            yield return (what + " in the first binder", term.With(0, hide(term.Parts[0])));
        }
        // An occurrence of the family itself, for the constructors.
        if (subject.Kind == "inductive")
            foreach ((Term here, _, Func<Term, Term> put) in term.Places().Where(place => IsOccurrence(place.Here)))
                foreach ((string what, Func<Term, Term> hide) in Hidings) yield return ("an occurrence " + what, put(hide(here)));
        // Nothing can be taken out of a type that is being declared, nor out of another type that holds it.
        foreach ((Term here, _, Func<Term, Term> put) in term.Places().Where(static place => place.Here.Kind == TermKind.Pi && place.Here.Parts[1].Kind == TermKind.Pi))
            if (here.Parts[0].Inside().Any(IsOccurrence) && FirstField(here.Parts[0], file) is { } field)
            {
                Term rest = here.Parts[1], taken = new(TermKind.Projection, [Term.Variable(0)], Head(here.Parts[0]).Name);
                yield return ("a projection out of a field that holds the family",
                    put(here.With(1, rest.With(0, Term.Apply(Term.Lambda(field.Lift(1), rest.Parts[0].Lift(1)), taken)))));
            }
        // The second number is the largest that Lean has for a variable. No work may grow with such a number.
        foreach ((Term here, _, Func<Term, Term> put) in term.Places().Where(static place => place.Here.Kind == TermKind.Variable).TakeLast(1))
            foreach ((string what, int number) in new[] { ("", here.Free + 1000), (", the largest", (1 << 20) - 2), (", too large", 1 << 28) })
                yield return ("a variable without a binder" + what, put(Term.Variable(number)));
        yield return ("other binder names", term.Map(static t => t.Kind is TermKind.Pi or TermKind.Lambda ? t.With(s_new) : t));
        yield return ("other binder marks", term.Map(static t => t.Kind is not (TermKind.Pi or TermKind.Lambda) ? t
            : new(t.Kind, t.Parts, t.Name, text: t.Text == "default" ? "implicit" : "default")));
        foreach ((string what, Func<Level, Level> write) in new (string, Func<Level, Level>)[]
        {
            ("levels max u u", static u => new(LevelKind.Max, u, u)), ("levels imax 1 u", static u => new(LevelKind.IMax, Level.One, u)),
            ("levels max 0 u", static u => new(LevelKind.Max, Level.Zero, u)),
        })
            if (term.MapLevels(write) is var other && !other.Equals(term)) yield return (what, other);

        bool IsOccurrence(Term t) => Head(t) is { Kind: TermKind.Constant } head && subject.Names.Contains(head.Name!);
    }

    private static Term Head(Term term)
    {
        while (term.Kind == TermKind.Apply) term = term.Parts[0];
        return term;
    }

    /// <summary>The type of the first field of a value of this type, if it is a family with a constructor that has fields.</summary>
    private static Term? FirstField(Term type, IReadOnlyList<Declaration> file)
    {
        if (Head(type) is not { Kind: TermKind.Constant } head
            || file.FirstOrDefault(declaration => declaration.Kind == "inductive" && declaration.Name == head.Name) is not { } family
            || family.Body["ctors"] is not Items { All: [Fields first, ..] })
            return null;
        var arguments = new Stack<Term>();
        for (Term t = type; t.Kind == TermKind.Apply; t = t.Parts[0]) arguments.Push(t.Parts[1]);
        Term constructor = ((TermValue)first["type"]!).Term;
        while (arguments.TryPop(out Term? argument) && constructor.Kind == TermKind.Pi) constructor = constructor.Parts[1].Instantiate(argument);
        return constructor.Kind == TermKind.Pi ? constructor.Parts[0] : null;
    }

    /// <summary>Terms that compute to the given one.</summary>
    public static readonly (string What, Func<Term, Term> Hide)[] Hidings =
    [
        ("annotated", static t => new(TermKind.Annotated, [t], text: "{}")),
        ("under a beta step", static t => Term.Apply(Term.Lambda(Term.Type, t.Lift(1)), Term.Prop)),
        ("under a let", static t => Term.Let(Term.Type, Term.Prop, t.Lift(1))),
    ];

    private static Term AtTheEnd(Term term, Func<Term, Term> change)
        => term.Kind is TermKind.Pi or TermKind.Lambda ? term.With(1, AtTheEnd(term.Parts[1], change)) : change(term);

    /// <summary>
    /// A definition gets the body of another one of its type, under its own name and under odd ones. A checker that
    /// computes with built-in functions by itself must not take the one for the other.
    /// </summary>
    private static IEnumerable<TestFile> StandIns(Samples samples)
    {
        Declaration[] definitions = [.. samples.All.Where(static declaration => declaration.Kind == "def")];
        ILookup<Term, Declaration> byType = definitions.ToLookup(static declaration => WithoutBinderNames(declaration.Body["type"]!));
        foreach (Declaration user in samples.All.Where(static declaration => declaration.Kind == "thm"))
        {
            // A checker may treat a function that calls it from inside another one in its own way.
            HashSet<Name> used = [.. samples.Uses(user), .. samples.Own.Where(own => samples.Uses(user).Contains(own.Name)).SelectMany(samples.Uses)];
            foreach (Declaration replaced in definitions.Where(definition => used.Contains(definition.Name)))
                foreach (Declaration other in byType[WithoutBinderNames(replaced.Body["type"]!)].Intersect(samples.Own))
                {
                    ExportFile needed = samples.FileOf(other);
                    if (needed.Declarations.Contains(replaced)) continue;
                    ExportFile Forged()
                    {
                        Declaration forged = replaced with { Body = replaced.Body.With("value", other.Body["value"]!) };
                        return needed.With(needed.Declarations.Concat(samples.FileOf(user).Declarations).Distinct()
                            .Select(declaration => declaration == replaced ? forged : declaration));
                    }
                    string on = $"{replaced.Name} is {other.Name} in {user.Name}";
                    yield return new("another body", on, Forged);
                    foreach (Name to in OddNames[..3].Append(s_new))
                        yield return new($"another body, name {to} everywhere", on,
                            () => Rename(Forged(), replaced.Name, to));
                }
        }
    }

    private static Term WithoutBinderNames(Value type) => ((TermValue)type).Term.Map(static term
        => term.Kind is TermKind.Pi or TermKind.Lambda ? new(term.Kind, term.Parts, Name.Anonymous) : term);

    /// <summary>
    /// Functions that call the one before several times, with arguments that are equal and not written the same. A
    /// checker that keeps no answers works 2^30 times as long as Lean. What it keeps may depend on the number of calls.
    /// </summary>
    private static IEnumerable<TestFile> NestedCalls(string header)
        => NestedCalls(header, 2).Concat(NestedCalls(header, 3)).Concat(NestedCalls(header, 5));

    private static IEnumerable<TestFile> NestedCalls(string header, int calls)
    {
        const int Depth = 30;
        Term prop = Term.Prop, x = Term.Variable(0), y = Term.Variable(1), identity = Term.Lambda(prop, x), propToProp = Term.Pi(prop, prop);
        Term all = Term.Constant(Name.Of("all")), start = Term.Constant(Name.Of("start"));
        Term[] equal = [.. Enumerable.Range(0, calls).Select(i => Enumerable.Repeat(identity, i).Aggregate(x, static (term, f) => Term.Apply(f, term)))];
        Term Calls(Term function) => Term.Lambda(prop, Term.Apply(all, [.. equal.Select(argument => Term.Apply(function, argument))]));
        foreach ((string what, Func<Term, Term> next) in new (string, Func<Term, Term>)[]
        {
            ("in applications", Calls),
            ("through an argument", f => Term.Apply(Term.Lambda(propToProp, Calls(y)), f)),
            ("in a let", f => Term.Lambda(prop, Term.Let(prop, equal[1], Term.Apply(all, [.. equal.Select(argument => Term.Apply(f, argument))])))),
            ("in definitions", Calls),
        })
        {
            List<Declaration> file = [Axiom("all", equal.Aggregate(prop, (type, _) => Term.Pi(prop, type))), Axiom("start", prop)];
            Term function = identity, goal = start;
            for (int i = 0; i < Depth; i++)
            {
                function = next(function);
                if (what == "in definitions")
                {
                    Name name = Name.Of("call").Then(i);
                    file.Add(new("def", new([("all", new NameList([name])), ("hints", new Word($"{{\"regular\":{i + 1}}}")), ("levelParams", new NameList([])),
                        ("name", new NameValue(name)), ("safety", new Word("\"safe\"")), ("type", new TermValue(propToProp)),
                        ("value", new TermValue(function))])));
                    function = Term.Constant(name);
                }
                goal = Term.Apply(all, [.. Enumerable.Repeat(goal, calls)]);
            }
            file.Add(Axiom("given", Term.Apply(function, start)));
            Name wanted = Name.Of("wanted");
            file.Add(new("thm", new([("all", new NameList([wanted])), ("levelParams", new NameList([])), ("name", new NameValue(wanted)),
                ("type", new TermValue(goal)), ("value", new TermValue(Term.Constant(Name.Of("given"))))])));
            yield return new("nested calls " + what, $"{calls} calls, depth {Depth}", () => new ExportFile(header, [.. file]));
        }

        static Declaration Axiom(string name, Term type) => new("axiom", new([("isUnsafe", new Word("false")),
            ("levelParams", new NameList([])), ("name", new NameValue(Name.Of(name))), ("type", new TermValue(type))]));
    }
}

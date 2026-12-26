// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Numerics;

namespace Diesis.LeanAgreement;

/// <summary>One to four changes at random, of samples and of files made that way before.</summary>
internal sealed class RandomChanges(Samples samples, int seed)
{
    private readonly Random _random = new(seed);
    private readonly List<(ExportFile File, string Log)> _made = [];
    private readonly Declaration[] _small = [.. samples.All.Where(declaration => samples.FileOf(declaration).ToString().Length < 60_000)];
    private List<Declaration> _file = [];

    public TestFile Next()
    {
        (ExportFile file, string before) = _made.Count > 50 && Chance(3) ? Pick(_made) : (samples.FileOf(Pick(_small), Pick(_small)), "");
        _file = [.. file.Declarations];
        List<string> log = before.Length == 0 ? [] : [before];
        for (int left = Chance(3) ? _random.Next(1, 5) : 1; left > 0 && _file.Count > 0;)
        {
            if (Change() is not { } done) continue;
            log.Add(done);
            left--;
        }
        ExportFile changed = file.With(_file);
        string made = string.Join("; ", log);
        if (_made.Count < 300) _made.Add((changed, made));
        else _made[_random.Next(_made.Count)] = (changed, made);
        return new("random", made, () => changed);
    }

    private bool Chance(int oneIn) => _random.Next(oneIn) == 0;

    private T Pick<T>(IReadOnlyList<T> from) => from[_random.Next(from.Count)];

    /// <summary>A place near the end more often: what stands in front is needed by the rest.</summary>
    private int Place() => _file.Count - 1 - (Chance(2) ? _random.Next(_file.Count) : _random.Next(Math.Min(3, _file.Count)));

    private Name AnyName()
    {
        Name name = Chance(3) ? Pick(Rules.OddNames) : Pick([.. Pick(_file).Names, .. Pick(_file).Names, Name.Anonymous]);
        return !Chance(8) ? name : Chance(2) ? name.Then(Pick(["rec", "_nested", "mk", "1"])) : name.Then(_random.Next(3));
    }

    private string? Change() => _random.Next(10) switch
    {
        < 3 => Field(),
        < 7 => InTerm(),
        7 => Names(),
        _ => Order(),
    };

    private string? Field()
    {
        int at = Place();
        Declaration declaration = _file[at];
        (string Path, Value Here, Func<Value, Value> Put)[] places = [.. declaration.Body.Places()];
        (string path, Value here, Func<Value, Value> put) = Pick(places);
        (string What, Value Other)[] others = [.. Rules.Others(path, here, declaration, _file)];
        if (others.Length == 0) return null;
        (string what, Value other) = Pick(others);
        _file[at] = declaration with { Body = (Fields)put(other) };
        return $"{declaration.Name} {path}: {what}";
    }

    private string? InTerm()
    {
        int at = Place();
        Declaration declaration = _file[at];
        (string Path, Value Here, Func<Value, Value> Put)[] places = [.. declaration.Body.Places().Where(static place => place.Here is TermValue)];
        if (places.Length == 0) return null;
        (string path, Value here, Func<Value, Value> put) = Pick(places);
        Term term = ((TermValue)here).Term;
        if (term.Size > 2000) return null;
        (Term old, int depth, Func<Term, Term> putTerm) = Pick([.. term.Places()]);
        Term other = Other(old, depth);
        if (other.Equals(old)) return null;
        _file[at] = Chance(6)
            ? declaration.MapTerms(all => all.Map(inside => inside.Equals(old) ? other : inside)) // everywhere, so that things may agree again
            : declaration with { Body = (Fields)put(new TermValue(putTerm(other))) };
        string text = $"{declaration.Name} {path}: {old} becomes {other}";
        return text.Length < 300 ? text : text[..300];
    }

    private Term Other(Term old, int depth) => _random.Next(12) switch
    {
        0 => Pick(Rules.Hidings).Hide(old),
        1 => Term.Lambda(Term.Type, Term.Apply(old.Lift(1), Term.Variable(0))),
        2 => Term.Sort(Chance(2) ? Level.Zero : Level.One),
        3 => new(TermKind.Number, number: Pick<BigInteger>([0, 1, 2, BigInteger.One << 64])),
        4 when depth > 0 => Term.Variable(_random.Next(depth)),
        5 => new(TermKind.Projection, [old], AnyName(), number: _random.Next(3)),
        6 => Pick(_file) is var other && other.Kind != "inductive"
            ? Term.Constant(other.Name, [.. ((NameList)other.Body["levelParams"]!).Names.Select(_ => Chance(2) ? Level.Zero : Level.One)]) : old,
        7 or 8 when Pick([.. Pick(_file).Terms.SelectMany(static term => term.Inside()).Take(500)]) is var part && part.Free <= depth => part,
        _ => Near(old),
    };

    /// <summary>A small change that leaves the term's kind mostly as it is.</summary>
    private Term Near(Term old)
    {
        switch (old.Kind)
        {
            case TermKind.Variable:
                return Term.Variable(old.Number > 0 && Chance(2) ? old.Number - 1 : old.Number + 1);
            case TermKind.Sort or TermKind.Constant when old.Levels.Length > 0 && !Chance(4):
                Level[] levels = [.. old.Levels];
                int at = _random.Next(levels.Length);
                Level level = levels[at];
                levels[at] = _random.Next(6) switch
                {
                    0 => Level.Zero, 1 => Level.Succ(level), 2 => level.Left ?? Level.One, 3 => new(LevelKind.IMax, level, Level.Zero),
                    4 => new(LevelKind.Param, Parameter: AnyName()), _ => new(LevelKind.Max, Level.One, level),
                };
                return new(old.Kind, name: old.Name, levels: levels);
            case TermKind.Constant:
                Name name = AnyName();
                int count = _file.Find(declaration => declaration.Names.Contains(name))?.Body["levelParams"] is NameList own ? own.Names.Length : old.Levels.Length;
                return Term.Constant(name, [.. Enumerable.Range(0, count).Select(i => i < old.Levels.Length ? old.Levels[i] : Level.One)]);
            case TermKind.Apply:
                return _random.Next(4) switch
                {
                    0 => old.Parts[0], 1 => old.Parts[1], 2 => Term.Apply(old.Parts[1], old.Parts[0]), _ => Term.Apply(old, old.Parts[1]),
                };
            case TermKind.Lambda or TermKind.Pi:
                return _random.Next(3) switch
                {
                    0 => new(old.Kind == TermKind.Pi ? TermKind.Lambda : TermKind.Pi, old.Parts, old.Name, text: old.Text),
                    1 => old.Parts[1].Instantiate(Term.Prop),
                    _ => old.With(1, old.Lift(1)),
                };
            case TermKind.Let:
                return Chance(2) ? old.Parts[2].Instantiate(old.Parts[1])
                    : new(old.Kind, old.Parts, old.Name, text: old.Text == "true" ? "false" : "true");
            case TermKind.Projection:
                return new(old.Kind, old.Parts, Chance(2) ? old.Name : AnyName(), number: Pick<BigInteger>([0, 1, 2, BigInteger.One << 32]));
            case TermKind.Number:
                return Chance(2) || old.Number == 0 ? new(old.Kind, number: old.Number + 1)
                    : Term.Apply(Term.Constant(Name.Of("Nat.succ")), new Term(old.Kind, number: old.Number - 1));
            case TermKind.String:
                return new(old.Kind, text: Pick(["", old.Text + "a", "\0", "é𝔸"]));
            default:
                return Term.Prop;
        }
    }

    private string? Names()
    {
        int at = Place();
        Name[] own = [.. _file[at].Names];
        if (own.Length == 0) return null;
        Name from = Pick(own), to = AnyName();
        if (from == to) return null;
        switch (_random.Next(3))
        {
            case 0:
                _file[at] = _file[at].Rename(name => name == from ? to : name);
                return $"{from} is {to} where it is declared";
            case 1:
                _file = [.. _file.Select(declaration => declaration.Rename(name => name == from ? to : name == to ? from : name))];
                return $"{from} and {to} exchanged";
            default:
                _file = [.. _file.Select(declaration => declaration.Rename(name => name == from ? to : name))];
                return $"{from} is {to} everywhere";
        }
    }

    private string? Order()
    {
        int at = Place(), to = _random.Next(_file.Count);
        Declaration declaration = _file[at];
        switch (_random.Next(5))
        {
            case 0:
                _file.RemoveAt(at);
                return $"{declaration.Name} left out";
            case 1:
                _file.Insert(to, declaration);
                return $"{declaration.Name} twice";
            case 2:
                _file.RemoveAt(at);
                _file.Insert(to, declaration);
                return $"{declaration.Name} in another place";
            case 3 when declaration.Body["type"] is { } type && Pick(_file).Terms.ToArray() is { Length: > 0 } terms:
                _file[at] = declaration with { Body = declaration.Body.With("value", new TermValue(Pick(terms))) };
                return declaration.Body["value"] is null || type is null ? null : $"{declaration.Name} has a term of another declaration";
            case 4 when declaration.Kind is "def" or "thm" or "opaque" or "axiom" or "quot":
                Declaration model = Pick([.. samples.All.Where(other => other.Kind != "inductive")]);
                _file[at] = declaration.As(model);
                return $"{declaration.Name} is a {model.Kind}";
            default:
                return null;
        }
    }
}

// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Numerics;

namespace Diesis.LeanAgreement;

/// <summary>A name. The anonymous one has no prefix; the others end in a text or in a number.</summary>
internal sealed record Name(Name? Prefix, string? Text, BigInteger Number)
{
    public static readonly Name Anonymous = new(null, null, 0);

    public Name Then(string text) => new(this, text, 0);

    public Name Then(BigInteger number) => new(this, null, number);

    public static Name Of(string dotted) => dotted.Split('.').Aggregate(Anonymous, (name, part) => name.Then(part));

    public override string ToString()
        => Prefix is null ? "[anonymous]" : (Prefix.Prefix is null ? "" : Prefix + ".") + (Text ?? Number.ToString());
}

internal enum LevelKind { Zero, Succ, Max, IMax, Param }

internal sealed record Level(LevelKind Kind, Level? Left = null, Level? Right = null, Name? Parameter = null)
{
    public static readonly Level Zero = new(LevelKind.Zero);
    public static readonly Level One = Succ(Zero);

    public static Level Succ(Level of) => new(LevelKind.Succ, of);

    /// <summary>The same level without what never changes its value: imax 1 u, max 0 u, max u u and the like.</summary>
    public Level Shorter()
    {
        if (Kind is LevelKind.Zero or LevelKind.Param) return this;
        Level left = Left!.Shorter();
        if (Kind == LevelKind.Succ) return Succ(left);
        Level right = Right!.Shorter();
        if (left == right || left == Zero || (Kind == LevelKind.IMax && left == One)) return right;
        return Kind == LevelKind.Max && right == Zero ? left : new(Kind, left, right);
    }

    public Level Rename(Func<Name, Name> names) => Kind switch
    {
        LevelKind.Param => this with { Parameter = names(Parameter!) },
        LevelKind.Zero => this,
        _ => new(Kind, Left!.Rename(names), Right?.Rename(names)),
    };

    public override string ToString() => Kind switch
    {
        LevelKind.Zero => "0",
        LevelKind.Param => Parameter!.ToString(),
        LevelKind.Succ => Left + "+1",
        _ => $"({(Kind == LevelKind.Max ? "max" : "imax")} {Left} {Right})",
    };
}

internal enum TermKind { Variable, Sort, Constant, Apply, Lambda, Pi, Let, Projection, Number, String, Bytes, Annotated }

/// <summary>
/// A term, equal to every other one that is written the same. <see cref="Text"/> is the binder's mark, the literal,
/// or whether a let is nondependent; <see cref="Number"/> the variable, the projection or the literal.
/// </summary>
internal sealed class Term : IEquatable<Term>
{
    private readonly int _hash;

    public Term(TermKind kind, Term[]? parts = null, Name? name = null, Level[]? levels = null,
        BigInteger number = default, string text = "")
    {
        (Kind, Parts, Name, Levels, Number, Text) = (kind, parts ?? [], name, levels ?? [], number, text);
        var hash = new HashCode();
        hash.Add(kind);
        hash.Add(name);
        hash.Add(number);
        hash.Add(text);
        foreach (Level level in Levels) hash.Add(level);
        foreach (Term part in Parts) hash.Add(part._hash);
        _hash = hash.ToHashCode();
        Free = kind == TermKind.Variable ? (int)BigInteger.Min(number, int.MaxValue - 1) + 1
            : Parts.Select((part, i) => part.Free - (Binds(i) ? 1 : 0)).Append(0).Max();
        Size = (int)Math.Min(int.MaxValue, Parts.Sum(part => (long)part.Size) + 1);
    }

    public TermKind Kind { get; }
    public Term[] Parts { get; }
    public Name? Name { get; }
    public Level[] Levels { get; }
    public BigInteger Number { get; }
    public string Text { get; }

    /// <summary>One more than the largest variable that is not bound inside.</summary>
    public int Free { get; }
    public int Size { get; }

    public static Term Variable(BigInteger index) => new(TermKind.Variable, number: index);
    public static Term Sort(Level level) => new(TermKind.Sort, levels: [level]);
    public static readonly Term Prop = Sort(Level.Zero);
    public static readonly Term Type = Sort(Level.One);
    public static Term Constant(Name name, params Level[] levels) => new(TermKind.Constant, name: name, levels: levels);
    public static Term Apply(Term function, params ReadOnlySpan<Term> arguments)
    {
        foreach (Term argument in arguments) function = new(TermKind.Apply, [function, argument]);
        return function;
    }
    public static Term Lambda(Term type, Term body) => new(TermKind.Lambda, [type, body], Name.Of("x"), text: "default");
    public static Term Pi(Term type, Term body) => new(TermKind.Pi, [type, body], Name.Of("x"), text: "default");
    public static Term Let(Term type, Term value, Term body)
        => new(TermKind.Let, [type, value, body], Name.Of("x"), text: "false");

    /// <summary>Whether part <paramref name="i"/> stands under this term's binder.</summary>
    public bool Binds(int i) => Kind is TermKind.Lambda or TermKind.Pi ? i == 1 : Kind == TermKind.Let && i == 2;

    public Term With(Term[] parts)
        => parts.AsSpan().SequenceEqual(Parts) ? this : new(Kind, parts, Name, Levels, Number, Text);

    public Term With(int i, Term part)
    {
        Term[] parts = [.. Parts];
        parts[i] = part;
        return With(parts);
    }

    public Term With(Name name) => new(Kind, Parts, name, Levels, Number, Text);

    /// <summary>Every term inside, each once.</summary>
    public IEnumerable<Term> Inside(HashSet<Term>? seen = null)
    {
        seen ??= [];
        var open = new Stack<Term>([this]);
        while (open.TryPop(out Term? term))
        {
            if (!seen.Add(term)) continue;
            yield return term;
            foreach (Term part in term.Parts) open.Push(part);
        }
    }

    /// <summary>Every place in the term, with its depth of binders and the term that has something else there.</summary>
    public IEnumerable<(Term Here, int Depth, Func<Term, Term> Put)> Places()
    {
        yield return (this, 0, static other => other);
        for (int i = 0; i < Parts.Length; i++)
        {
            int at = i;
            foreach ((Term here, int depth, Func<Term, Term> put) in Parts[i].Places())
                yield return (here, depth + (Binds(at) ? 1 : 0), other => With(at, put(other)));
        }
    }

    /// <summary>Rebuilds the term from below; what is shared stays shared.</summary>
    public Term Map(Func<Term, Term> change, Dictionary<Term, Term>? known = null)
    {
        known ??= [];
        if (known.TryGetValue(this, out Term? done)) return done;
        return known[this] = change(With([.. Parts.Select(part => part.Map(change, known))]));
    }

    public Term RenameConstants(Func<Name, Name> names, Dictionary<Term, Term>? known = null)
        => Map(term => term.Kind is TermKind.Constant or TermKind.Projection ? term.With(names(term.Name!)) : term, known);

    public Term MapLevels(Func<Level, Level> change) => Map(term => term.Levels.Length == 0 ? term
        : new(term.Kind, name: term.Name, levels: [.. term.Levels.Select(change)]));

    /// <summary>The term under <paramref name="by"/> more binders.</summary>
    public Term Lift(int by) => MapVariables(0, (variable, depth) => Variable(variable.Number + by));

    /// <summary>The term with <paramref name="value"/> for its outermost variable, which goes away.</summary>
    public Term Instantiate(Term value) => MapVariables(0,
        (variable, depth) => variable.Number == depth ? value.Lift(depth) : Variable(variable.Number - 1));

    private Term MapVariables(int depth, Func<Term, int, Term> change)
        => Free <= depth ? this
            : Kind == TermKind.Variable ? change(this, depth)
            : With([.. Parts.Select((part, i) => part.MapVariables(depth + (Binds(i) ? 1 : 0), change))]);

    public bool Equals(Term? other) => ReferenceEquals(this, other) || (other is not null && _hash == other._hash
        && Kind == other.Kind && Number == other.Number && Text == other.Text && Equals(Name, other.Name)
        && Levels.AsSpan().SequenceEqual(other.Levels) && Parts.AsSpan().SequenceEqual(other.Parts));

    public override bool Equals(object? obj) => Equals(obj as Term);

    public override int GetHashCode() => _hash;

    public override string ToString() => Kind switch
    {
        TermKind.Variable => "#" + Number,
        TermKind.Sort => $"(Sort {Levels[0]})",
        TermKind.Constant => Name + (Levels.Length == 0 ? "" : $".{{{string.Join(", ", (object[])Levels)}}}"),
        TermKind.Apply => $"({Parts[0]} {Parts[1]})",
        TermKind.Lambda => $"(fun ({Name} : {Parts[0]}) => {Parts[1]})",
        TermKind.Pi => $"(({Name} : {Parts[0]}) -> {Parts[1]})",
        TermKind.Let => $"(let {Name} : {Parts[0]} := {Parts[1]}; {Parts[2]})",
        TermKind.Projection => $"{Parts[0]}.[{Name}]{Number}",
        TermKind.Number => Number.ToString(),
        TermKind.Annotated => $"[mdata {Parts[0]}]",
        _ => '"' + Text + '"',
    };
}

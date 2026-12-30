// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Numerics;

namespace Diesis.Second;

/// <summary>The kinds of a term (kernel/expr.h). A literal is one of three kinds here.</summary>
internal enum ExprKind : byte
{
    BVar,
    FVar,
    Sort,
    Const,
    App,
    Lambda,
    Pi,
    Let,
    Nat,
    String,
    Bytes,
    MData,
    Proj,
}

/// <summary>
/// A term (kernel/expr.h). Equal terms are the same object, apart from names and kinds of binders,
/// which Lean's own comparison ignores too and which are not kept.
/// </summary>
internal sealed class Expr
{
    public required ExprKind Kind { get; init; }

    /// <summary>App: function. Binders: type. FVar: type. MData, Proj: the term inside.</summary>
    public Expr A { get; init; } = null!;

    /// <summary>App: argument. Lambda, Pi: body. Let: value. FVar: value or null.</summary>
    public Expr B { get; init; } = null!;

    /// <summary>Let: body.</summary>
    public Expr C { get => (_more as Expr)!; init => _more ??= value; }

    /// <summary>Const: its name. Proj: the structure.</summary>
    public Name Name { get => (_more as Name)!; init => _more ??= value; }

    /// <summary>Sort: its level.</summary>
    public Level Level { get => (_more as Level)!; init => _more ??= value; }

    /// <summary>Const: its levels.</summary>
    public Level[] Levels { get; init; } = [];

    /// <summary>String: string. Bytes: byte[]. Nat: BigInteger.</summary>
    public object? Data
    {
        get => Kind is ExprKind.Nat or ExprKind.String or ExprKind.Bytes ? _more : null;
        init => _more ??= value;
    }

    // No kind of term has more than one of C, Name, Level and Data. A long proof makes many millions of terms, and
    // the collector looks at every field of each.
    private readonly object? _more;

    /// <summary>Whether what is not A, B, Levels or a number is the same. Names, levels and parts are unique objects, data are not.</summary>
    public bool SameRest(Expr other) => ReferenceEquals(_more, other._more)
        || (_more is byte[] a && other._more is byte[] b ? a.AsSpan().SequenceEqual(b) : Data is not null && Data.Equals(other.Data));

    /// <summary>BVar: index. Proj: field. FVar: a number of its own. Let: 1 if marked non-dependent.</summary>
    public int Index { get; init; }

    /// <summary>One more than the largest loose bound variable, or 0.</summary>
    public int Loose { get; private set; }

    private const int MaxLoose = 1048575;

    public bool HasFVar { get; private set; }

    public bool HasParam { get; private set; }

    public int Hash { get; private set; }

    /// <summary>Whether it is kept for the whole run, see <see cref="Terms.Keeping"/>.</summary>
    public bool Lasts { get; set; }

    public BigInteger Number => (BigInteger)Data!;

    public string Text => (string)Data!;

    public byte[] Bytes => (byte[])Data!;

    public override int GetHashCode() => Hash;

    /// <summary>Computes what is derived from the parts.</summary>
    public Expr Finish()
    {
        if (Kind == ExprKind.App)
        {
            // Most terms are applications, and nothing but their two parts matters.
            Loose = Math.Max(A.Loose, B.Loose);
            HasFVar = A.HasFVar || B.HasFVar;
            HasParam = A.HasParam || B.HasParam;
            Hash = new Application(A, B).Hash;
            return this;
        }

        HashCode h = default;
        h.Add((int)Kind);
        h.Add(Index);
        h.Add(Name?.Id ?? 0);
        h.Add(Level?.Id ?? 0);
        foreach (Level l in Levels)
        {
            h.Add(l.Id);
            HasParam |= l.HasParam;
        }

        HasParam |= Level?.HasParam ?? false;
        HasFVar = Kind == ExprKind.FVar;
        Loose = Kind == ExprKind.BVar ? Index + 1 : 0;
        if (Data is byte[] bytes)
        {
            h.AddBytes(bytes);
        }
        else
        {
            h.Add(Data);
        }

        if (Kind != ExprKind.FVar)
        {
            bool binds = Kind is ExprKind.Lambda or ExprKind.Pi;
            Add(A, 0, ref h);
            Add(B, binds ? 1 : 0, ref h);
            Add(C, 1, ref h);
        }

        // expr.cpp, lean_expr_mk_data
        if (Loose > MaxLoose)
        {
            throw new RefusedException("too many bound variables");
        }

        Hash = h.ToHashCode();
        return this;
    }

    private void Add(Expr? part, int bound, ref HashCode h)
    {
        if (part is not null)
        {
            h.Add(part.Hash);
            Loose = Math.Max(Loose, part.Loose - bound);
            HasFVar |= part.HasFVar;
            HasParam |= part.HasParam;
        }
    }
}

/// <summary>The two parts of an application, to look for it before it is made.</summary>
/// <param name="Function">What is applied.</param>
/// <param name="Argument">To what.</param>
internal readonly record struct Application(Expr Function, Expr Argument)
{
    /// <summary>The hash of the term with these parts.</summary>
    public int Hash => HashCode.Combine(Function.Hash, Argument.Hash);
}

/// <summary>Equality of terms whose parts are already unique.</summary>
internal sealed class SameParts : IEqualityComparer<Expr>, IAlternateEqualityComparer<Application, Expr>
{
    public int GetHashCode(Application parts) => parts.Hash;

    public bool Equals(Application parts, Expr e) => e.Kind == ExprKind.App && e.A == parts.Function && e.B == parts.Argument;

    public Expr Create(Application parts) => new Expr { Kind = ExprKind.App, A = parts.Function, B = parts.Argument }.Finish();

    public int GetHashCode(Expr e) => e.Hash;

    public bool Equals(Expr? x, Expr? y) =>
        x!.Hash == y!.Hash && x.Kind == y.Kind && x.A == y.A && x.B == y.B && x.Index == y.Index
        && x.Levels.AsSpan().SequenceEqual(y.Levels) && x.SameRest(y);
}

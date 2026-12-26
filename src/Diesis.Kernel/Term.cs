// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Numerics;

namespace Diesis.Kernel;

/// <summary>A universe level of Lean. A whole number is one: <c>Term.Sort(1)</c> is <c>Type</c>.</summary>
public sealed class Universe
{
    internal enum Shape
    {
        Zero,
        Successor,
        Max,
        IMax,
        Parameter,
    }

    private Universe(Shape kind, Universe? first = null, Universe? second = null, string? name = null)
    {
        Kind = kind;
        First = first;
        Second = second;
        Name = name;
    }

    internal Shape Kind { get; }

    internal Universe? First { get; }

    internal Universe? Second { get; }

    internal string? Name { get; }

    /// <summary>Level 0, that of <c>Prop</c>.</summary>
    public static Universe Zero { get; } = new(Shape.Zero);

    /// <summary>A universe parameter of the declaration it is used in.</summary>
    /// <param name="name">Its name, as in the declaration's list.</param>
    public static Universe Parameter(string name)
    {
        ArgumentException.ThrowIfNullOrEmpty(name);
        return new Universe(Shape.Parameter, name: name);
    }

    /// <summary><c>max one other</c>.</summary>
    /// <param name="one">A level.</param>
    /// <param name="other">Another level.</param>
    public static Universe Max(Universe one, Universe other) => Of(Shape.Max, one, other);

    /// <summary><c>imax one other</c>, which is 0 where the other is.</summary>
    /// <param name="one">A level.</param>
    /// <param name="other">Another level.</param>
    public static Universe IMax(Universe one, Universe other) => Of(Shape.IMax, one, other);

    /// <summary>The level above this one.</summary>
    public Universe Next() => new(Shape.Successor, this);

    /// <summary>The level that is so many above <c>Prop</c>.</summary>
    /// <param name="level">A number from 0.</param>
    public static implicit operator Universe(int level) => FromInt32(level);

    /// <inheritdoc cref="op_Implicit(int)"/>
    public static Universe FromInt32(int level)
    {
        ArgumentOutOfRangeException.ThrowIfNegative(level);
        Universe at = Zero;
        for (int i = 0; i < level; i++) at = at.Next();
        return at;
    }

    private static Universe Of(Shape kind, Universe one, Universe other)
    {
        ArgumentNullException.ThrowIfNull(one);
        ArgumentNullException.ThrowIfNull(other);
        return new Universe(kind, one, other);
    }
}

/// <summary>
/// A term of Lean, built in C#. Nothing is checked while it is built: <see cref="ProofSession.Check(Question, QuestionOptions?)"/>
/// says whether it has the type it is given.
/// </summary>
/// <remarks>
/// <para>
/// Bound variables are ordinary C# variables, so there are no numbers to count:
/// <c>Term.Lambda("n", nat, n => f[n])</c> is <c>fun (n : Nat) => f n</c>. Arguments are written in brackets, and all of them, the
/// implicit ones too: <c>Term.Constant("Eq.refl", 1)[nat, n]</c> is <c>@Eq.refl.{1} Nat n</c>.
/// </para>
/// <para>
/// A term does not change after it was made, and it may be used in many places and by several threads.
/// </para>
/// </remarks>
public sealed class Term
{
    internal enum Shape
    {
        Variable,
        Sort,
        Constant,
        Application,
        Lambda,
        Pi,
        Let,
        Projection,
        Number,
        Text,
    }

    private Term(Shape kind)
    {
        Kind = kind;
    }

    internal Shape Kind { get; }

    // The name of a constant, a bound variable or a structure, or a string.
    internal string Name { get; private init; } = "";

    internal IReadOnlyList<Universe> Levels { get; private init; } = [];

    internal BigInteger Value { get; private init; }

    internal TermBinder Style { get; private init; }

    // The variable that a binder binds, in its body.
    internal Term? Bound { get; private init; }

    internal Term? First { get; private init; }

    internal Term? Second { get; private init; }

    internal Term? Third { get; private init; }

    /// <summary><c>Prop</c>.</summary>
    public static Term Prop { get; } = Sort(0);

    /// <summary><c>Type</c>.</summary>
    public static Term Type { get; } = Sort(1);

    /// <summary><c>Sort level</c>.</summary>
    /// <param name="level">0 for <c>Prop</c> and 1 for <c>Type</c>.</param>
    public static Term Sort(Universe level)
    {
        ArgumentNullException.ThrowIfNull(level);
        return new Term(Shape.Sort) { Levels = [level] };
    }

    /// <summary>A constant of the library or of the same question.</summary>
    /// <param name="name">Its full name.</param>
    /// <param name="levels">Its universe levels, one for each of its parameters.</param>
    public static Term Constant(string name, params Universe[] levels)
    {
        ArgumentException.ThrowIfNullOrEmpty(name);
        ArgumentNullException.ThrowIfNull(levels);
        return new Term(Shape.Constant) { Name = name, Levels = [.. levels] };
    }

    /// <summary><c>fun (name : type) => body</c>.</summary>
    /// <param name="name">What the variable is called. It changes no answer.</param>
    /// <param name="type">Its type.</param>
    /// <param name="body">Given the variable, the body.</param>
    /// <param name="style">How the variable is given to the function. It changes no answer.</param>
    public static Term Lambda(string name, Term type, Func<Term, Term> body, TermBinder style = TermBinder.Explicit) => Binder(Shape.Lambda, name, type, null, body, style);

    /// <summary><c>(name : type) → body</c>, which is <c>∀ name : type, body</c> where the body is a statement.</summary>
    /// <param name="name">What the variable is called. It changes no answer.</param>
    /// <param name="type">Its type.</param>
    /// <param name="body">Given the variable, the body.</param>
    /// <param name="style">How the variable is given to the function. It changes no answer.</param>
    public static Term Pi(string name, Term type, Func<Term, Term> body, TermBinder style = TermBinder.Explicit) => Binder(Shape.Pi, name, type, null, body, style);

    /// <summary><c>from → to</c>.</summary>
    /// <param name="from">The type of the argument, or the hypothesis.</param>
    /// <param name="to">The type of the result, or the conclusion.</param>
    public static Term Arrow(Term from, Term to) => Pi("a", from, _ => to);

    /// <summary><c>let name : type := value; body</c>.</summary>
    /// <param name="name">What the variable is called. It changes no answer.</param>
    /// <param name="type">Its type.</param>
    /// <param name="value">Its value.</param>
    /// <param name="body">Given the variable, the body.</param>
    public static Term Let(string name, Term type, Term value, Func<Term, Term> body)
    {
        ArgumentNullException.ThrowIfNull(value);
        return Binder(Shape.Let, name, type, value, body, TermBinder.Explicit);
    }

    /// <summary>A natural number as Lean stores it, of type <c>Nat</c>. A <c>2</c> in a statement is <c>OfNat.ofNat Nat 2 (instOfNatNat 2)</c>.</summary>
    /// <param name="value">A number from 0.</param>
    public static Term Number(BigInteger value)
    {
        ArgumentOutOfRangeException.ThrowIfNegative(value);
        return new Term(Shape.Number) { Value = value };
    }

    /// <summary>A text, of type <c>String</c>.</summary>
    /// <param name="value">The text.</param>
    public static Term Text(string value)
    {
        ArgumentNullException.ThrowIfNull(value);
        return new Term(Shape.Text) { Name = value };
    }

    /// <summary>A field of a structure, as the kernel has it. Most terms use the field's own function, such as <c>Prod.fst</c>.</summary>
    /// <param name="structure">The name of the structure.</param>
    /// <param name="field">The number of the field, from 0, without the parameters.</param>
    /// <param name="of">A term of that structure.</param>
    public static Term Projection(string structure, int field, Term of)
    {
        ArgumentException.ThrowIfNullOrEmpty(structure);
        ArgumentOutOfRangeException.ThrowIfNegative(field);
        ArgumentNullException.ThrowIfNull(of);
        return new Term(Shape.Projection) { Name = structure, Value = field, First = of };
    }

    /// <summary>This function applied to all its arguments, the implicit ones too.</summary>
    /// <param name="arguments">The arguments, in order.</param>
    public Term this[params ReadOnlySpan<Term> arguments]
    {
        get
        {
            Term at = this;
            foreach (Term argument in arguments)
            {
                ArgumentNullException.ThrowIfNull(argument, nameof(arguments));
                at = new Term(Shape.Application) { First = at, Second = argument };
            }
            return at;
        }
    }

    private static Term Binder(Shape kind, string name, Term type, Term? value, Func<Term, Term> body, TermBinder style)
    {
        ArgumentNullException.ThrowIfNull(name);
        ArgumentNullException.ThrowIfNull(type);
        ArgumentNullException.ThrowIfNull(body);
        if (style is < TermBinder.Explicit or > TermBinder.Instance) throw new ArgumentOutOfRangeException(nameof(style), style, "There is no such binder.");
        var variable = new Term(Shape.Variable) { Name = name };
        Term inner = body(variable) ?? throw new ArgumentException("The body is null.", nameof(body));
        return new Term(kind) { Name = name, First = type, Second = inner, Third = value, Bound = variable, Style = style };
    }
}

/// <summary>How a function takes an argument in Lean's text. The kernel does not look at it.</summary>
public enum TermBinder
{
    /// <summary><c>(x : A)</c></summary>
    Explicit = 0,

    /// <summary><c>{x : A}</c></summary>
    Implicit = 1,

    /// <summary><c>⦃x : A⦄</c></summary>
    StrictImplicit = 2,

    /// <summary><c>[x : A]</c></summary>
    Instance = 3,
}

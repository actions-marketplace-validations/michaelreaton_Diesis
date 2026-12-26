// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Collections.Generic;

namespace Diesis.Second;

/// <summary>What every constant has (Lean/Declaration.lean, ConstantVal).</summary>
internal abstract class Constant
{
    public required Name Name { get; init; }
    public required Name[] Params { get; init; }
    public required Expr Type { get; init; }

    /// <summary>Unsafe or partial: Lean's replay leaves these out.</summary>
    public bool Skipped { get; init; }

    /// <summary>The line of the file that declares it.</summary>
    public long Line { get; set; }
}

internal sealed class Axiom : Constant;

/// <summary>A definition, theorem or opaque constant.</summary>
internal sealed class Definition : Constant
{
    /// <summary>declaration.cpp, compare: an abbreviation is unfolded before every regular definition.</summary>
    public const long Abbreviation = long.MaxValue;

    /// <summary>The hint "opaque", also that of theorems: unfolded after every other definition.</summary>
    public const long Last = -1;

    public required Expr Value { get; init; }
    public bool IsTheorem { get; init; }
    public bool IsOpaque { get; init; }

    /// <summary>The larger one is unfolded first.</summary>
    public long Hint { get; init; } = Last;
}

/// <summary>One of the four constants of the quotient type.</summary>
internal sealed class Quotient : Constant
{
    /// <summary>type, ctor, lift or ind.</summary>
    public required string Role { get; init; }
}

internal sealed class Inductive : Constant
{
    public required int NumParams { get; init; }
    public required int NumIndices { get; init; }
    public required Name[] All { get; init; }
    public required Name[] Constructors { get; init; }
    public required int NumNested { get; init; }
    public required bool IsRecursive { get; init; }

    /// <summary>Only up to Lean 4.37.</summary>
    public bool IsReflexive { get; init; }

    // The flags of Lean 4.38. For earlier versions they are computed.
    public bool IsImpredicative { get; init; }
    public bool IsK { get; init; }
    public bool HasProjections { get; init; }
    public bool HasEta { get; init; }
    public bool HasLargeElim { get; init; }
}

internal sealed class Constructor : Constant
{
    public required Name Inductive { get; init; }
    public required int Index { get; init; }
    public required int NumParams { get; init; }
    public required int NumFields { get; init; }
}

/// <summary>What a recursor gives for one constructor.</summary>
internal sealed record Rule(Name Constructor, int NumFields, Expr Value);

internal sealed class Recursor : Constant
{
    public required Name[] All { get; init; }
    public required int NumParams { get; init; }
    public required int NumIndices { get; init; }
    public required int NumMotives { get; init; }
    public required int NumMinors { get; init; }
    public required Rule[] Rules { get; init; }
    public required bool IsK { get; init; }

    /// <summary>declaration.h, get_major_idx.</summary>
    public int MajorIndex => NumParams + NumMotives + NumMinors + NumIndices;

    /// <summary>declaration.cpp, get_major_induct: the type whose elements it takes apart.</summary>
    public Name Major
    {
        get
        {
            Expr t = Type;
            for (int i = 0; i < MajorIndex; i++)
            {
                t = t.B;
            }

            return Terms.Head(t.A).Name;
        }
    }
}

/// <summary>The constants checked so far (kernel/environment.cpp).</summary>
internal sealed class Environment(Environment? below = null)
{
    private readonly Dictionary<Name, Constant> _constants = [];

    /// <summary>Whether the quotient constants have been added, which switches on their reduction.</summary>
    public bool HasQuotients { get; set; } = below?.HasQuotients ?? false;

    public Constant? Find(Name name) =>
        _constants.TryGetValue(name, out Constant? c) ? c : below?.Find(name);

    /// <summary>environment.cpp, environment::get.</summary>
    public Constant Get(Name name) =>
        Find(name) ?? throw new RefusedException($"unknown constant '{name}'");

    /// <summary>environment.cpp, check_name and add_core.</summary>
    public void Add(Constant c)
    {
        CheckNew(c.Name);
        _constants.Add(c.Name, c);
    }

    public void CheckNew(Name name)
    {
        if (Find(name) is not null)
        {
            throw new RefusedException($"'{name}' has already been declared");
        }
    }
}

// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;

namespace Diesis.Largo;

/// <summary>The search has no answer. Then the interpreter checks the declaration alone.</summary>
public sealed class NoAnswerException(string reason) : Exception(reason);

public enum ConstantKind
{
    /// <summary>A constant that never reduces, such as an axiom or a theorem.</summary>
    Other,
    Definition,
    Family,
    Constructor,
    Recursor,
}

/// <summary>A rule of a recursor.</summary>
public sealed class KnownRule
{
    public required int Constructor { get; init; }
    public required int Fields { get; init; }

    /// <summary>The pair of the right side.</summary>
    public required int RightSide { get; init; }

    /// <summary>The term under all binders of the right side.</summary>
    public required int Body { get; init; }

    /// <summary>The pair of the levels that the rule has for the constructor, or zero if they are the constructor's own.</summary>
    public required int Levels { get; init; }
}

/// <summary>What the search knows of a constant. Nothing of it needs trust.</summary>
public sealed class KnownConstant
{
    public required int Name { get; init; }
    public required int Type { get; init; }

    /// <summary>The value, or -1.</summary>
    public required int Value { get; init; }

    /// <summary>The names of the level parameters, and the same as a list of levels.</summary>
    public required int[] Parameters { get; init; }
    public required int Levels { get; init; }
    public ConstantKind Kind { get; set; }

    /// <summary>Of two definitions the one with the larger number is unfolded first. An abbreviation has the largest one, an opaque definition -1.</summary>
    public long Height { get; set; }

    // A family of inductive types.
    public bool HasEta { get; set; }
    public bool IsProposition { get; set; }
    public bool HasProjections { get; set; }
    public int[] Constructors { get; set; } = [];

    /// <summary>The pairs of the types of the projections.</summary>
    public int[] Projections { get; set; } = [];

    /// <summary>The sort that the type of the family ends in.</summary>
    public int EndSort { get; set; }

    // A constructor. A recursor has the family, too.
    public int LeadingParameters { get; set; }
    public int Fields { get; set; }
    public int Family { get; set; }

    // A recursor: the place of the argument that it looks at, and how many arguments come before the indices.
    public int Major { get; set; }
    public int Leading { get; set; }
    public bool LooksAtNoFields { get; set; }
    public KnownRule[] Rules { get; set; } = [];

    /// <summary>The place of the rule for this constructor, or -1.</summary>
    public int RuleFor(int constructor)
    {
        for (int i = 0; i < Rules.Length; i++)
        {
            if (Rules[i].Constructor == constructor) return i;
        }
        return -1;
    }
}

/// <summary>The constants by the number of their name.</summary>
public sealed class KnownConstants
{
    private readonly List<KnownConstant?> _all = [];

    public KnownConstant? this[int name]
    {
        get => (uint)name < (uint)_all.Count ? _all[name] : null;
        set
        {
            while (_all.Count <= name) _all.Add(null);
            _all[name] = value;
        }
    }

    /// <summary>A constant that the search needs.</summary>
    public KnownConstant Known(int name) => this[name] ?? throw new NoAnswerException("an unknown constant");
}

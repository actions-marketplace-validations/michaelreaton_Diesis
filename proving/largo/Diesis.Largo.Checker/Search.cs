// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using Diesis.Rules;

namespace Diesis.Largo;

/// <summary>Looks for the steps that show the type of a term, or that two terms are equal.</summary>
/// <remarks>
/// It works like an ordinary checker, and nothing here needs trust: what it gives back is the number of a fact that the rules have made, or a <see cref="NoAnswerException"/>.
/// Its "no" says only that it has found no way, so nothing is ever rejected because of it.
/// How deep it can go must not depend on when the runtime optimizes a method, and frames of code that is not optimized are much larger. So the methods that call each other ask for optimized code at once.
/// </remarks>
public sealed partial class Search
{
    /// <summary>For a reduction: the term stays as it is. For an equality: the search has not found the terms equal.</summary>
    private const int None = -1;

    /// <summary>What is remembered for a term.</summary>
    private const int Reduced = 0, ReducedCheaply = 1, ReducedFully = 2, Checked = 3, Typed = 4;

    private readonly Steps _steps;
    private readonly int[][] _known = new int[5][];
    private readonly List<(int What, int Term)> _set = [];
    private readonly EqualityTable _equalities = new();

    public Search(Steps steps)
    {
        _steps = steps;
        for (int i = 0; i < _known.Length; i++) _known[i] = new int[steps.Room];
        steps.Grown = room =>
        {
            for (int i = 0; i < _known.Length; i++) Array.Resize(ref _known[i], room);
        };
    }

    /// <summary>Forgets everything about the terms of one declaration. This has to come before the rules drop these terms.</summary>
    public void Forget(int terms, int largeNumbers)
    {
        foreach ((int what, int term) in _set) _known[what][term] = 0;
        _set.Clear();
        _equalities.Clear();
        _steps.Forget(terms, largeNumbers);
    }

    private int Known(int what, int term) => _known[what][term];

    private int Remember(int what, int term, int fact)
    {
        _known[what][term] = fact;
        _set.Add((what, term));
        return fact;
    }

    private int Kind(int term) => _steps.Kind(term);

    /// <summary>Whether the head of the term is this constant.</summary>
    private bool IsHeadedBy(int term, int name)
    {
        Node head = _steps.Term(_steps.Head(term));
        return head.Kind == Kinds.Constant && head.First == name;
    }
}

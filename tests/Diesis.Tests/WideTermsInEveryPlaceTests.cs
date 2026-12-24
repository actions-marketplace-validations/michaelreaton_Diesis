// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_V5
using System;
using System.Collections.Generic;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The terms past the thirtieth variable are looked for many at a time. Each has to be found wherever it
/// lies, also among the last ones of a file of any length.
/// </summary>
public sealed class WideTermsInEveryPlaceTests
{
    private static Node Const => new(ExprKind.Const, BinderInfo.Default, default, 0, 1, 0, 0);
    private static Node Var(uint v) => new(ExprKind.BVar, BinderInfo.Default, default, v + 1, v, 0, 0);
    private static Node App(uint loose, int fn, int arg) => new(ExprKind.App, BinderInfo.Default, default, loose, (uint)fn, (uint)arg, 0);

    private static WideWords Check(Node[] terms)
    {
        ulong[] words = ShapeNumbers.Number(terms, [], 0, ShapeNumbers.SlotsFor(terms.Length), out ShapeNumbers.WideNames wide);
        var plain = new WideWords(terms);
        plain.Near(words, wide, named: true);
        return plain;
    }

    [Fact]
    public void One_wide_term_is_found_at_every_place_of_every_length()
    {
        // A set takes two words, and all sets no more than there are terms. The first word stands for none.
        for (int length = 3; length <= 100; length++)
        {
            for (int place = 0; place < length; place++)
            {
                var terms = new Node[length];
                Array.Fill(terms, Const);
                terms[place] = Var(40);
                WideWords plain = Check(terms);
                Assert.Equal((1, 0, 0), (plain.Wide, plain.Unnamed, plain.Full));
            }
        }
    }

    // One term and its copy, one variable further, at every pair of places.
    [Fact]
    public void A_copy_is_found_at_every_distance()
    {
        const int Length = 80;
        for (int first = 3; first < Length; first++)
        {
            for (int second = first + 1; second < Length; second++)
            {
                var terms = new Node[Length];
                Array.Fill(terms, Const);
                (terms[1], terms[2]) = (Var(40), Var(41));
                (terms[first], terms[second]) = (App(41, 0, 1), App(42, 0, 2));
                WideWords plain = Check(terms);
                Assert.Equal((4, 1, 0), (plain.Wide, plain.Copies, plain.Missed));
            }
        }
    }
}
#endif

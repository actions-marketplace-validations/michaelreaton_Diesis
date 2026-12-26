// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Text;
using Diesis.Second;
using Diesis.Tests.Rulebook;
using Xunit;
using Member = Diesis.Tests.Rulebook.Member;

namespace Diesis.Tests;

/// <summary>What a numeral asks of the <c>Nat</c> in the file.</summary>
public class NumeralTypeTests
{
    /// <summary>
    /// Lean gives every numeral the type <c>Nat</c> and does not ask how the file writes the types of <c>Nat</c> and its constructors. Types that are
    /// equal to those of Lean's have to do here too. Lean's own kernel accepts these files.
    /// </summary>
    [Theory]
    [InlineData("4.36.0")]
    [InlineData("4.37.1")]
    [InlineData("4.38.0-rc1")]
    public void It_takes_numerals_however_the_types_of_Nat_are_written(string version)
    {
        static T Head(T t) => t is TApp { F: TBind { IsPi: false } f, A: var a } ? f.Body.Instantiate(a) : t;
        T nat = T.C("Nat");
        T Same(T type, T below) => T.Lam(T.Local("x", below), type)[T.Prop];
        TLocal it = T.Local("x", T.Type0);
        T again = T.Lam(it, it)[nat];
        var wrong = new List<string>();
        foreach ((string what, T type, T number) in new[]
        {
            ("as Lean", T.Type0, nat), ("a type to compute", Same(T.Type0, T.Type0), nat), ("max 1 1", T.Sort(Rulebook.Lv.Max(Rulebook.Lv.One, Rulebook.Lv.One)), nat),
            ("imax 0 1", T.Sort(Rulebook.Lv.IMax(Rulebook.Lv.Zero, Rulebook.Lv.One)), nat), ("succ of a type to compute", T.Type0, again), ("both", Same(T.Type0, T.Type0), again),
        })
        {
            var book = new Book(version);
            book.Inductive(new Family { Whnf = Head, Types = [new Member("Nat", type, [new Ctor("Nat.zero", nat), new Ctor("Nat.succ", T.Arrow(number, nat))])] });
            book.Def("three", nat, T.Nat("3"));
            book.Def("more", nat, T.C("Nat.succ")[T.Nat("3")]);
            SecondAnswer answer = SecondKernel.Check(new MemoryStream(Encoding.UTF8.GetBytes(book.Text)), true);
            if (answer.Verdict != SecondVerdict.Accepted) wrong.Add($"{what}: {answer.Verdict} {answer.Declaration} {answer.Reason}");
        }
        Assert.Empty(wrong);
    }
}

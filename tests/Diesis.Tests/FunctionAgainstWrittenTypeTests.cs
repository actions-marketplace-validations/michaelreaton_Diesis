// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// A function in the place of an argument is checked against the type that is expected there. Its
/// domains and the type of its body are compared with that type written out. A difference in any one
/// part must be found, at the first call and after the domain has been met often.
/// </summary>
public sealed class FunctionAgainstWrittenTypeTests
{
    // Constants 0 to 2 are values, 3 and 4 functions of one argument, 5 and 6 functions of two.
    private sealed record Term(int Head, params Term[] Args);
    private const int Outer = -1, Inner = -2;

    private static Term Random(Random random, int depth, bool inner)
    {
        int kind = depth == 0 ? 0 : random.Next(4);
        if (kind == 0) return new Term(random.Next(4) switch { 0 => random.Next(3), 1 when inner => Inner, _ => Outer });
        return kind == 1
            ? new Term(3 + random.Next(2), Random(random, depth - 1, inner))
            : new Term(5 + random.Next(2), Random(random, depth - 1, inner), Random(random, depth - 1, inner));
    }

    // The term with one constant or variable changed, once for each of them.
    private static IEnumerable<Term> Changed(Term t)
    {
        yield return new Term(t.Head switch { Inner => Outer, Outer => 1, 0 => 1, 1 => 2, 2 => 0, 3 => 4, 4 => 3, 5 => 6, _ => 5 }, t.Args);
        for (int i = 0; i < t.Args.Length; i++)
            foreach (Term other in Changed(t.Args[i]))
                yield return new Term(t.Head, [.. t.Args.Select((a, j) => j == i ? other : a)]);
    }

    public enum Shape { Result, Domain, SecondDomainAndResult }

    [Theory]
    [InlineData(Shape.Result, 1)]
    [InlineData(Shape.Result, 2)]
    [InlineData(Shape.Domain, 3)]
    [InlineData(Shape.Domain, 4)]
    [InlineData(Shape.SecondDomainAndResult, 5)]
    [InlineData(Shape.SecondDomainAndResult, 6)]
    public void A_difference_in_any_part_of_the_type_of_a_function_is_found(Shape shape, int seed)
    {
        var names = new NameTable();
        var levels = new LevelArena();
        var a = new ExprArena(levels);
        var tc = new TypeChecker(new Env(), a) { UseValueChecker = true };
        NameId N(string s) => names.FromParts(s);
        ExprId Pi(ExprId d, ExprId b) => a.Forall(N("x"), d, b);
        ExprId Lam(ExprId d, ExprId b) => a.Lam(N("x"), d, b);
        ExprId Axiom(string name, ExprId type)
        {
            tc.AddDeclaration(ConstantKind.Axiom, N(name), [], type, null);
            return a.Const(N(name), []);
        }

        ExprId type0 = a.Sort(levels.Literal(1));
        ExprId t = Axiom("T", type0);
        ExprId one = Pi(t, t), two = Pi(t, Pi(t, t));
        ExprId[] constants = [Axiom("a", t), Axiom("b", t), Axiom("c", t), Axiom("f", one), Axiom("g", one), Axiom("h", two), Axiom("k", two)];
        ExprId p = Axiom("P", Pi(t, Pi(t, type0)));
        ExprId make = Axiom("make", Pi(t, Pi(t, a.App(a.App(p, a.BVar(1)), a.BVar(0)))));
        ExprId Build(Term e, uint outer, uint inner)
            => e.Args.Aggregate(e.Head switch { Outer => a.BVar(outer), Inner => a.BVar(inner), _ => constants[e.Head] }, (f, x) => a.App(f, Build(x, outer, inner)));
        ExprId Of(ExprId head, Term l, Term r, uint outer, uint inner) => a.App(a.App(head, Build(l, outer, inner)), Build(r, outer, inner));

        ExprId Type(Term l, Term r, Term m) => shape switch
        {
            Shape.Result => Pi(t, Of(p, l, r, 1, 0)),
            Shape.Domain => Pi(Of(p, l, r, 0, 0), t),
            _ => Pi(t, Pi(Of(p, l, r, 1, 0), Of(p, m, l, 2, 1))),
        };
        // The function that has this type and no other.
        ExprId Function(Term l, Term r, Term m, Term last) => shape switch
        {
            Shape.Result => Lam(t, Of(make, l, r, 1, 0)),
            Shape.Domain => Lam(Of(p, l, r, 0, 0), constants[0]),
            _ => Lam(t, Lam(Of(p, l, r, 1, 0), Of(make, m, last, 2, 1))),
        };

        var random = new Random(seed);
        int refused = 0;
        for (int n = 0; n < 30; n++)
        {
            bool inner = shape != Shape.Domain;
            Term l = Random(random, 2, inner), r = Random(random, 2, inner), m = Random(random, 2, inner);
            ExprId use = Axiom($"use{n}", Pi(t, Pi(Type(l, r, m), t)));
            int made = 0;
            void Call(ExprId function, bool good)
            {
                void Check() => tc.AddDeclaration(ConstantKind.Definition, N($"call{n}_{made++}"), [], one, Lam(t, a.App(a.App(use, a.BVar(0)), function)));
                if (good) { Check(); return; }
                refused++;
                Assert.Throws<TypeCheckException>(Check);
            }

            Call(Function(l, r, m, l), good: true);
            foreach (Term other in Changed(l)) Call(Function(other, r, m, l), good: false);
            foreach (Term other in Changed(r)) Call(Function(l, other, m, l), good: false);
            if (shape == Shape.SecondDomainAndResult)
            {
                foreach (Term other in Changed(m)) Call(Function(l, r, other, l), good: false);
                foreach (Term other in Changed(l)) Call(Function(l, r, m, other), good: false);
            }
            for (int again = 0; again < 6; again++) Call(Function(l, r, m, l), good: true);
        }

        Assert.True(refused > 100, $"{refused}");
    }
}

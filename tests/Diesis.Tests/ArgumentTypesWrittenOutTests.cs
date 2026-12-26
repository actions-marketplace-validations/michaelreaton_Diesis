// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Linq;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Types of arguments that have no prepared pattern: they are written out and compared. A wrong
/// one must be refused at every place where that happens, at the first use and at later ones.
/// </summary>
public sealed class ArgumentTypesWrittenOutTests
{
    private sealed class World
    {
        private readonly NameTable _names = new();
        private int _made;
        public ExprArena A { get; } = new(new LevelArena());
        public TypeChecker Tc { get; }
        public ExprId Type0 { get; }
        public ExprId T { get; }
        public ExprId P { get; }
        public ExprId F { get; }
        public ExprId[] Atoms { get; }

        public World()
        {
            Tc = new TypeChecker(new Env(), A) { UseValueChecker = true };
            Type0 = A.Sort(A.Levels.Literal(1));
            T = Axiom("T", Type0);
            P = Axiom("P", Pi(T, Pi(T, Type0)));
            F = Axiom("f", Pi(T, Pi(T, T)));
            Atoms = [Axiom("a", T), Axiom("b", T), Axiom("c", T)];
        }

        public NameId N(string s) => _names.FromParts(s);
        public ExprId V(int i) => A.BVar((uint)i);
        public ExprId Pi(ExprId d, ExprId b) => A.Forall(N("x"), d, b);
        public ExprId Lam(ExprId d, ExprId b) => A.Lam(N("x"), d, b);
        public ExprId App(ExprId f, params ReadOnlySpan<ExprId> args)
        {
            foreach (ExprId x in args) f = A.App(f, x);
            return f;
        }

        public ExprId Axiom(string name, ExprId type)
        {
            Tc.AddDeclaration(ConstantKind.Axiom, N(name), [], type, null);
            return A.Const(N(name), []);
        }

        public void Check(bool good, ExprId type, ExprId value)
        {
            void Add() => Tc.AddDeclaration(ConstantKind.Definition, N($"case{_made++}"), [], type, value);
            if (good) Add();
            else Assert.Throws<TypeCheckException>(Add);
        }
    }

    /// <summary>
    /// An abbreviation around a type with more parts than a pattern has. The argument has the type
    /// without the abbreviation, so only the comparison with the type inside can say no.
    /// </summary>
    [Fact]
    public void A_wrapper_around_a_type_that_is_too_large_for_a_pattern_is_compared()
    {
        var w = new World();
        w.Tc.AddDeclaration(ConstantKind.Definition, w.N("wrap"), [], w.Pi(w.Type0, w.Type0), w.Lam(w.Type0, w.V(0)), ReducibilityKind.Abbrev);
        ExprId wrap = w.A.Const(w.N("wrap"), []);
        // P (f (f ... x) x) y with one constant at some depth.
        ExprId Large(int depth, int at, ExprId constant, ExprId x, ExprId y)
        {
            ExprId t = x;
            for (int i = 0; i < depth; i++) t = w.App(w.F, t, i == at ? constant : x);
            return w.App(w.P, t, y);
        }

        foreach (int depth in (int[])[1, 4, 7, 8, 9, 12, 20])
        {
            ExprId called = w.Axiom($"called{depth}", w.Pi(w.T, w.Pi(w.T, w.Pi(w.App(wrap, Large(depth, 0, w.Atoms[0], w.V(1), w.V(0))), w.T))));
            ExprId Right(int up) => Large(depth, 0, w.Atoms[0], w.V(up + 1), w.V(up));
            ExprId[] wrong =
            [
                Large(depth, 0, w.Atoms[1], w.V(1), w.V(0)), Large(depth, 0, w.Atoms[0], w.V(1), w.V(1)),
                Large(depth, 0, w.Atoms[0], w.V(0), w.V(0)), Large(depth, 0, w.V(1), w.V(1), w.V(0)),
            ];
            void Call(ExprId type, bool good) => w.Check(good, w.Pi(w.T, w.Pi(w.T, w.Pi(type, w.T))),
                w.Lam(w.T, w.Lam(w.T, w.Lam(type, w.App(called, w.V(2), w.V(1), w.V(0))))));
            for (int use = 0; use < 24; use++)
            {
                Call(Right(0), good: true);
                Call(wrong[use % wrong.Length], good: false);
            }
        }
    }

    /// <summary>A function under another one is closed and was checked before on its own: its type is known and must still be compared.</summary>
    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    [InlineData(3)]
    public void A_function_whose_type_is_known_is_compared_with_the_type_expected_there(int parameters)
    {
        var w = new World();
        ExprId make = w.Axiom("make", w.Pi(w.T, w.Pi(w.T, w.App(w.P, w.V(1), w.V(0)))));
        ExprId Many(ExprId end, Func<ExprId, ExprId, ExprId> binder) => Enumerable.Range(0, parameters).Aggregate(end, (e, _) => binder(w.T, e));
        // T -> ... -> P l r, and the only functions of these types.
        ExprId Type(int l, int r) => Many(w.App(w.P, w.Atoms[l], w.Atoms[r]), w.Pi);
        ExprId Function(int l, int r) => Many(w.App(make, w.Atoms[l], w.Atoms[r]), w.Lam);
        ExprId both = w.Axiom("both", w.Pi(w.T, w.Pi(w.T, w.T)));
        for (int l = 0; l < 3; l++)
            for (int r = 0; r < 3; r++)
            {
                ExprId alone = w.Axiom($"alone{l}{r}", w.Pi(Type(l, r), w.T));
                // Its parameter has a type with the variable in it, so the outer function is open and the inner one is not.
                ExprId under = w.Axiom($"under{l}{r}", w.Pi(w.T, w.Pi(w.Pi(w.App(w.P, w.V(0), w.V(0)), Type(l, r)), w.T)));
                for (int l2 = 0; l2 < 3; l2++)
                    for (int r2 = 0; r2 < 3; r2++)
                    {
                        ExprId known = Function(l2, r2);
                        ExprId fits = w.Axiom($"fits{l}{r}{l2}{r2}", w.Pi(Type(l2, r2), w.T));
                        ExprId call = w.App(under, w.V(0), w.Lam(w.App(w.P, w.V(0), w.V(0)), known));
                        w.Check(l == l2 && r == r2, w.Pi(w.T, w.T), w.Lam(w.T, w.App(both, w.App(fits, known), call)));
                    }

                w.Check(true, w.Pi(w.T, w.T), w.Lam(w.T, w.App(alone, Function(l, r))));
            }
    }

    public static TheoryData<int> Lengths => [1, 2, 3, 8, 9, 16, 17, 30, 31, 32, 33, 34, 40, 63, 64, 65, 70];

    /// <summary>
    /// A constant with that many parameters, of which every third has a type over the two before it and the
    /// next one that type's own argument. Every argument in turn gets a wrong type.
    /// </summary>
    [Theory]
    [MemberData(nameof(Lengths))]
    public void Every_argument_of_a_long_call_is_compared(int length)
    {
        var w = new World();
        ExprId make = w.Axiom("make", w.Pi(w.T, w.Pi(w.T, w.App(w.P, w.V(1), w.V(0)))));
        ExprId id = w.Axiom("id", w.Pi(w.Type0, w.Pi(w.V(0), w.V(1))));
        // Kinds of parameters: 0 and 1 a value, 2 of type P x (f y a), 3 a type, 4 of the type just given.
        int Kind(int i) => i % 5;
        ExprId type = w.T;
        for (int i = length - 1; i >= 0; i--)
            type = w.Pi(Kind(i) switch
            {
                2 => w.App(w.P, w.V(1), w.App(w.F, w.V(0), w.Atoms[0])),
                3 => w.Type0,
                4 => w.V(0),
                _ => w.T,
            }, type);
        ExprId called = w.Axiom("called", type);
        // Under a variable of type T, so that the call is open. Which argument is wrong, or none.
        ExprId[] Arguments(int wrong) =>
        [
            .. Enumerable.Range(0, length).Select(i => Kind(i) switch
            {
                2 => w.App(make, w.V(0), w.App(w.F, w.Atoms[1], w.Atoms[i == wrong ? 2 : 0])),
                3 => i == wrong ? w.V(0) : w.App(w.P, w.V(0), w.V(0)),
                4 => w.App(make, w.V(0), i == wrong ? w.Atoms[0] : w.V(0)),
                0 => i == wrong ? w.T : w.V(0),
                _ => i == wrong ? w.T : w.Atoms[1],
            }),
        ];
        for (int use = 0; use < 3; use++)
        {
            w.Check(true, w.Pi(w.T, w.T), w.Lam(w.T, w.App(called, Arguments(-1))));
            for (int wrong = 0; wrong < length; wrong++)
                w.Check(false, w.Pi(w.T, w.T), w.Lam(w.T, w.App(called, Arguments(wrong))));
            // Through another function, so that the arguments are checked below an application as well.
            w.Check(true, w.Pi(w.T, w.T), w.Lam(w.T, w.App(id, w.T, w.App(called, Arguments(-1)))));
        }
    }
}

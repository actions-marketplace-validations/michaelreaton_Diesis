// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Linq;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// One term can stand for two values in the type that a call returns: under an arrow its variables
/// count one binder more. A compiled plan that has the value of the one must not give it for the other.
/// </summary>
public sealed class PlanDepthTests
{
    [Theory]
    [InlineData(true, true, 1)]
    [InlineData(true, false, 1)]
    [InlineData(false, true, 1)]
    [InlineData(false, false, 1)]
    [InlineData(true, true, 2)]
    [InlineData(true, false, 2)]
    public void A_term_under_an_arrow_and_beside_it_has_two_values(bool useValueChecker, bool arrowFirst, int arrows)
    {
        var names = new NameTable();
        var levels = new LevelArena();
        var arena = new ExprArena(levels);
        var tc = new TypeChecker(new Env(), arena) { UseValueChecker = useValueChecker };
        NameId N(string name) => names.FromParts(name);
        ExprId C(string name) => arena.Const(N(name), []);
        ExprId type = arena.Sort(levels.Literal(1));
        void Axiom(string name, ExprId of) => tc.AddDeclaration(ConstantKind.Axiom, N(name), [], of, null);
        ExprId Arrow(ExprId from, ExprId to) => arena.Forall(N("x"), from, to);
        Axiom("T", type);
        ExprId t = C("T");
        foreach (string atom in new[] { "a", "b", "c" }) Axiom(atom, t);
        Axiom("g", Arrow(t, Arrow(t, t)));
        Axiom("P", Arrow(t, type));
        Axiom("K", Arrow(type, Arrow(type, type)));

        ExprId G(ExprId first, ExprId second) => arena.App(arena.App(C("g"), first), second);
        ExprId Return(ExprId under, ExprId beside)
        {
            ExprId arrow = arena.App(C("P"), under), plain = arena.App(C("P"), beside);
            for (int i = 0; i < arrows; i++) arrow = Arrow(t, arrow);
            return arena.App(arena.App(C("K"), arrowFirst ? arrow : plain), arrowFirst ? plain : arrow);
        }

        // Five variables. The term reads the first two of the last ones beside the arrow, and those next to them under it.
        uint shift = (uint)arrows;
        ExprId shared = G(arena.BVar(shift), arena.BVar(shift + 1));
        ExprId of = Return(shared, shared);
        for (int i = 0; i < 5; i++) of = Arrow(t, of);
        Axiom("f", of);

        // Often enough that the plan is compiled and used, with other values each time.
        string[] atoms = ["a", "b", "c"];
        for (int round = 0; round < 9; round++)
        {
            ExprId[] given = [.. Enumerable.Range(0, 5).Select(i => C(atoms[(i / 2 + round) % 3]))];
            ExprId call = C("f");
            foreach (ExprId argument in given) call = arena.App(call, argument);
            // Variable 0 is the last argument.
            ExprId At(uint variable) => given[4 - (int)variable];
            ExprId under = G(At(0), At(1)), beside = G(At(shift), At(shift + 1));
            Assert.NotEqual(under, beside);
            tc.AddDeclaration(ConstantKind.Definition, N("d" + round), [], Return(under, beside), call);
            foreach (ExprId wrong in new[] { Return(under, under), Return(beside, beside), Return(beside, under) })
                Assert.Throws<TypeCheckException>(() => tc.AddDeclaration(ConstantKind.Definition, N("w" + round), [], wrong, call));
        }
    }
}

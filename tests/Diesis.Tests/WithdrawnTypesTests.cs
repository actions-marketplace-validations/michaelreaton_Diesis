// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// What was inferred with a constant that was taken back does not answer for another constant that
/// is declared under the same name afterwards.
/// </summary>
public sealed class WithdrawnTypesTests
{
    private sealed class World
    {
        internal readonly NameTable Names = new();
        internal readonly LevelArena Levels = new();
        internal readonly ExprArena A;
        internal readonly TypeChecker Tc;
        internal World(bool useValueChecker)
        {
            A = new ExprArena(Levels);
            Tc = new TypeChecker(new Env(), A) { UseValueChecker = useValueChecker, MotiveUniverse = Names.FromParts("u") };
        }
        internal NameId N(string s) => Names.FromParts(s);
        internal ExprId C(string s) => A.Const(N(s), []);
        internal ExprId Prop => A.Sort(LevelArena.Zero);
        internal void Axiom(string s, ExprId type) => Tc.AddDeclaration(ConstantKind.Axiom, N(s), [], type, null);
        internal bool Proves(string s, ExprId type, ExprId value)
        {
            Exception? refused = Record.Exception(() => Tc.AddDeclaration(ConstantKind.Theorem, N(s), [], type, value));
            Assert.True(refused is null or TypeCheckException, refused?.ToString());
            return refused is null;
        }
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void An_axiom_that_was_not_kept_leaves_no_type_behind(bool useValueChecker)
    {
        var w = new World(useValueChecker);
        w.Axiom("Absurd", w.Prop);
        w.Axiom("Fine", w.Prop);
        using (w.Tc.OpenAdmission())
        {
            w.Axiom("c", w.C("Absurd"));
            Assert.True(w.Proves("t", w.C("Absurd"), w.C("c")));
        }
        w.Axiom("c", w.C("Fine"));
        Assert.False(w.Proves("false", w.C("Absurd"), w.C("c")));
        Assert.True(w.Proves("fine", w.C("Fine"), w.C("c")));
    }

    // The same for a constant with a universe, whose type is written anew for each universe it is used at.
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void An_axiom_with_a_universe_that_was_not_kept_leaves_no_type_behind(bool useValueChecker)
    {
        var w = new World(useValueChecker);
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("Absurd"), [w.N("v")], w.Prop, null);
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("Fine"), [w.N("v")], w.Prop, null);
        LevelId v = w.Levels.Param(w.N("v")), one = w.Levels.Literal(1);
        ExprId c = w.A.Const(w.N("c"), [one]), absurd = w.A.Const(w.N("Absurd"), [one]), fine = w.A.Const(w.N("Fine"), [one]);
        using (w.Tc.OpenAdmission())
        {
            w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("c"), [w.N("v")], w.A.Const(w.N("Absurd"), [v]), null);
            Assert.True(w.Proves("t", absurd, c));
        }
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("c"), [w.N("v")], w.A.Const(w.N("Fine"), [v]), null);
        Assert.False(w.Proves("false", absurd, c));
        Assert.True(w.Proves("fine", fine, c));
    }

    // The constructor of the first family has the type that the theorem states. The family is refused
    // for its second constructor, and the next one has a constructor of the same name.
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_family_that_was_refused_leaves_no_type_behind(bool useValueChecker)
    {
        var w = new World(useValueChecker);
        w.Axiom("P", w.Prop);
        ExprId type0 = w.A.Sort(w.Levels.Literal(1)), i = w.C("I");
        ConstructorDecl mk = new(w.N("mk"), i), wrong = new(w.N("wrong"), w.C("P"));
        ConstructorDecl two = new(w.N("mk"), w.A.Forall(w.N("p"), w.C("P"), i));
        for (int round = 0; round < 2; round++)
            Assert.ThrowsAny<Exception>(() => w.Tc.AddInductive(new InductiveDecl(w.N("I"), [], type0, 0, 0, [mk, wrong]), w.N("rec")));
        w.Tc.AddInductive(new InductiveDecl(w.N("I"), [], type0, 0, 0, [two]), w.N("rec"));
        ExprId id = w.A.Lam(w.N("x"), i, w.A.BVar(0)), arrow = w.A.Forall(w.N("p"), w.C("P"), i);
        Assert.ThrowsAny<TypeCheckException>(() => w.Tc.AddDeclaration(ConstantKind.Definition, w.N("bad"), [], i, w.C("mk")));
        Assert.ThrowsAny<TypeCheckException>(() => w.Tc.AddDeclaration(ConstantKind.Definition, w.N("bad"), [], i, w.A.App(id, w.C("mk"))));
        w.Tc.AddDeclaration(ConstantKind.Definition, w.N("good"), [], arrow, w.C("mk"));
    }

    // What one checker takes back another one may have used. Checker "second" could keep a theorem
    // that names "c", and the type it kept for "c" would answer for the next constant of that name.
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void An_environment_with_two_checkers_only_grows(bool useValueChecker)
    {
        var w = new World(useValueChecker);
        w.Axiom("P", w.Prop);
        TypeChecker second;
        using (w.Tc.OpenAdmission())
        {
            w.Axiom("c", w.C("P"));
            Assert.Throws<InvalidOperationException>(() => new TypeChecker(w.Tc.Environment, w.A));
        }
        second = new TypeChecker(w.Tc.Environment, w.A) { UseValueChecker = useValueChecker, MotiveUniverse = w.N("u") };
        Assert.Throws<InvalidOperationException>(() => w.Tc.OpenAdmission());
        Assert.Throws<InvalidOperationException>(() => second.OpenAdmission());
        // A family that is refused half way would be taken back as well.
        InductiveDecl family = new(w.N("I"), [], w.A.Sort(w.Levels.Literal(1)), 0, 0, [new(w.N("mk"), w.C("I"))]);
        Assert.Throws<InvalidOperationException>(() => second.AddInductive(family, w.N("rec")));
        Assert.False(w.Tc.Environment.Contains(w.N("I")));
        // Without an admission both add constants, and each reads those of the other.
        w.Axiom("c", w.C("P"));
        second.AddDeclaration(ConstantKind.Theorem, w.N("t"), [], w.C("P"), w.C("c"));
        Assert.True(w.Proves("t2", w.C("P"), w.C("t")));
    }

    // Admissions nest, and one that was closed is no reason to refuse a second checker.
    [Fact]
    public void A_second_checker_may_come_when_every_admission_is_closed()
    {
        var w = new World(true);
        w.Axiom("P", w.Prop);
        using (w.Tc.OpenAdmission())
        {
            using (InductiveAdmission inner = w.Tc.OpenAdmission()) inner.Commit();
            Assert.Throws<InvalidOperationException>(() => new TypeChecker(w.Tc.Environment, w.A));
        }
        Assert.True(new TypeChecker(w.Tc.Environment, w.A).IsDefEq(w.C("P"), w.C("P")));
    }
}

// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The check of a term counts the universe levels at each of its constants, so evaluation inside
/// a check does not count them again. These tests put a constant with another number of levels
/// wherever a declaration can hold one. Each must end in the ordinary refusal, never in a fault
/// and never in an acceptance, on one thread and in a fork that reads such a declaration
/// before its own check has refused it.
/// </summary>
public abstract class LevelCountInChecksTestsBase(ValueKernelClassGuard guard) : DualKernelTestBase(guard)
{
    private Fixture NewFixture() => new(UseValueChecker);

    private sealed class Fixture
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }

        public Fixture(bool useValueChecker)
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(Env, Arena) { MotiveUniverse = Names.FromParts("u"), UseValueChecker = useValueChecker };
            NameId u = N("u"), v = N("v");
            LevelId pu = Levels.Param(u), pv = Levels.Param(v);
            ExprId sortU = Arena.Sort(pu);

            // Nat with its recursor, which takes one level.
            Tc.AddInductive(new InductiveDecl(N("Nat"), [], Type0, 0, 0,
            [
                new ConstructorDecl(Names.Str(N("Nat"), "zero"), C("Nat")),
                new ConstructorDecl(Names.Str(N("Nat"), "succ"), Arrow(C("Nat"), C("Nat"))),
            ]), Names.Str(N("Nat"), "rec"));

            // k.{u} : Type := Nat, whose value names no level, and id.{u}, whose value does.
            Tc.AddDeclaration(ConstantKind.Definition, N("k"), [u], Type0, C("Nat"));
            Tc.AddDeclaration(ConstantKind.Definition, N("id"), [u],
                Arena.Forall(N("A"), sortU, Arrow(Arena.BVar(0), Arena.BVar(1))),
                Arena.Lam(N("A"), sortU, Arena.Lam(N("a"), Arena.BVar(0), Arena.BVar(0))));
            // two.{u, v} takes two, and Box.{u} is a family with one.
            Tc.AddDeclaration(ConstantKind.Definition, N("two"), [u, v],
                Arrow(sortU, Arrow(Arena.Sort(pv), sortU)),
                Arena.Lam(N("A"), sortU, Arena.Lam(N("B"), Arena.Sort(pv), Arena.BVar(1))));
            Tc.AddDeclaration(ConstantKind.Axiom, N("Box"), [u], Arrow(sortU, Type0), null);
            Tc.AddDeclaration(ConstantKind.Axiom, N("box"), [u],
                Arena.Forall(N("A"), sortU, Arena.App(C("Box", pu), Arena.BVar(0))), null);
            Tc.AddDeclaration(ConstantKind.Axiom, N("n"), [], C("Nat"), null);
        }

        public ExprId Type0 => Arena.Sort(Levels.Literal(1));
        public NameId N(string s) => Names.FromParts(s);
        public ExprId C(string s, params LevelId[] us) => Arena.Const(N(s), us);
        public ExprId Arrow(ExprId a, ExprId b) => Arena.Forall(N("_"), a, b);
        public ExprId Apps(ExprId f, params ExprId[] args)
        {
            foreach (ExprId a in args) f = Arena.App(f, a);
            return f;
        }

        // As many levels as asked for, all Type's.
        public LevelId[] Ones(int count)
        {
            var levels = new LevelId[count];
            Array.Fill(levels, Levels.Literal(1));
            return levels;
        }

        /// <summary>A declaration whose constant named <paramref name="at"/> has <paramref name="count"/> levels.</summary>
        public (ExprId Type, ExprId Value) Declaration(string at, int count)
        {
            ExprId nat = C("Nat"), n = C("n"), one = C("k", Ones(1));
            ExprId K(string place) => at == place ? C("k", Ones(count)) : one;
            ExprId Id(string place) => at == place ? C("id", Ones(count)) : C("id", Ones(1));
            return at switch
            {
                "type" => (K(at), n),
                "value" => (Type0, K(at)),
                "argument" => (Type0, Apps(C("id", Levels.Literal(2)), Type0, K(at))),
                "type argument" => (nat, Apps(C("id", Ones(1)), K(at), n)),
                "head" => (nat, Apps(Id(at), nat, n)),
                "head alone" => (Arrow(nat, nat), Arena.App(Id(at), nat)),
                "head with more" => (nat, Apps(Id(at), Arrow(nat, nat), Arena.App(C("id", Ones(1)), nat), n)),
                "domain" => (Arrow(nat, nat), Arena.Lam(N("x"), K(at), Arena.BVar(0))),
                "body" => (Arrow(nat, Type0), Arena.Lam(N("x"), nat, K(at))),
                "let type" => (nat, Arena.Let(N("x"), K(at), n, Arena.BVar(0))),
                "let value" => (Type0, Arena.Let(N("x"), Type0, K(at), Arena.BVar(0))),
                "let body" => (Type0, Arena.Let(N("x"), nat, n, K(at))),
                "pi domain" => (Arrow(K(at), nat), Arena.Lam(N("x"), nat, Arena.BVar(0))),
                "family" => (Arena.App(at == "family" ? C("Box", Ones(count)) : C("Box", Ones(1)), one), Arena.App(C("box", Ones(1)), nat)),
                "rigid head" => (Arena.App(C("Box", Ones(1)), nat), Arena.App(C("box", Ones(count)), one)),
                "two" => (Type0, Apps(C("two", Ones(count)), nat, nat)),
                "recursor" => (nat, Apps(Arena.Const(Names.Str(N("Nat"), "rec"), Ones(count)),
                    Arena.Lam(N("_"), nat, one), n,
                    Arena.Lam(N("_"), nat, Arena.Lam(N("ih"), one, Arena.BVar(0))), n)),
                _ => throw new ArgumentOutOfRangeException(nameof(at)),
            };
        }
    }

    public static TheoryData<string, int> Places
    {
        get
        {
            var data = new TheoryData<string, int>();
            foreach (string at in new[]
            {
                "type", "value", "argument", "type argument", "head", "head alone", "head with more", "domain", "body",
                "let type", "let value", "let body", "pi domain", "family", "rigid head", "two", "recursor",
            })
                foreach (int count in new[] { 0, 1, 2, 3, 4 })
                    data.Add(at, count);
            return data;
        }
    }

    private static int Declared(string at) => at == "two" ? 2 : 1;

    [Theory]
    [MemberData(nameof(Places))]
    public void A_declaration_is_refused_exactly_when_a_constant_has_another_number_of_levels(string at, int count)
    {
        Fixture f = NewFixture();
        (ExprId type, ExprId value) = f.Declaration(at, count);
        void Add() => f.Tc.AddDeclaration(ConstantKind.Definition, f.N("d"), [], type, value);
        if (count == Declared(at)) Add();
        else Assert.Contains("universe parameters", Assert.Throws<TypeCheckException>(Add).Message, StringComparison.Ordinal);
    }

    [Theory]
    [MemberData(nameof(Places))]
    public void A_fork_that_reads_it_unchecked_ends_and_its_own_check_refuses_it(string at, int count)
    {
        Fixture f = NewFixture();
        (ExprId type, ExprId value) = f.Declaration(at, count);
        ConstantInfo d = f.Tc.Register(ConstantKind.Definition, f.N("d"), [], type, value);
        f.Tc.Register(ConstantKind.Axiom, f.N("Q"), [], f.Arrow(type, f.Type0), null);
        // Two that read it. The second has to unfold it for a comparison.
        ConstantInfo again = f.Tc.Register(ConstantKind.Definition, f.N("again"), [], type, f.C("d"));
        ConstantInfo same = f.Tc.Register(ConstantKind.Definition, f.N("same"), [],
            f.Arrow(f.Arena.App(f.C("Q"), f.C("d")), f.Arena.App(f.C("Q"), value)),
            f.Arena.Lam(f.N("x"), f.Arena.App(f.C("Q"), f.C("d")), f.Arena.BVar(0)));
        f.Tc.ScheduleRest();
        f.Arena.Freeze();
        f.Env.Freeze();
        TypeChecker fork = f.Tc.Fork(f.Arena.Fork(f.Levels.Fork()), null);

        if (count == Declared(at))
        {
            fork.CheckRegistered(d);
            fork.CheckRegistered(again);
            fork.CheckRegistered(same);
            return;
        }
        // What comes of reading it is worth nothing, but it must come. A fork that cannot go on
        // says so with an exception, and the single-threaded check decides.
        foreach (ConstantInfo reader in new[] { again, same })
        {
            Exception? ended = Record.Exception(() => fork.CheckRegistered(reader));
            Assert.True(ended is null or TypeCheckException or ArgumentException, ended?.ToString());
        }
        Assert.Throws<TypeCheckException>(() => fork.CheckRegistered(d));
    }
}

public sealed class LevelCountInChecksTests(ValueKernelClassGuard guard) : LevelCountInChecksTestsBase(guard)
{
    protected override bool UseValueChecker => true;
}

public sealed class LevelCountInChecksTests_TermKernel(ValueKernelClassGuard guard) : LevelCountInChecksTestsBase(guard)
{
    protected override bool UseValueChecker => false;
}

// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The variable of a <c>let</c> has the type that is written, and unfolds to its value. So has the parameter of a
/// function that is called. The value can have another type that is equal to the written one, and equality is not
/// transitive: <c>left = middle</c> and <c>middle = right</c> are found, <c>left = right</c> is not. Every answer
/// below is that of Lean 4.36.0 and 4.37.1, which agree.
/// </summary>
public sealed class WrittenTypeOfVariableTests
{
    private sealed class World
    {
        private readonly NameTable _names = new();
        internal readonly LevelArena Levels = new();
        internal readonly ExprArena A;
        internal readonly Env Env = new();
        internal readonly TypeChecker Tc;
        internal readonly ExprId Left, Middle, Right, E, Prop;
        internal readonly Dictionary<string, (ExprId Type, ExprId Value, bool Accepted)> Cases = [];
        private int _serial;

        internal World(bool useValueChecker)
        {
            A = new ExprArena(Levels);
            Tc = new TypeChecker(Env, A) { MotiveUniverse = N("u"), UseValueChecker = useValueChecker };
            Prop = A.Sort(LevelArena.Zero);
            ExprId type0 = A.Sort(Levels.Literal(1));
            Assume("P", Prop);
            ExprId pack = C("Pack"), branch = Arrow(C("P"), pack);
            Tc.AddInductive(new InductiveDecl(N("Pack"), [], Prop, 0, 0, [new ConstructorDecl(N("mk"), Arrow(branch, pack))]), N("rec"));
            Assume("h", pack); Assume("T", type0); Assume("v", C("T")); Assume("D", Arrow(C("T"), type0));
            ExprId minor = Fun(branch, Fun(Arrow(C("P"), C("T")), C("v")));
            Define("run", Arrow(pack, C("T")), Fun(pack, App(A.Const(N("rec"), [Levels.Literal(1)]), Fun(pack, C("T")), minor, X(0))));
            // sorts h does not come to a sort, though it equals sorts (mk fun _ => h), which comes to Prop.
            ExprId largeMinor = Fun(branch, Fun(Arrow(C("P"), type0), Prop));
            Define("sorts", Arrow(pack, type0), Fun(pack, App(A.Const(N("rec"), [Levels.Literal(2)]), Fun(pack, type0), largeMinor, X(0))));
            Assume("a2", App(C("sorts"), C("h")));
            Left = App(C("D"), App(C("run"), C("h")));
            Middle = App(C("D"), App(C("run"), App(C("mk"), Fun(C("P"), C("h")))));
            Right = App(C("D"), C("v"));

            // structure S (t : Type) where get : E; law : K t
            Assume("E", type0); E = C("E");
            Assume("K", Arrow(type0, Prop));
            Tc.AddInductive(new InductiveDecl(N("S"), [], Arrow(type0, type0), 1, 0,
                [new ConstructorDecl(N("S.mk"), A.Forall(N("t"), type0, Arrow(E, Arrow(K(X(1)), S(X(2))))))]), N("S.rec"));
            Assume("e", E); Assume("m", Middle); Assume("r", Right);
            Assume("k", K(Middle)); Assume("kr", K(Right)); Assume("s", S(Middle)); Assume("w", S(Right));
            Assume("g", Arrow(E, Middle)); Assume("g2", Arrow(E, Arrow(E, Middle))); Assume("gr", Arrow(E, Right));
            Assume("toKr", Arrow(E, K(Right))); Assume("toKl", Arrow(E, K(Left)));
            Assume("takeR", Arrow(Right, E)); Assume("takeL", Arrow(Left, E)); Assume("takeKr", Arrow(K(Right), E)); Assume("takeSr", Arrow(S(Right), E));
            Assume("two", Arrow(E, Arrow(E, E)));
            Assume("Q", Arrow(E, Prop)); Assume("Ql", Arrow(Left, Prop));
            Assume("q", A.Forall(N("x"), Right, App(C("Q"), App(C("takeR"), X(0)))));
            // Same x y, a proof of Same x x, and a use of Same x m, which has to see what x is.
            Assume("Same", Arrow(Middle, Arrow(Middle, Prop)));
            Assume("self", A.Forall(N("x"), Middle, App(C("Same"), X(0), X(0))));
            Assume("about", A.Forall(N("x"), Middle, Arrow(App(C("Same"), X(0), C("m")), App(C("Q"), C("e")))));
            // Eq.{l} t a b and refl.{l} t a. That the arguments are proofs shows only once l is 0.
            NameId l = N("l");
            ExprId sort = A.Sort(Levels.Param(l)), eq = A.Const(N("Eq"), [Levels.Param(l)]);
            Tc.AddDeclaration(ConstantKind.Axiom, N("Eq"), [l], A.Forall(N("t"), sort, Arrow(X(0), Arrow(X(1), Prop))), null);
            Tc.AddDeclaration(ConstantKind.Axiom, N("refl"), [l], A.Forall(N("t"), sort, A.Forall(N("a"), X(0), App(eq, X(1), X(0), X(0)))), null);
            // The same three types with a variable z : E in them.
            Assume("F", Arrow(E, Arrow(C("T"), type0)));
            void AssumeFor(string name, ExprId type) => Assume(name, A.Forall(N("z"), E, type));
            AssumeFor("mz", MiddleOf(0)); AssumeFor("rz", RightOf(0)); AssumeFor("gz", Arrow(E, MiddleOf(1)));
            AssumeFor("takeRz", Arrow(RightOf(0), E)); AssumeFor("takeLz", Arrow(LeftOf(0), E));
            AssumeFor("kz", K(MiddleOf(0))); AssumeFor("krz", K(RightOf(0)));
            AssumeFor("sz", S(MiddleOf(0))); AssumeFor("swz", S(RightOf(0)));
            AssumeFor("f3z", Arrow(E, Arrow(K(MiddleOf(1)), Arrow(E, K(RightOf(3)))))); AssumeFor("f4z", Arrow(E, Arrow(K(RightOf(1)), Arrow(E, K(LeftOf(3))))));
            AssumeFor("toKrz", Arrow(E, K(RightOf(1)))); AssumeFor("toKlz", Arrow(E, K(LeftOf(1))));
            // Functions from a proof and an e to a proof.
            Assume("f1", Arrow(K(Middle), Arrow(E, K(Right)))); Assume("f2", Arrow(K(Right), Arrow(E, K(Left))));
            AssumeFor("f1z", Arrow(K(MiddleOf(0)), Arrow(E, K(RightOf(2))))); AssumeFor("f2z", Arrow(K(RightOf(0)), Arrow(E, K(LeftOf(2)))));
            Assume("takeF1", Arrow(Arrow(K(Middle), Arrow(E, K(Right))), E)); Assume("takeF2", Arrow(Arrow(K(Right), Arrow(E, K(Left))), E));
            FillCases();
            FillOpenCases();
            FillFunctionCases();
        }

        private ExprId LeftOf(uint z) => App(C("F"), X(z), App(C("run"), C("h")));
        private ExprId MiddleOf(uint z) => App(C("F"), X(z), App(C("run"), App(C("mk"), Fun(C("P"), C("h")))));
        private ExprId RightOf(uint z) => App(C("F"), X(z), C("v"));

        // The types name a variable, which is where the type of a function that is called used to go wrong too.
        private void FillOpenCases()
        {
            ExprId m = App(C("mz"), X(0)), r = App(C("rz"), X(0)), left = LeftOf(0), middle = MiddleOf(0), right = RightOf(0);
            void Under(string name, bool accepted, ExprId type, ExprId value) => Add("z-" + name, accepted, Arrow(E, type), Fun(E, value));
            Under("data", false, right, Let(left, m, X(0)));
            Under("data-ok", true, middle, Let(left, m, X(0)));
            Under("turned", true, left, Let(middle, r, X(0)));
            Under("turned-ok", true, right, Let(middle, r, X(0)));
            Under("arg", false, E, Let(left, m, App(C("takeRz"), X(1), X(0))));
            Under("turned-arg", true, E, Let(middle, r, App(C("takeLz"), X(1), X(0))));
            Under("arg-inner", false, E, App(C("takeRz"), X(0), Let(left, m, X(0))));
            Under("call", false, right, Let(Arrow(E, LeftOf(1)), App(C("gz"), X(0)), App(X(0), X(1))));
            Under("proof", false, K(right), Let(K(left), App(C("kz"), X(0)), X(0)));
            Under("turned-proof", true, K(left), Let(K(middle), App(C("krz"), X(0)), X(0)));
            Under("beta", false, right, App(Fun(left, X(0)), m));
            Under("beta-ok", true, middle, App(Fun(left, X(0)), m));
            Under("beta-turned", true, left, App(Fun(middle, X(0)), r));
            Under("beta-arg", false, E, App(C("takeRz"), X(0), App(Fun(left, X(0)), m)));
            Under("beta-call", false, right, App(Fun(Arrow(E, LeftOf(1)), App(X(0), X(1))), App(C("gz"), X(0))));
            Under("beta-two", false, right, App(Fun(left, Fun(E, X(1))), m, X(0)));
            Under("beta-two-turned", true, left, App(Fun(middle, Fun(E, X(1))), r, X(0)));

            // The places from which the type of a call takes the type of the parameter, and a let whose type is found.
            Under("beta-field", false, K(right), App(Fun(S(left), A.Proj(N("S"), 1, X(0))), App(C("sz"), X(0))));
            Under("beta-field-turned", true, K(left), App(Fun(S(middle), A.Proj(N("S"), 1, X(0))), App(C("swz"), X(0))));
            Under("beta-let", false, right, App(Fun(left, Let(E, X(1), X(1))), m));
            Under("beta-let-turned", true, left, App(Fun(middle, Let(E, X(1), X(1))), r));
            Under("beta-many", false, ManyTo(40, RightOf(40)), App(Fun(left, Many(40, X(40))), m));
            Under("beta-many-turned", true, ManyTo(40, LeftOf(40)), App(Fun(middle, Many(40, X(40))), r));
            Under("let-in-call", false, right, App(Fun(E, Let(LeftOf(1), App(C("mz"), X(1)), X(0))), X(0)));
            Under("let-in-call-turned", true, left, App(Fun(E, Let(MiddleOf(1), App(C("rz"), X(1)), X(0))), X(0)));

            // The sort of a variable that is a type.
            ExprId stuck = App(C("sorts"), C("h")), toProp = App(C("sorts"), App(C("mk"), Fun(C("P"), C("h"))));
            Add("sort", false, Prop, Let(stuck, C("P"), Arrow(X(0), C("P"))));
            Add("sort-turned", true, Prop, Let(toProp, C("a2"), Arrow(X(0), C("P"))));
            Under("sort-of-call", false, Arrow(right, Prop), App(Fun(stuck, Fun(RightOf(1), Arrow(X(1), C("P")))), C("P")));
            Under("sort-of-call-turned", true, Arrow(right, Prop), App(Fun(toProp, Fun(RightOf(1), Arrow(X(1), C("P")))), C("a2")));
        }

        // Two function types are compared with one local for both, which has the domain of one of them.
        private void FillFunctionCases()
        {
            ExprId Same(ExprId t) => Fun(t, Fun(E, X(1)));
            ExprId Eq(ExprId t, ExprId x, ExprId y) => App(A.Const(N("Eq"), [LevelArena.Zero]), t, x, y);
            ExprId Refl(ExprId t, ExprId x) => App(A.Const(N("refl"), [LevelArena.Zero]), t, x);
            ExprId f = Arrow(K(Middle), Arrow(E, K(Middle))), fz = Arrow(K(MiddleOf(0)), Arrow(E, K(MiddleOf(2))));
            foreach (bool turned in (bool[])[false, true])
            {
                string name = turned ? "turned" : "plain";
                ExprId x = Same(K(turned ? Middle : Left)), y = C(turned ? "f2" : "f1");
                Add("pi-" + name, turned, Eq(f, x, y), Refl(f, x));
                Add("pi-swap-" + name, turned, Eq(f, y, x), Refl(f, y));
                ExprId xz = Same(K(turned ? MiddleOf(0) : LeftOf(0))), yz = App(C(turned ? "f2z" : "f1z"), X(0));
                Add("pi-z-" + name, turned, Arrow(E, Eq(fz, xz, yz)), Fun(E, Refl(fz, xz)));
                Add("pi-z-swap-" + name, turned, Arrow(E, Eq(fz, yz, xz)), Fun(E, Refl(fz, yz)));
                ExprId later = Arrow(E, Arrow(K(MiddleOf(1)), Arrow(E, K(MiddleOf(3)))));
                ExprId xl = Fun(E, Same(K(turned ? MiddleOf(1) : LeftOf(1)))), yl = App(C(turned ? "f4z" : "f3z"), X(0));
                Add("pi-later-" + name, turned, Arrow(E, Eq(later, xl, yl)), Fun(E, Refl(later, xl)));
                Add("pi-later-swap-" + name, turned, Arrow(E, Eq(later, yl, xl)), Fun(E, Refl(later, yl)));
                // The variable e is in the types, so that the type of the inner function is found anew.
                Add("pi-own-" + name, turned, Eq(Arrow(E, fz), Fun(E, xz), C(turned ? "f2z" : "f1z")), Refl(Arrow(E, fz), Fun(E, xz)));
                Add("pi-own-swap-" + name, turned, Eq(Arrow(E, fz), C(turned ? "f2z" : "f1z"), Fun(E, xz)), Refl(Arrow(E, fz), C(turned ? "f2z" : "f1z")));
                ExprId law = Arrow(E, K(MiddleOf(1))), to = App(C(turned ? "toKlz" : "toKrz"), X(0));
                ExprId withLet = Fun(E, Let(K(turned ? MiddleOf(1) : LeftOf(1)), App(C(turned ? "krz" : "kz"), X(1)), X(0)));
                Add("pi-with-let-" + name, turned, Arrow(E, Eq(law, withLet, to)), Fun(E, Refl(law, withLet)));
                Add("pi-with-let-swap-" + name, turned, Arrow(E, Eq(law, to, withLet)), Fun(E, Refl(law, to)));
                Add("pi-arg-" + name, turned, E, App(C(turned ? "takeF2" : "takeF1"), x));
                Add("pi-app-" + name, turned, E, App(C(turned ? "takeF2" : "takeF1"), App(Fun(E, x), C("e"))));
                Add("pi-let-" + name, turned, E, App(C(turned ? "takeF2" : "takeF1"), Let(E, C("e"), x)));
            }
        }

        private void FillCases()
        {
            ExprId e = C("e"), m = C("m"), r = C("r"), k = C("k"), kr = C("kr"), g = C("g");
            ExprId Id(ExprId t, ExprId x) => App(Fun(t, X(0)), x);
            ExprId Take(ExprId x) => App(C("takeR"), x);

            // The value has the type middle, the variable the type left.
            Add("data", false, Right, Let(Left, m, X(0)));
            Add("data-ok", true, Middle, Let(Left, m, X(0)));
            Add("proof", false, K(Right), Let(K(Left), k, X(0)));
            Add("proof-ok", true, K(Middle), Let(K(Left), k, X(0)));
            Add("arg", false, E, Let(Left, m, Take(X(0))));
            Add("arg-inner", false, E, Take(Let(Left, m, X(0))));
            Add("arg-proof", false, E, Let(K(Left), k, App(C("takeKr"), X(0))));
            Add("under", false, Arrow(E, Right), Fun(E, Let(Left, m, X(0))));
            Add("over", false, Arrow(E, Right), Let(Left, m, Fun(E, X(1))));
            Add("call", false, Right, Let(Arrow(E, Left), g, App(X(0), e)));
            Add("struct", false, E, Let(S(Left), C("s"), App(C("takeSr"), X(0))));
            Add("field", false, K(Right), Let(S(Left), C("s"), A.Proj(N("S"), 1, X(0))));
            Add("letlet", false, Right, Let(Left, m, Let(Left, X(0), X(0))));
            Add("statement", false, Prop, Let(Left, m, App(C("Q"), Take(X(0)))));
            Add("domain", false, Prop, Arrow(Let(Left, m, App(C("Q"), Take(X(0)))), C("P")));
            Add("prop", false, App(C("Q"), Take(m)), Let(Left, m, App(C("q"), X(0))));
            Add("fun-let", false, E, Let(Arrow(E, Left), Fun(E, m), Take(App(X(0), e))));

            // The value has the type right, the variable the type middle.
            Add("turned", true, Left, Let(Middle, r, X(0)));
            Add("turned-ok", true, Right, Let(Middle, r, X(0)));
            Add("turned-proof", true, K(Left), Let(K(Middle), kr, X(0)));
            Add("turned-under", true, Arrow(E, Left), Fun(E, Let(Middle, App(C("gr"), X(0)), X(0))));
            Add("turned-field", true, K(Left), Let(S(Middle), C("w"), A.Proj(N("S"), 1, X(0))));
            Add("turned-statement", true, Prop, Let(Middle, r, App(C("Ql"), X(0))));
            Add("turned-domain", true, Prop, Arrow(Let(Middle, r, App(C("Ql"), X(0))), C("P")));
            Add("turned-call", true, Left, Let(Arrow(E, Middle), C("gr"), App(X(0), e)));
            Add("plain", false, Left, r);

            // An application whose own type is the written one, while what it reduces to has another.
            Add("app-value", false, Right, Let(Left, Id(Left, m), X(0)));
            Add("app-value-under", false, Arrow(E, Right), Fun(E, Let(Left, Id(Left, App(g, X(0))), X(0))));
            Add("app-value-under-ok", true, Arrow(E, Middle), Fun(E, Let(Left, Id(Left, App(g, X(0))), X(0))));

            // A let that is called, where its type is found and not compared.
            Add("head", false, Right, App(Let(Arrow(E, Left), g, X(0)), e));
            Add("head-under", false, Arrow(E, Right), Fun(E, App(Let(Arrow(E, Left), App(C("g2"), X(0)), X(0)), X(0))));
            Add("head-under-ok", true, Arrow(E, Middle), Fun(E, App(Let(Arrow(E, Left), App(C("g2"), X(0)), X(0)), X(0))));
            Add("head-turned", true, Left, App(Let(Arrow(E, Middle), C("gr"), X(0)), e));

            // Two proofs that are functions. Their types are found while they are compared, and not checked.
            ExprId law = Arrow(E, K(Middle)), first = Fun(E, Let(K(Left), k, X(0))), second = Fun(E, Let(K(Middle), kr, X(0)));
            Add("function-proofs", false, App(A.Const(N("Eq"), [LevelArena.Zero]), law, first, C("toKr")), App(A.Const(N("refl"), [LevelArena.Zero]), law, first));
            Add("function-proofs-turned", true, App(A.Const(N("Eq"), [LevelArena.Zero]), law, second, C("toKl")), App(A.Const(N("refl"), [LevelArena.Zero]), law, second));

            // One value under two written types, and one let inside another.
            Add("two-types", false, E, App(C("two"), Let(Middle, m, Take(X(0))), Let(Left, m, Take(X(0)))));
            Add("two-types-ok", true, E, App(C("two"), Let(Middle, m, Take(X(0))), Let(Right, m, Take(X(0)))));
            Add("outer-ok", true, E, Let(Left, m, Let(Middle, X(0), Take(X(0)))));
            Add("outer-turned", true, E, Let(Middle, r, Let(Left, X(0), App(C("takeL"), X(0)))));
            Add("outer-turned-bad", false, E, Let(Middle, r, Let(Left, X(0), Take(X(0)))));

            // The variable still unfolds, in what is checked and in the type that comes out.
            Add("dependent", true, App(C("Q"), Take(r)), Let(Middle, r, App(C("q"), X(0))));
            Add("computes", true, App(C("Q"), e), Let(Left, m, App(C("about"), X(0), App(C("self"), m))));
            Add("unused", true, E, Let(Left, m, e));
            Add("unused-bad", false, E, Let(Right, k, e));

            // What is no let: a function that is called has the written type all along.
            Add("beta", false, Right, Id(Left, m));
            Add("beta-arg", false, E, Take(Id(Left, m)));
            // The places from which the type of a call takes the type of the parameter.
            Add("beta-field", false, K(Right), App(Fun(S(Left), A.Proj(N("S"), 1, X(0))), C("s")));
            Add("beta-field-turned", true, K(Left), App(Fun(S(Middle), A.Proj(N("S"), 1, X(0))), C("w")));
            Add("beta-let", false, Right, App(Fun(Left, Let(E, e, X(1))), m));
            Add("beta-let-turned", true, Left, App(Fun(Middle, Let(E, e, X(1))), r));
            Add("beta-lets", false, Right, App(Fun(Left, Let(Middle, r, Let(Left, X(1), X(2)))), m));

            // So many variables that a term does not say which of them it names.
            foreach (int count in (int[])[29, 30, 31, 32, 33, 70])
            {
                ExprId x = X((uint)count);
                Add("many-" + count, false, ManyTo(count, E), Let(Left, m, Many(count, App(C("two"), X(0), Take(x)))));
                Add("many-turned-" + count, true, ManyTo(count, E), Let(Middle, r, Many(count, App(C("two"), X(0), App(C("takeL"), x)))));
                Add("many-beta-" + count, false, ManyTo(count, Right), App(Fun(Left, Many(count, x)), m));
                Add("many-beta-turned-" + count, true, ManyTo(count, Left), App(Fun(Middle, Many(count, x)), r));
            }
        }

        private void Add(string name, bool accepted, ExprId type, ExprId value) => Cases.Add(name, (type, value, accepted));
        internal NameId N(string s) => _names.FromParts(s);
        internal ExprId C(string s) => A.Const(N(s), []);
        internal ExprId X(uint i) => A.BVar(i);
        internal ExprId K(ExprId t) => App(C("K"), t);
        private ExprId S(ExprId t) => App(C("S"), t);
        private ExprId Many(int count, ExprId body) { for (int i = 0; i < count; i++) body = Fun(E, body); return body; }
        private ExprId ManyTo(int count, ExprId type) { for (int i = 0; i < count; i++) type = Arrow(E, type); return type; }
        internal ExprId Arrow(ExprId x, ExprId y) => A.Forall(N("_"), x, y);
        internal ExprId Fun(ExprId t, ExprId b) => A.Lam(N("x"), t, b);
        internal ExprId Let(ExprId t, ExprId x, ExprId b) => A.Let(N("x"), t, x, b);
        internal ExprId App(ExprId f, params ExprId[] xs) { foreach (ExprId x in xs) f = A.App(f, x); return f; }
        private void Assume(string s, ExprId t) => Tc.AddDeclaration(ConstantKind.Axiom, N(s), [], t, null);
        private void Define(string s, ExprId t, ExprId x) => Tc.AddDeclaration(ConstantKind.Definition, N(s), [], t, x);

        internal bool Accepts(string name)
        {
            (ExprId type, ExprId value, _) = Cases[name];
            try { Tc.AddDeclaration(ConstantKind.Definition, N("new" + _serial++), [], type, value); return true; }
            catch (TypeCheckException) { return false; }
        }
    }

    public static TheoryData<string, bool> EveryCase()
    {
        var data = new TheoryData<string, bool>();
        foreach (string name in new World(true).Cases.Keys) { data.Add(name, true); data.Add(name, false); }
        return data;
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void The_types_need_not_chain(bool useValueChecker)
    {
        var w = new World(useValueChecker);
        Assert.True(w.Tc.IsDefEq(w.Left, w.Middle));
        Assert.True(w.Tc.IsDefEq(w.Middle, w.Right));
        Assert.False(w.Tc.IsDefEq(w.Left, w.Right));
    }

    [Theory]
    [MemberData(nameof(EveryCase))]
    public void The_variable_has_the_written_type_and_unfolds(string name, bool useValueChecker)
    {
        var w = new World(useValueChecker);
        Assert.Equal(w.Cases[name].Accepted, w.Accepts(name));
    }

    // What is kept from one declaration must not answer for another, in either order.
    [Theory]
    [InlineData(true, false)]
    [InlineData(true, true)]
    [InlineData(false, false)]
    [InlineData(false, true)]
    public void No_case_changes_the_answer_of_another(bool useValueChecker, bool backwards)
    {
        var w = new World(useValueChecker);
        string[] names = [.. w.Cases.Keys];
        if (backwards) Array.Reverse(names);
        string[] wrong = [.. names.Concat(names).Where(name => w.Accepts(name) != w.Cases[name].Accepted)];
        Assert.Empty(wrong);
    }

    // A fork goes on with what it knows of earlier declarations, and makes its own terms.
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_fork_answers_the_same(bool useValueChecker)
    {
        var w = new World(useValueChecker);
        ExprId good = w.Let(w.Left, w.C("m"), w.App(w.C("takeL"), w.X(0))), bad = w.Let(w.Left, w.C("m"), w.App(w.C("takeR"), w.X(0)));
        ConstantInfo[] infos =
        [
            w.Tc.Register(ConstantKind.Definition, w.N("first"), [], w.E, good),
            w.Tc.Register(ConstantKind.Definition, w.N("second"), [], w.E, bad),
            w.Tc.Register(ConstantKind.Definition, w.N("third"), [], w.E, good),
        ];
        w.Tc.ScheduleRest();
        w.A.Freeze();
        w.Env.Freeze();
        TypeChecker fork = w.Tc.Fork(w.A.Fork(w.Levels.ForkReusable()));
        fork.CheckRegistered(infos[0]);
        Assert.Throws<TypeCheckException>(() => fork.CheckRegistered(infos[1]));
        fork.CheckRegistered(infos[2]);
        fork.FinishFork();
    }

    // The next round gives the numbers of the terms that the round before made to other terms.
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void The_next_round_does_not_take_over_what_was_kept_for_other_terms(bool useValueChecker)
    {
        var w = new World(useValueChecker);
        ConstantInfo good = w.Tc.Register(ConstantKind.Definition, w.N("good"), [], w.E, w.Let(w.Left, w.C("m"), w.App(w.C("takeL"), w.X(0))));
        ConstantInfo bad = w.Tc.Register(ConstantKind.Definition, w.N("bad"), [], w.E, w.Let(w.Left, w.C("m"), w.App(w.C("takeR"), w.X(0))));
        ConstantInfo last = w.Tc.Register(ConstantKind.Definition, w.N("last"), [], w.E, w.Let(w.Middle, w.C("r"), w.App(w.C("takeL"), w.X(0))));
        w.Tc.ScheduleRest();
        LevelArena? levels = null;
        ExprArena? arena = null;
        TypeChecker? fork = null;
        foreach (ConstantInfo info in (ConstantInfo[])[good, bad, last])
        {
            w.A.Freeze();
            w.Env.Freeze();
            LevelArena nextLevels = w.Levels.ForkReusable(levels);
            ExprArena nextArena = w.A.Fork(nextLevels, arena);
            fork = w.Tc.Fork(nextArena, spent: fork);
            (levels, arena) = (nextLevels, nextArena);
            if (info == bad) Assert.Throws<TypeCheckException>(() => fork.CheckRegistered(info));
            else fork.CheckRegistered(info);
            fork.FinishFork();
            w.Env.Thaw();
            w.A.Thaw();
        }
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Inference_finds_the_written_type(bool useValueChecker)
    {
        var w = new World(useValueChecker);
        ExprId type = w.Tc.Infer(w.Let(w.Left, w.C("m"), w.X(0)));
        Assert.True(w.Tc.IsDefEq(type, w.Left));
        Assert.False(w.Tc.IsDefEq(type, w.Right));
        type = w.Tc.Infer(w.Let(w.Middle, w.C("r"), w.X(0)));
        Assert.True(w.Tc.IsDefEq(type, w.Left));
        Assert.True(w.Tc.IsDefEq(type, w.Right));
        type = w.Tc.Infer(w.Let(w.Left, w.C("m"), w.Let(w.Left, w.C("m"), w.X(1))));
        Assert.False(w.Tc.IsDefEq(type, w.Right));
        type = w.Tc.Infer(w.Let(w.Middle, w.C("r"), w.Let(w.Middle, w.X(0), w.X(0))));
        Assert.True(w.Tc.IsDefEq(type, w.Left));
    }

    // Each let names the one before it twice, and each has a written type that its value does not have.
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_long_chain_of_such_lets_is_checked_once(bool useValueChecker)
    {
        var w = new World(useValueChecker);
        w.Tc.MaxTraverseStepsPerDeclaration = 2_000_000;
        ExprId both = w.Arrow(w.Left, w.Arrow(w.Left, w.Middle));
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("both"), [], both, null);
        ExprId body = w.X(0);
        for (int i = 0; i < 40; i++) body = w.Let(w.Left, w.App(w.C("both"), w.X(0), w.X(0)), body);
        w.Tc.AddDeclaration(ConstantKind.Definition, w.N("chain"), [], w.Left, w.Let(w.Left, w.C("m"), body));
        Assert.Throws<TypeCheckException>(() =>
            w.Tc.AddDeclaration(ConstantKind.Definition, w.N("wrong"), [], w.Right, w.Let(w.Left, w.C("m"), body)));
    }
}

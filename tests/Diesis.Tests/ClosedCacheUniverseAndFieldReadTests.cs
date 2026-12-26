// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Linq;
using Xunit;
using static Diesis.Tests.TermArrays;

namespace Diesis.Tests;

/// <summary>
/// Covers fast universe-parameter matching in closed-term and constant-argument caches,
/// constructor fast-path field projection checks, loaded vs scratch node evaluation in
/// compiled plans, and cache integrity across collisions and visibility boundaries.
/// </summary>
public sealed class ClosedCacheUniverseAndFieldReadTests
{
    private sealed class World
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena A { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }
        public ExprId Prop { get; }
        public ExprId Type0 { get; }

        public World(bool bulkLoad = false)
        {
            A = new ExprArena(Levels, blockShift: 8);
            if (bulkLoad) A.BeginBulkLoad();
            Tc = new TypeChecker(Env, A) { UseValueChecker = true, MotiveUniverse = N("u_m") };
            Prop = A.Sort(LevelArena.Zero);
            Type0 = A.Sort(Levels.Literal(1));
        }

        public NameId N(string s) => Names.FromParts(s);
        public NameId[] Ns(string words) => [.. words.Split(' ', StringSplitOptions.RemoveEmptyEntries).Select(N)];
        public LevelId L(string s) => Levels.Param(N(s));
        public ExprId C(string s, params LevelId[] levels) => A.Const(N(s), levels);
        public ExprId V(uint i) => A.BVar(i);
        public ExprId Pi(ExprId d, ExprId b) => A.Forall(N("x"), d, b);
        public ExprId Lam(ExprId d, ExprId b) => A.Lam(N("x"), d, b);
        public ExprId Proj(string s, uint i, ExprId e) => A.Proj(N(s), i, e);

        public ExprId App(ExprId f, params ExprId[] args)
        {
            foreach (ExprId x in args) f = A.App(f, x);
            return f;
        }

        public ExprId Axiom(string name, ExprId type, string parameters = "")
        {
            Tc.AddDeclaration(ConstantKind.Axiom, N(name), Ns(parameters), type, null);
            return parameters.Length == 0 ? C(name) : default;
        }

        public void Define(string name, ExprId type, ExprId value, string parameters = "")
            => Tc.AddDeclaration(ConstantKind.Definition, N(name), Ns(parameters), type, value);

        public void Theorem(string name, ExprId type, ExprId value, string parameters = "")
            => Tc.AddDeclaration(ConstantKind.Theorem, N(name), Ns(parameters), type, value);

        public void Structure(string name, string parameters, ExprId type, uint numParams, ExprId ctorType)
            => Tc.AddInductive(new InductiveDecl(N(name), Ns(parameters), type, numParams, 0,
                [new ConstructorDecl(N("mk" + name), ctorType)]), N("rec" + name));
    }

    [Fact]
    public void Closed_cache_and_const_arg_enforce_universe_subsets_across_declarations()
    {
        var w = new World();
        LevelId lu = w.L("u"), lv = w.L("v");
        ExprId su = w.A.Sort(lu);
        ExprId su1 = w.A.Sort(w.Levels.Succ(lu));

        // Polymorphic carrier `Carrier.{u} : Sort u`, element `poly.{u} : Carrier.{u}`, and
        // consumers `eat`/`keep` so `poly.{u}` is checked both as a closed term and as a const arg.
        w.Axiom("Carrier", su, "u");
        ExprId carrierU = w.C("Carrier", lu);
        ExprId carrierV = w.C("Carrier", lv);
        w.Axiom("poly", carrierU, "u");
        w.Axiom("eat", w.Pi(su, w.Pi(w.V(0), w.Type0)), "u");
        w.Axiom("keep", w.Pi(su, w.Pi(w.V(0), w.V(1))), "u");

        ExprId polyU = w.C("poly", lu);
        ExprId polyV = w.C("poly", lv);

        // 1. Check under {u}: populates _checkedExprSlots with UParamSetId = set({u}).
        ExprId appInU = w.App(w.C("eat", lu), carrierU, polyU);
        ExprId depInU = w.App(w.C("keep", lu), carrierU, polyU);
        w.Define("d_u", w.Type0, appInU, "u");
        w.Define("d_u_val", carrierU, depInU, "u");

        // 2. Reuse under identical set {u} (fast path: cached.UParamSetId == _currentUParamSetId).
        w.Define("d_u_again", w.Type0, appInU, "u");
        w.Define("d_u_val_again", carrierU, depInU, "u");

        // 3. Reuse under strict superset {u, v} (falls through fast check to CheckClosedSlow subset check!).
        w.Define("d_uv", w.Type0, appInU, "u v");
        w.Define("d_uv_val", carrierU, depInU, "u v");

        // 4. Reusing cached `poly.{u}` under disjoint set {v} MUST fail (undeclared universe parameter u).
        Assert.Throws<TypeCheckException>(() =>
            w.Define("bad_v_only", w.Type0, appInU, "v"));
        Assert.Throws<TypeCheckException>(() =>
            w.Define("bad_v_const_arg", carrierV, w.App(w.C("keep", lv), carrierV, polyU), "v"));

        // 5. Reusing cached `poly.{u}` under empty set {} MUST fail.
        Assert.Throws<TypeCheckException>(() =>
            w.Define("bad_empty", w.Type0, appInU, ""));

        // 6. Caching a closed term with NO level params (UParamSetId == 0) is reusable under any set.
        ExprId monoT = w.Axiom("MonoT", w.Type0);
        ExprId monoX = w.Axiom("monoX", monoT);
        w.Define("d_mono_empty", monoT, monoX, "");
        w.Define("d_mono_uv", w.Type0, w.App(w.C("eat", w.Levels.Literal(1)), monoT, monoX), "u v");

        // 7. Also exercise a closed term referencing u in sort position directly (CheckClosed).
        ExprId sortTermU = w.App(w.Lam(su1, w.Prop), su);
        w.Define("d_sort_u", w.Type0, sortTermU, "u");
        w.Define("d_sort_uv", w.Type0, sortTermU, "u v");
        Assert.Throws<TypeCheckException>(() =>
            w.Define("bad_sort_v", w.Type0, sortTermU, "v"));
        Assert.Throws<TypeCheckException>(() =>
            w.Define("bad_sort_v2", w.Type0, w.App(w.Lam(su1, w.Prop), w.A.Sort(lv)), "u"));

        // 8. Check `polyV` works under {v} and {u, v} but fails under {u}.
        ExprId appInV = w.App(w.C("eat", lv), carrierV, polyV);
        w.Define("d_v_ok", w.Type0, appInV, "v");
        w.Define("d_uv_ok2", w.Type0, appInV, "u v");
        Assert.Throws<TypeCheckException>(() =>
            w.Define("bad_u_for_v", w.Type0, appInV, "u"));
    }

    [Fact]
    public void Constructor_field_read_fast_path_checks_structure_arity_field_and_unfolding()
    {
        var w = new World();
        ExprId t = w.Axiom("T", w.Type0);
        ExprId u = w.Axiom("U", w.Type0);
        ExprId a = w.Axiom("a", t);
        ExprId b = w.Axiom("b", u);
        ExprId a2 = w.Axiom("a2", t);
        ExprId b2 = w.Axiom("b2", u);

        // S = { x : T, y : U } (0 params, 2 fields).
        w.Structure("S", "", w.Type0, 0, w.Pi(t, w.Pi(u, w.C("S"))));
        // OtherS = { x : T, y : U } (same arity, different inductive type!).
        w.Structure("OtherS", "", w.Type0, 0, w.Pi(t, w.Pi(u, w.C("OtherS"))));
        // Pair A B = { fst : A, snd : B } (2 params, 2 fields).
        w.Structure("Pair", "", w.Pi(w.Type0, w.Pi(w.Type0, w.Type0)), 2,
            w.Pi(w.Type0, w.Pi(w.Type0, w.Pi(w.V(1), w.Pi(w.V(1), w.App(w.C("Pair"), w.V(3), w.V(2)))))));

        // Valid projections directly on constructor applications (hits ReadFieldView ctor fast path).
        ExprId mkS_ab = w.App(w.C("mkS"), a, b);
        ExprId mkS_a2b2 = w.App(w.C("mkS"), a2, b2);
        Assert.True(w.Tc.IsDefEq(w.Proj("S", 0, mkS_ab), a));
        Assert.True(w.Tc.IsDefEq(w.Proj("S", 1, mkS_ab), b));
        Assert.False(w.Tc.IsDefEq(w.Proj("S", 0, mkS_ab), a2));
        Assert.False(w.Tc.IsDefEq(w.Proj("S", 1, mkS_ab), b2));
        Assert.False(w.Tc.IsDefEq(w.Proj("S", 0, mkS_ab), w.Proj("S", 0, mkS_a2b2)));

        // Parameterized structure projection: Pair.proj 0 (mkPair T U a b) == a, proj 1 == b.
        ExprId mkPair_ab = w.App(w.C("mkPair"), t, u, a, b);
        Assert.True(w.Tc.IsDefEq(w.Proj("Pair", 0, mkPair_ab), a));
        Assert.True(w.Tc.IsDefEq(w.Proj("Pair", 1, mkPair_ab), b));
        Assert.False(w.Tc.IsDefEq(w.Proj("Pair", 0, mkPair_ab), a2));

        // Non-unfolding axiom of type S must NOT reduce to a or b.
        ExprId opaqueS = w.Axiom("opaqueS", w.C("S"));
        Assert.False(w.Tc.IsDefEq(w.Proj("S", 0, opaqueS), a));
        Assert.True(w.Tc.IsDefEq(w.Proj("S", 0, opaqueS), w.Proj("S", 0, opaqueS)));

        // Definition wrapping a constructor must unfold and project accurately.
        w.Define("wrapS", w.C("S"), mkS_ab);
        Assert.True(w.Tc.IsDefEq(w.Proj("S", 0, w.C("wrapS")), a));
        Assert.True(w.Tc.IsDefEq(w.Proj("S", 1, w.C("wrapS")), b));

        // Type-checked rejection when projecting S from OtherS constructor (wrong structure).
        ExprId mkOther = w.App(w.C("mkOtherS"), a, b);
        Assert.Throws<TypeCheckException>(() =>
            w.Define("badStructProj", t, w.Proj("S", 0, mkOther)));

        // Type-checked rejection for out-of-range field index.
        Assert.Throws<TypeCheckException>(() =>
            w.Define("badFieldIdx", t, w.Proj("S", 2, mkS_ab)));

        // Type-checked rejection for partially applied constructor.
        Assert.Throws<TypeCheckException>(() =>
            w.Define("badPartialCtor", t, w.Proj("S", 0, w.App(w.C("mkS"), a))));
    }

    [Fact]
    public void Compiled_plan_poly_const_and_larger_tables_handle_loaded_scratch_and_collisions()
    {
        var w = new World();
        LevelId lu = w.L("u");
        ExprId su = w.A.Sort(lu);

        // Polymorphic head with a polymorphic constant inside its domain (exercises EvalPlanConstNewList
        // and CompileOtherDom on both loaded and dynamically built scratch expressions).
        w.Axiom("Box", w.Pi(su, su), "u");
        w.Axiom("unbox", w.Pi(su, w.Pi(w.App(w.C("Box", lu), w.V(0)), w.V(1))), "u");
        w.Axiom("mkBox", w.Pi(su, w.Pi(w.V(0), w.App(w.C("Box", lu), w.V(1)))), "u");

        ExprId t = w.Axiom("T", w.Type0);
        ExprId x = w.Axiom("x", t);

        // Instantiate at several distinct universe expressions (0, 1, u, succ u, max u 1).
        LevelId[] lvls = [w.Levels.Literal(1), lu, w.Levels.Succ(lu), w.Levels.Max(lu, w.Levels.Literal(1))];
        for (int i = 0; i < lvls.Length; i++)
        {
            LevelId li = lvls[i];
            string up = i == 0 ? "" : "u";
            ExprId carrier = i == 0 ? t : w.A.Sort(li);
            ExprId elem = i == 0 ? x : w.A.Sort(LevelArena.Zero);
            ExprId elemTy = i == 0 ? t : w.A.Sort(w.Levels.Literal(1));
            if (i == 0)
            {
                ExprId boxed = w.App(w.C("mkBox", li), carrier, elem);
                w.Define($"unbox_ok_{i}", carrier, w.App(w.C("unbox", li), carrier, boxed), up);
            }
            else
            {
                // Under lambda over carrier : Sort li, x : carrier
                ExprId body = w.Lam(carrier, w.Lam(w.V(0),
                    w.App(w.C("unbox", li), w.V(1), w.App(w.C("mkBox", li), w.V(1), w.V(0)))));
                w.Define($"unbox_poly_{i}", w.Pi(carrier, w.Pi(w.V(0), w.V(1))), body, up);
                _ = elem;
                _ = elemTy;
            }
        }

        // Wrong level argument on Box in domain must be rejected.
        ExprId wrongBox = w.App(w.C("mkBox", w.Levels.Succ(lu)), w.A.Sort(lu), w.A.Sort(LevelArena.Zero));
        Assert.Throws<TypeCheckException>(() =>
            w.Define("bad_level_unbox", w.A.Sort(lu),
                w.App(w.C("unbox", lu), w.A.Sort(lu), wrongBox), "u"));

        // Fill the larger tables with many distinct constants and applications across definitions.
        ExprId fn = w.Axiom("fn", w.Pi(t, w.Pi(t, t)));
        ExprId prev = x;
        for (int i = 0; i < 64; i++)
        {
            ExprId cur = w.App(fn, prev, x);
            w.Define($"chain_{i}", t, cur);
            prev = w.C($"chain_{i}");
        }
        Assert.True(w.Tc.IsDefEq(w.C("chain_0"), w.App(fn, x, x)));
        Assert.False(w.Tc.IsDefEq(w.C("chain_0"), x));
    }

    [Fact]
    public void Open_app_reuse_enforces_universe_parameters_visibility_const_args_and_loaded_arrow_domains()
    {
        var w = new World(bulkLoad: true);
        LevelId lu = w.L("u"), lv = w.L("v");
        ExprId su = w.A.Sort(lu);
        ExprId sv = w.A.Sort(lv);
        // 1. Loaded arrow domain BVar -> BVar (CompileOtherDom loaded path):
        // h : (A B : Type 0) -> (A -> B) -> B  (built and compacted into LoadedNodes).
        ExprId hType = w.Pi(w.Type0, w.Pi(w.Type0, w.Pi(w.Pi(w.V(1), w.V(1)), w.V(1))));
        while (!w.A.FillsBlocks()) w.A.BVar(0);
        w.A.EndBulkLoad();
        Assert.True(w.A.CompactLoadedBlocks());
        Assert.True(hType.Value < (uint)w.A.LoadedNodes.Length);
        ExprId t = w.Axiom("T", w.Type0);
        ExprId u = w.Axiom("U", w.Type0);
        ExprId a = w.Axiom("a", t);
        ExprId b = w.Axiom("b", u);
        ExprId fTU = w.Axiom("fTU", w.Pi(t, u));
        ExprId h = w.Axiom("hLoaded", hType);
        ExprId callH = w.App(h, t, u, w.V(0));
        w.Define("okLoadedArrow", w.Pi(w.Pi(t, u), u), w.Lam(w.Pi(t, u), callH));
        Assert.Throws<TypeCheckException>(() =>
            w.Define("badLoadedArrow", w.Pi(w.Pi(t, t), u), w.Lam(w.Pi(t, t), callH)));

        // 2. Non-recursive inductive Box with recursor applied to extra trailing argument (ApplyRecMinorArgs):
        // Wrapping mkBoxT a in a definition builds a 4-arg NeuApp spine so TryReduceRec runs with extra = 1,
        // and using both field (BVar 1) and trailing arg (BVar 0) bypasses TryConstantMinor.
        w.Structure("BoxT", "", w.Type0, 0, w.Pi(t, w.C("BoxT")));
        w.Define("wrapBox", w.C("BoxT"), w.App(w.C("mkBoxT"), a));
        ExprId pickTU = w.Axiom("pickTU", w.Pi(t, w.Pi(u, u)));
        ExprId eqU = w.Axiom("EqU", w.Pi(u, w.Pi(u, w.Prop)));
        ExprId reflU = w.Axiom("reflU", w.Pi(u, w.App(eqU, w.V(0), w.V(0))));
        ExprId motive = w.Lam(w.C("BoxT"), w.Pi(u, u));
        ExprId minor = w.Lam(t, w.Lam(u, w.App(pickTU, w.V(1), w.V(0))));
        ExprId recExtra = w.App(w.C("recBoxT", w.Levels.Literal(1)), motive, minor, w.C("wrapBox"), b);
        w.Theorem("recExtraOk", w.App(eqU, recExtra, w.App(pickTU, a, b)), w.App(reflU, w.App(pickTU, a, b)));
        Assert.Throws<TypeCheckException>(() =>
            w.Theorem("recExtraBad", w.App(eqU, recExtra, w.App(fTU, a)), w.App(reflU, w.App(pickTU, a, b))));

        // 3. Open application cached in ExactClosure under {u} MUST be rejected under {v}
        // in BOTH no-demand and demand positions (UnderOtherParameters) and for constant args (InferConstArg).
        // Use a monomorphic-typed polymorphic axiom `polyT.{u} : T` so type-checking ONLY rejects it
        // via the universe-parameter check (not a type mismatch).
        w.Axiom("polyT", t, "u");
        ExprId polyTU = w.C("polyT", lu);
        ExprId eatT = w.Axiom("eatT", w.Pi(t, w.Pi(t, t)));
        ExprId dep = w.Axiom("Dep", w.Pi(t, w.Type0));
        ExprId mkDep = w.Axiom("mkDep", w.Pi(t, w.App(dep, w.V(0))));
        ExprId useDep = w.Axiom("useDep", w.Pi(t, w.Pi(w.App(dep, w.V(0)), t)));

        var vc = new ValueChecker(w.Tc, w.Env, w.A, w.Levels);
        void CheckDecl(string name, NameId[] declared, ExprId ty, ExprId val, int order, int vis = int.MaxValue)
            => vc.CheckDeclaration(
                ConstantKind.Definition, w.N(name), declared, ty, val,
                order: order, visibleBelow: vis, builtinsMask: 0,
                checkState: null, readableState: 0, cancellation: null, resourceBudget: null,
                nat: null, str: null, natName: NameId.Anonymous, stringName: NameId.Anonymous);

        NameId nu = w.N("u"), nv = w.N("v");

        // 3a. Open no-demand app referencing u:
        // First check under Lam(T, openNoDem) sets CheckedOpenWord & CheckOnly(ordinal 0);
        // second check under Lam(T, Lam(T, openNoDem)) gives inner T ordinal 1 != 0,
        // misses CheckOnly, and populates ExactClosure(openNoDem, env2);
        // third check under [v] hits ExactClosure(openNoDem, env2) -> UnderOtherParameters!
        ExprId openNoDem = w.App(eatT, w.V(0), polyTU);
        ExprId lamNoDem1 = w.Lam(t, openNoDem);
        ExprId lamNoDem2 = w.Lam(t, w.Lam(t, openNoDem));
        ExprId tyTTT = w.Pi(t, w.Pi(t, t));
        CheckDecl("nd_u1", [nu], w.Pi(t, t), lamNoDem1, order: 50);
        CheckDecl("nd_u2", [nu], tyTTT, lamNoDem2, order: 51);
        CheckDecl("nd_uv", [nu, nv], tyTTT, lamNoDem2, order: 52);
        Assert.Throws<TypeCheckException>(() => CheckDecl("nd_v_bad", [nv], tyTTT, lamNoDem2, order: 53));

        // 3b. Open demanded app referencing u (return type T -> T -> T has NO mention of u!):
        // useDep demands openDem's value via VerifyOpenAppDemand -> ExactClosure -> UnderOtherParameters!
        ExprId openDem = w.App(eatT, polyTU, w.V(0));
        ExprId bodyDem = w.App(useDep, openDem, w.App(mkDep, openDem));
        ExprId lamDem2 = w.Lam(t, w.Lam(t, bodyDem));
        CheckDecl("dm_u1", [nu], tyTTT, lamDem2, order: 54);
        CheckDecl("dm_u2", [nu], tyTTT, lamDem2, order: 55);
        CheckDecl("dm_uv", [nu, nv], tyTTT, lamDem2, order: 56);
        Assert.Throws<TypeCheckException>(() => CheckDecl("dm_v_bad", [nv], tyTTT, lamDem2, order: 57));

        // 3c. Fresh open app whose head is monomorphic `eatT` and constant argument is cached `polyT.{u}` (InferConstArg).
        ExprId openConstArgFresh = w.Lam(t, w.App(eatT, a, w.App(eatT, w.V(0), polyTU)));
        // Ensure a fresh outer App so ExactClosure misses and CheckApplication calls InferConstArg on polyTU!
        ExprId freshConstArgCall = w.Lam(t, w.App(eatT, w.App(eatT, w.V(0), a), polyTU));
        CheckDecl("ca_u", [nu], w.Pi(t, t), openConstArgFresh, order: 58);
        Assert.Throws<TypeCheckException>(() => CheckDecl("ca_v_bad", [nv], w.Pi(t, t), freshConstArgCall, order: 59));

        // 4. Visibility check in VerifyOpenAppNoDemandResolve & VerifyOpenAppDemandResolve:
        // Monotonically increasing order keeps the session alive across vis_nd1 -> vis_nd2 -> vis_nd_bad
        // (and vis_dm1 -> vis_dm2 -> vis_dm_bad) while lowering visibleBelow to lateOrder!
        ExprId lateF = w.Axiom("lateF", w.Pi(t, t));
        int lateOrder = w.Env.Find(w.N("lateF"))!.Order;
        int ordBase = Math.Max(100, lateOrder + 10);
        ExprId lateNoDem = w.App(lateF, w.V(0));
        ExprId lamLateNoDem1 = w.Lam(t, lateNoDem);
        ExprId lamLateNoDem2 = w.Lam(t, w.Lam(t, lateNoDem));
        CheckDecl("vis_nd1", [], w.Pi(t, t), lamLateNoDem1, order: ordBase, vis: int.MaxValue);
        CheckDecl("vis_nd2", [], tyTTT, lamLateNoDem2, order: ordBase + 1, vis: int.MaxValue);
        Assert.Throws<TypeCheckException>(() =>
            CheckDecl("vis_nd_bad", [], tyTTT, lamLateNoDem2, order: ordBase + 2, vis: lateOrder));

        ExprId lateDem = w.App(eatT, w.App(lateF, w.V(0)), a);
        ExprId lamLateDem2 = w.Lam(t, w.Lam(t, w.App(useDep, lateDem, w.App(mkDep, lateDem))));
        CheckDecl("vis_dm1", [], tyTTT, lamLateDem2, order: ordBase + 3, vis: int.MaxValue);
        CheckDecl("vis_dm2", [], tyTTT, lamLateDem2, order: ordBase + 4, vis: int.MaxValue);
        Assert.Throws<TypeCheckException>(() =>
            CheckDecl("vis_dm_bad", [], tyTTT, lamLateDem2, order: ordBase + 5, vis: lateOrder));
    }
}

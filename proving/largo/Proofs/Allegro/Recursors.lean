-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Allegro.Spines
open Dotnet ConLeche ConLeche.Rules ConLeche.Expr Depth

/-! The rules about recursors. -/

namespace Allegro
open Compiled.Diesis.Rules (Row Constant)
variable {nm : W → Name} {D : Declares} {env : Env} {m : M} {T : Table}

/-- Reads what comes next. -/
macro "reads" g:ident : tactic => `(tactic|
  repeat first | refine reading (($g).term _) ?_ | refine reading (($g).fact _) ?_ | refine reading (($g).constant _) ?_ | refine reading (kind_is _) ?_ | refine reading (says_is _) ?_ | refine reading (number_is _) ?_ |
    refine reading (loose_is _) ?_ | refine reading (isTerm_is _) ?_ | refine reading (arguments_is $g _) ?_)

variable (g : Good nm D env m)
include g

/-! ### Lists of arguments -/

theorem equalLast_kept (b l r s : W) : Keeps nm D env m (m.EqualLast b l r s) := by
  unfold Compiled.Diesis.Rules.Rules.EqualLast
  reads g
  extract_lets v1
  refine branching (fun k => ?_) fun _ => Kept.refl g
  reads g
  refine branching (fun k' => ?_) fun _ => Kept.refl g
  refine bound (same_is g _ _ _) fun c hc => ?_
  refine branching (fun e => ?_) fun _ => Kept.refl g
  obtain ⟨_, _, y1, y2, y⟩ := g.isApply k
  obtain ⟨_, _, z1, z2, z⟩ := g.isApply k'
  have same := (hc e).1.2.2 _ _ y2 z2
  refine branching (fun _ => ?_) fun _ => ?_
  · have one : Last (table m) nm 1 l _ := .succ (.inl k) y2 .zero
    have one' : Last (table m) nm 1 r _ := .succ (.inl k') z2 .zero
    exact say g _ _ _ _ fun _ => .equalLast (by rw [says_of]; decide) y z (by rw [number_of]; exact one) (by rw [number_of]; exact one') fun d w w' => .cons (same d w.2 w'.2) .nil
  reads g
  refine branching (fun f => ?_) fun _ => Kept.refl g
  simp only [Bool.and_eq_true, decide_eq_true_eq] at f
  reads g
  refine branching (fun few => ?_) fun _ => Kept.refl g
  reads g
  obtain ⟨a, b', as, bs, x1, x2, l1, l2, h⟩ := g.ofEqualLast f.1
  rw [f.2.1] at x1 l1; rw [f.2.2] at x2 l2
  cases x1.one y1; cases x2.one z1
  have small : (number (fact m b)).toNat < 2 ^ 24 := by
    have := g.few l1 y1; have := range32 (number (fact m b))
    simp only [BitVec.slt_eq_decide, decide_eq_true_eq, show (16777216#32).toInt = 16777216 from rfl] at few; omega
  have next : (number (fact m b) + 1#32).toNat = (number (fact m b)).toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
  obtain ⟨p1, p2⟩ := fact_parts 24#32 (number (fact m b) + 1#32) (by decide) (.inl (by omega))
  exact say g _ _ _ _ fun _ => .equalLast (by rw [says_of]; exact p1) y z (by rw [number_of, p2, next]; exact .succ (.inl k) y2 l1) (by rw [number_of, p2, next]; exact .succ (.inl k') z2 l2)
    fun d w w' => .cons (same d w.2 w'.2) (h d w.1 w'.1)

theorem areEqualLast_is (f l r n : W) : (m.AreEqualLast f l r n).ifReturns fun b => b = true → n.toNat < 2 ^ 31 ∧ n.toNat ≤ (argumentsOf (node m l)).toNat ∧ n.toNat ≤ (argumentsOf (node m r)).toNat ∧
    ∀ a b, Ex (table m) nm l a → Ex (table m) nm r b → ∀ d, WS d a → WS d b →
      DefEqList env d (a.getAppArgs.drop (a.getAppArgs.length - n.toNat)) (b.getAppArgs.drop (b.getAppArgs.length - n.toNat)) := by
  unfold Compiled.Diesis.Rules.Rules.AreEqualLast
  refine branching (fun z _ => ?_) fun _ => ?_
  · subst z; exact ⟨by decide, Nat.zero_le _, Nat.zero_le _, fun a b _ _ d _ _ => by simp; exact .nil⟩
  refine branching (fun _ => nofun) fun pos => ?_
  have hn := slt_zero pos
  reads g
  refine branching (fun _ => nofun) fun few => ?_
  reads g
  refine branching (fun _ => nofun) fun few' => ?_
  have most := not_slt (g.countSmall l) hn few
  have most' := not_slt (g.countSmall r) hn few'
  refine branching (fun e _ => ?_) fun _ => ?_
  · subst e; exact ⟨hn, most, most', fun a b x y d _ _ => by rw [x.one y]; exact DefEqList.all_refl _⟩
  reads g
  refine branching (fun k => ?_) fun _ => nofun
  simp only [Bool.and_eq_true, decide_eq_true_eq] at k
  reads g
  intro e
  have e := of_decide_eq_true e
  obtain ⟨a, b, as, bs, x, y, l1, l2, h⟩ := g.ofEqualLast k.1
  rw [k.2.1] at x l1; rw [k.2.2] at y l2
  refine ⟨hn, most, most', fun a' b' x' y' d w w' => ?_⟩
  cases x.one x'; cases y.one y'
  have := (h d w w').reverse
  rwa [(l1.arguments x).2, (l2.arguments y).2, List.reverse_reverse, List.reverse_reverse, e] at this

/-! ### What a rule puts for a recursor -/

omit g in
/-- The last arguments of a constructor, the first ones of the recursor: that is the list of values. -/
theorem argument_at {e f : Expr} {n : Nat} (h : f.getAppArgs = e.getAppArgs.take (n + 1)) (l : n < e.getAppArgs.length) : ∃ f' a, f = .app f' a ∧ a = f.getAppArgs.getD n (.bvar 0) ∧ f.getAppArgs.length = n + 1 := by
  have len : f.getAppArgs.length = n + 1 := by rw [h, List.length_take]; omega
  cases f with
  | app f' a =>
    refine ⟨f', a, rfl, ?_, len⟩
    simp only [getAppArgs, List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at len ⊢
    simp [← len]
  | _ => simp [getAppArgs] at len

variable (wf : EnvWF env)
include wf

theorem recurse_kept (before from_ reduces recursor rule constructor fits withLevels values with_ to : W) : Keeps nm D env m (m.Recurse before from_ reduces recursor rule constructor fits withLevels values with_ to) := by
  unfold Compiled.Diesis.Rules.Rules.Recurse
  reads g
  refine bound (headed g _) fun hd hhd => ?_
  reads g
  extract_lets v1 v2
  refine branching (fun k1 => ?_) fun _ => Kept.refl g
  refine bound (hasRightLevels_is g _) fun b hb => ?_
  refine branching (fun e1 => ?_) fun _ => Kept.refl g
  reads g
  refine branching (fun k2 => ?_) fun _ => Kept.refl g
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at k2
  obtain ⟨xk, us, xe, xus, hfn⟩ := hhd k1
  obtain ⟨known, count⟩ := hb e1
  obtain ⟨small1, small2, cv, isK, rules, found, pis⟩ := g.ofRecursor k2.1
  rw [k2.2.1] at found
  have countE := g.count xe
  have smallE := g.countSmall from_
  have rest : v2.toNat + ((fact m recursor).Right.toNat + 1) = xk.getAppArgs.length := by
    have := slt_zero (n := v2) (by rw [k2.2.2]; decide)
    have r := range32 v2
    simp only [v2] at this ⊢
    bv_omega
  refine bound (function_there g _ _ (by omega)) fun redex hr => ?_
  obtain ⟨e, xr, _, fe, ae⟩ := hr.view xe
  reads g
  refine bound (reduced_is g _ _) fun major hm => ?_
  refine bound (headed g _) fun hd' hhd' => ?_
  reads g
  refine branching (fun k3 => ?_) fun _ => Kept.refl g
  reads g
  refine branching (fun k4 => ?_) fun _ => Kept.refl g
  reads g
  refine branching (fun k5 => ?_) fun _ => Kept.refl g
  reads g
  extract_lets v3 next1
  refine branching (fun k6 => ?_) fun _ => Kept.refl g
  reads g
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at k4 k5 k6
  obtain ⟨maj, usj, xm, xusj, mfn⟩ := hhd' k3
  obtain ⟨smallF, body, xb, cv', mI, rP, isK', rules', rl, cvj, cnP, cnF, F, r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := g.ofRule k4.1
  rw [k4.2.1] at r1
  rw [k4.2.2] at r2 r3
  cases found.symm.trans r1
  obtain ⟨small3, small4, cvc, cvT, caps, c1, c2, c3⟩ := g.ofConstructor k5.1
  rw [k5.2] at c1
  cases c1.symm.trans r3
  have countM := g.count xm
  have args : maj.getAppArgs.length = (fact m constructor).Right.toNat + v3.toNat := by
    rw [← countM, k6.1]
    have : v3.toNat < 2 ^ 20 := smallF
    bv_omega
  have lead : (fact m recursor).Subject.toNat ≤ (fact m recursor).Right.toNat := not_slt (by omega) (by omega) (by rw [k6.2]; decide)
  have ae : e.getAppArgs = xk.getAppArgs.take ((fact m recursor).Right.toNat + 1) := by rw [ae]; congr 1; omega
  obtain ⟨e', last, rfl, lastIs, len⟩ := argument_at ae (by omega)
  have finish : (iotaNoCert env.find? isK (nm (fact m constructor).Subject) (recFireLevelCount rl cvj.levelParams) = true ∨ ∀ d, WS d (.app e' last) → WS d maj → FitsAt env d (.app e' last) maj) → Keeps nm D env m next1 := by
    intro ok
    simp only [next1]
    refine bound (withoutArguments_is g _ _ _) fun w hw => ?_
    refine bound (function_view g _ _) fun led hl => ?_
    refine bound (withoutArguments_is g _ _ _) fun none hn => ?_
    reads g
    refine branching (fun k7 => ?_) fun _ => Kept.refl g
    refine bound (sameArguments_is g _ _ _) fun b same => ?_
    refine branching (fun e2 => ?_) fun _ => Kept.refl g
    refine bound (withLevels_is g _ _ _) fun open_ ho => ?_
    refine branching (fun _ => Kept.refl g) fun nz => ?_
    refine bound (withValues_is g _ _ _ _) fun res hres => ?_
    refine branching (fun _ => Kept.refl g) fun nz' => ?_
    refine bound (function_is g _ _) fun res' hres' => ?_
    refine branching (fun e3 => ?_) fun _ => Kept.refl g
    subst e3
    obtain ⟨_, u, u', both⟩ := same e2
    rw [← hr.one both.left, ← (hres'.resolve_left nz').2.one both.right] at both
    -- the values are the fields, the last one first, and then the arguments of the recursor
    have nn : none ≠ 0#32 := by rintro rfl; rw [g.first] at k7; exact absurd k7 (by decide)
    obtain ⟨t2, hn⟩ := hn.resolve_left nn
    have wn : w ≠ 0#32 := by
      rintro rfl
      generalize (fact m recursor).Subject.toNat = q at hn
      cases hn with
      | zero => exact nn rfl
      | succ k _ _ _ => rw [table_node, g.first] at k; exact absurd k (by decide)
    obtain ⟨t1, hw⟩ := hw.resolve_left wn
    obtain ⟨vs, xvs⟩ : ∃ vs, Vals (table m) nm values vs := by
      generalize v3.toNat = q at hw
      cases hw with
      | zero =>
        generalize (fact m recursor).Subject.toNat = q' at hn
        cases hn with
        | zero => obtain ⟨vs, x, _⟩ := g.isValues (.inr k7); exact ⟨vs, x⟩
        | succ k _ _ _ => obtain ⟨vs, x, _⟩ := g.isValues (.inl k); exact ⟨vs, x⟩
      | succ k _ _ _ => obtain ⟨vs, x, _⟩ := g.isValues (.inl k); exact ⟨vs, x⟩
    obtain ⟨ws, xw, _, rfl⟩ := hw.values xvs xm
    have ledz : led ≠ 0#32 ∨ (fact m recursor).Subject.toNat = 0 := by
      by_cases z : led = 0#32
      · subst z
        refine .inr ?_
        generalize (fact m recursor).Subject.toNat = q at hn
        cases hn with
        | zero => rfl
        | succ _ k _ _ => rw [table_node, g.first] at k; exact absurd k (by decide)
      · exact .inl z
    obtain ⟨vs2, xv2, hws⟩ : ∃ ws', Vals (table m) nm none ws' ∧ ws = ((Expr.app e' last).getAppArgs.take (fact m recursor).Subject.toNat).reverse ++ ws' := by
      rcases ledz with z | z
      · obtain ⟨f, xf, l1, _, l2⟩ := hl _ xr z
        obtain ⟨ws', a, l3, b⟩ := hn.values xw xf
        refine ⟨ws', a, ?_⟩
        rw [b, l2, List.length_take]
        have : (((fact m recursor).Right + 1#32) - (fact m recursor).Subject).toNat = (fact m recursor).Right.toNat + 1 - (fact m recursor).Subject.toNat := by bv_omega
        rw [this, len, show (fact m recursor).Right.toNat + 1 - ((fact m recursor).Right.toNat + 1 - (fact m recursor).Subject.toNat) = (fact m recursor).Subject.toNat by omega]
        rw [show min (fact m recursor).Subject.toNat ((fact m recursor).Right.toNat + 1) - (fact m recursor).Subject.toNat = 0 by omega, List.drop_zero]
      · rw [z] at hn ⊢
        cases hn
        exact ⟨ws, xw, by simp⟩
    cases xv2 with
    | cons k _ _ => rw [table_node, k7] at k; exact absurd k (by decide)
    | nil _ =>
    subst hws
    have xo := g.levelled (x := .term body) ho xb xus nz
    have lastV := xvs.last
    have total : ((fact m recursor).Subject + v3).toNat = (fact m recursor).Subject.toNat + v3.toNat := by have : v3.toNat < 2 ^ 20 := smallF; bv_omega
    rw [args, List.append_nil, show (fact m constructor).Right.toNat + v3.toNat - v3.toNat = (fact m constructor).Right.toNat by omega] at lastV
    have xres := g.closes hres xo (n := ((fact m recursor).Subject + v3).toNat) (vs := _) (by
      rw [total]
      have : (maj.getAppArgs.drop (fact m constructor).Right.toNat).reverse.length + ((Expr.app e' last).getAppArgs.take (fact m recursor).Subject.toNat).reverse.length = (fact m recursor).Subject.toNat + v3.toNat := by
        simp only [List.length_reverse, List.length_drop, List.length_take, args, len]; omega
      rw [← this, ← List.length_append]; exact lastV) nz'
    obtain ⟨ci, ty, found', params, _⟩ := g.constants.type _ known
    cases found.symm.trans found'
    have params : cv.levelParams = D.parameters (node m hd).First := params
    refine congruence wf g _ _ _ _ _ _ both ⟨_, _, xr, xres, fun d w => ?_⟩
    have red := hm _ (show Ex (table m) nm (node m redex).Second last by cases xr with | app _ _ x => exact x) (g.notZero xm)
    obtain ⟨maj', xm', red⟩ := red
    cases xm'.one xm
    have step := iota_step (env := env) (d := d) (e := .app e' last) (major := maj) (rl := rl) (c := nm (node m hd).First) (us := us) (cj := nm (node m hd').First) (usj := usj) (by rw [fe, hfn]) found len
      (by rw [count us xus, ← params]) (by rw [← lastIs]; exact red d w.2) mfn r3 r2 (by rw [args, r4]) pis (ok.imp id fun f => f d w ((red d w.2).scoped wf w.2))
    simpa only [RecRule.iotaReduct, r4, ← r5, List.reverse_append, params] using step
  refine branching (fun _ => ?_) fun free => ?_
  · reads g
    refine branching (fun f => ?_) fun _ => Kept.refl g
    simp only [Bool.and_eq_true, decide_eq_true_eq] at f
    obtain ⟨a, b, x, y, h⟩ := g.ofFits f.1
    rw [f.2.1] at x; rw [f.2.2] at y
    cases x.one xr; cases y.one xm
    exact finish (.inr h)
  · exact finish (.inl (r9 (by unfold has; rw [decide_eq_false free]; rfl)))

omit wf g in
/-- A part of an application of a constant is as well scoped as the application. -/
theorem scoped_part {d : Nat} {e f : Expr} (w : WS d e) {c : Name} {us : List Level} (h : f.getAppFn = .const c us) (sub : ∀ a ∈ f.getAppArgs, a ∈ e.getAppArgs) : WS d f := by
  rw [← mkAppN_getApp f, h]
  exact scoped_app.2 ⟨trivial, fun a q => WS.getAppArgs w a (sub a q)⟩

/-- The levels of the constructor and its parameters, by what the rule says of them. -/
theorem fits_kept (from_ major recursor rule constructor typed ruleLevels comparands sameLevels sameParameters sameIndices : W) :
    Keeps nm D env m (m.Fits from_ major recursor rule constructor typed ruleLevels comparands sameLevels sameParameters sameIndices) := by
  unfold Compiled.Diesis.Rules.Rules.Fits
  refine bound (headed g _) fun hd hhd => ?_
  reads g
  refine bound (headed g _) fun hd' hhd' => ?_
  reads g
  extract_lets v1 v2 next1 v3 next2
  refine branching (fun k1 => ?_) fun _ => Kept.refl g
  reads g
  refine branching (fun k2 => ?_) fun _ => Kept.refl g
  refine bound (hasRightLevels_is g _) fun b hb => ?_
  refine branching (fun e1 => ?_) fun _ => Kept.refl g
  reads g
  refine branching (fun k3 => ?_) fun _ => Kept.refl g
  reads g
  refine branching (fun k4 => ?_) fun _ => Kept.refl g
  reads g
  refine branching (fun k5 => ?_) fun _ => Kept.refl g
  reads g
  refine branching (fun k5' => ?_) fun _ => Kept.refl g
  reads g
  refine branching (fun k6 => ?_) fun _ => Kept.refl g
  reads g
  refine branching (fun k7 => ?_) fun _ => Kept.refl g
  reads g
  refine branching (fun k8 => ?_) fun _ => Kept.refl g
  reads g
  refine branching (fun _ => Kept.refl g) fun known' => ?_
  reads g
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at k3 k4 k5 k5' k6 k7
  obtain ⟨e, us, xe, xus, efn⟩ := hhd k1
  obtain ⟨maj, usj, xm, xusj, mfn⟩ := hhd' k2
  obtain ⟨known, count⟩ := hb e1
  obtain ⟨small1, small2, cv, isK, rules, found, pis⟩ := g.ofRecursor k3.1
  rw [k3.2] at found
  obtain ⟨smallF, body, xb, cv', mI, rP, isK', rules', rl, cvj, cnP, cnF, F, r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := g.ofRule k4.1
  rw [k4.2.1] at r1
  rw [k4.2.2] at r2 r3
  cases found.symm.trans r1
  obtain ⟨small3, small4, cvc, cvT, caps, c1, c2, c3⟩ := g.ofConstructor k5.1
  rw [k5.2] at c1
  cases c1.symm.trans r3
  obtain ⟨maj', t, xm', xt, inferred⟩ := g.ofTyped true k6.1
  rw [k6.2] at xm'
  cases xm.one xm'
  obtain ⟨ci, ty, found', params, _⟩ := g.constants.type _ known
  cases found.symm.trans found'
  have countE := g.count xe
  have countM := g.count xm
  have countT := g.count xt
  have le1 : (fact m constructor).Right.toNat ≤ (fact m recursor).Right.toNat := not_slt (by omega) (by omega) (by rw [k7.2]; decide)
  have sF : ((number (fact m rule)).sshiftRight' 4#32).toNat < 2 ^ 20 := smallF
  generalize fn : (number (fact m rule)).sshiftRight' 4#32 = nf at *
  have argsE : e.getAppArgs.length = (fact m recursor).Right.toNat + 1 := by rw [← countE, k7.1]; simp only [v2]; bv_omega
  have argsM : maj.getAppArgs.length = (fact m constructor).Right.toNat + nf.toNat := by rw [← countM, k8]; bv_omega
  have finish : ∀ (own : W) (ls : List Level), Lvs (table m) nm own ls → (∀ args, recFireComparands rl (fact m constructor).Right.toNat cv.levelParams us cvj.levelParams args (fact m recursor).Subject.toNat = (ls.map (Level.subst cv.levelParams us), args.take (fact m constructor).Right.toNat)) →
      Keeps nm D env m (next2 own) := by
    intro own ls xls comp
    simp only [next2]
    refine bound (withLevels_is g _ _ _) fun lv hlv => ?_
    refine branching (fun _ => Kept.refl g) fun nz => ?_
    refine bound (areSameLevels_is g _ _ _) fun b hsl => ?_
    refine branching (fun e2 => ?_) fun _ => Kept.refl g
    reads g
    rw [fn]
    refine bound (function_there g _ _ (by omega)) fun fm hfm => ?_
    refine bound (function_there g _ _ (by simp only [v2]; bv_omega)) fun fe hfe => ?_
    refine bound (areEqualLast_is g _ _ _ _) fun b hp => ?_
    refine branching (fun e3 => ?_) fun _ => Kept.refl g
    obtain ⟨p, xp, _, pfn, pa⟩ := hfm.view xm
    obtain ⟨q, xq, _, qfn, qa⟩ := hfe.view xe
    obtain ⟨_, _, _, hp⟩ := hp e3
    have hp := hp _ _ xp xq
    rw [argsM, Nat.add_sub_cancel] at pa
    rw [argsE, show (fact m recursor).Right.toNat + 1 - (v2 - (fact m constructor).Right).toNat = (fact m constructor).Right.toNat by simp only [v2]; bv_omega] at qa
    have pl : p.getAppArgs.length = (fact m constructor).Right.toNat := by rw [pa, List.length_take]; omega
    have ql : q.getAppArgs.length = (fact m constructor).Right.toNat := by rw [qa, List.length_take]; omega
    rw [pl, ql, Nat.sub_self, List.drop_zero, List.drop_zero, pa, qa] at hp
    have levels := hsl e2 _ _ xusj (g.levelled (x := .levels ls) hlv xls xus nz)
    -- what the type of the constructor with its arguments says
    have typed : ∀ d, WS d maj → ConLeche.piResidual (cvj.type.instantiateLevelParams cvj.levelParams usj) maj.getAppArgs = some t ∧ CertsF env d (cvj.type.instantiateLevelParams cvj.levelParams usj) maj.getAppArgs := fun d w => by
      have i := inferred d w
      rw [← mkAppN_getApp maj, mfn] at i
      refine spine_typed (fun t i => constant_typed r3 t i) _ _ rfl ?_ t i
      rw [argsM]
      refine ConLeche.Rules.peelPis_isSome_instantiateLevelParams _ _ _ ?_
      rw [← k5']; exact c2
    have done : (∀ d, WS d e → WS d maj → (fact m recursor).Right.toNat ≠ (fact m recursor).Subject.toNat → DefEqList env d (t.getAppArgs.drop (fact m constructor).Right.toNat) ((e.getAppArgs.take (fact m recursor).Right.toNat).drop (fact m recursor).Subject.toNat)) →
        Keeps nm D env m next1 := by
      intro indices
      refine say g _ _ _ _ fun _ => .fits (by rw [says_of]; decide) xe xm fun d w w' => ?_
      intro c us' cv' mI' rP' isK' rules' cj usj' cvj' cnP' cnF' T rl' a1 a2 a3 a4 a5
      cases efn.symm.trans a1; cases mfn.symm.trans a3; cases found.symm.trans a2; cases r3.symm.trans a4; cases r2.symm.trans a5
      rw [comp]
      refine ⟨by rw [show cv.levelParams = D.parameters (node m hd).First from params]; exact levels, hp d (scoped_part w' (pfn.trans mfn) fun a h => List.mem_of_mem_take (pa ▸ h)) (scoped_part w (qfn.trans efn) fun a h => List.mem_of_mem_take (qa ▸ h)), (typed d w').2, fun ne => ⟨t, (typed d w').1, indices d w w' ne⟩⟩
    refine branching (fun z => ?_) fun nz3 => ?_
    · exact done fun d _ _ ne => absurd (by simp only [v3] at z; bv_omega) ne
    reads g
    refine branching (fun kt => ?_) fun _ => Kept.refl g
    refine bound (function_there g _ _ (by rw [countE, argsE]; simp)) fun fi hfi => ?_
    refine bound (areEqualLast_is g _ _ _ _) fun b hi => ?_
    refine branching (fun e4 => ?_) fun _ => Kept.refl g
    obtain ⟨s, xs, _, sfn, sa⟩ := hfi.view xe
    obtain ⟨s1, s2, _, hi⟩ := hi e4
    have hi := hi _ _ xt xs
    have sa : s.getAppArgs = e.getAppArgs.take (fact m recursor).Right.toNat := by rw [sa, argsE]; rfl
    have sl : s.getAppArgs.length = (fact m recursor).Right.toNat := by rw [sa, List.length_take]; omega
    refine done fun d w w' ne => ?_
    have := hi d ((inferred d w').scoped wf w') (scoped_part w (sfn.trans efn) fun a h => List.mem_of_mem_take (sa ▸ h))
    have tl : t.getAppArgs.length = (fact m constructor).Right.toNat + v3.toNat := by rw [← countT, kt]; bv_omega
    rw [tl, Nat.add_sub_cancel, sl, sa] at this
    rwa [show (fact m recursor).Right.toNat - v3.toNat = (fact m recursor).Subject.toNat by simp only [v3] at s1 ⊢; bv_omega] at this
  refine branching (fun plain => ?_) fun plain => ?_
  · reads g
    refine branching (fun k9 => ?_) fun _ => Kept.refl g
    simp only [Bool.and_eq_true, decide_eq_true_eq] at k9
    obtain ⟨ls, xls, cv2, mI2, rP2, isK2, rules2, rl2, l1, l2, l3⟩ := g.ofRuleLevels k9.1
    rw [k9.2.1] at l1; rw [k9.2.2] at l2
    cases found.symm.trans l1; cases r2.symm.trans l2
    exact finish _ ls xls fun args => by simp only [recFireComparands, l3]
  · obtain ⟨ls, xls, rfl⟩ := g.constants.parameters _ known'
    obtain ⟨ci, ty, found', params', _⟩ := g.constants.type _ known'
    cases r3.symm.trans found'
    refine finish _ _ xls fun args => ?_
    have := r6 (by unfold has; rw [decide_eq_false plain]; rfl)
    simp only [recFireComparands, this, List.map_map, ← params']
    rfl

/-! ### What a recursor takes for a value that is no constructor -/

omit wf g in
/-- Two applications that share their last arguments have them as terms, too. -/
theorem Both.arguments {n : Nat} {l r f f' : W} (h : Both T n l r f f') : ∀ {a b : Expr}, Ex T nm l a → Ex T nm r b → n ≤ a.getAppArgs.length ∧ n ≤ b.getAppArgs.length ∧ a.getAppArgs.drop (a.getAppArgs.length - n) = b.getAppArgs.drop (b.getAppArgs.length - n) := by
  induction h with
  | zero => intro a b _ _; simp
  | succ k k' e _ ih =>
    intro a b x y
    cases x with
    | app _ x1 x2 =>
      cases y with
      | app _ y1 y2 =>
        obtain ⟨p, q, r⟩ := ih x1 y1
        rw [e] at x2; cases x2.one y2
        simp only [getAppArgs, List.length_append, List.length_singleton]
        refine ⟨by omega, by omega, ?_⟩
        rw [Nat.add_sub_add_right, Nat.add_sub_add_right, List.drop_append_of_le_length (by omega), List.drop_append_of_le_length (by omega), r]
      | _ => simp_all
    | _ => simp_all

omit wf in
/-- A fact about the type of a term, at any grade. -/
theorem Good.ofAnyType {f t : W} (h : (says (Allegro.fact m f) = 3#32 ∨ says (Allegro.fact m f) = 4#32) ∧ (Allegro.fact m f).Left = t) : ∃ e ty, Ex (table m) nm t e ∧ Ex (table m) nm (Allegro.fact m f).Right ty ∧ ∀ d, WS d e → Infer env .io d e ty := by
  rcases h.1 with k | k
  · obtain ⟨e, ty, a, b, i⟩ := g.ofTyped true k; exact ⟨e, ty, h.2 ▸ a, b, fun d w => weaken (i d w)⟩
  · obtain ⟨e, ty, a, b, i⟩ := g.ofTyped false k; exact ⟨e, ty, h.2 ▸ a, b, i⟩

set_option maxHeartbeats 1000000 in
theorem becomesConstructor_kept (term rule constructor typed reduces to toTyped same isProposition atMostZero : W) : Keeps nm D env m (m.BecomesConstructor term rule constructor typed reduces to toTyped same isProposition atMostZero) := by
  unfold Compiled.Diesis.Rules.Rules.BecomesConstructor
  reads g
  extract_lets v1
  refine branching (fun k1 => ?_) fun _ => Kept.refl g
  refine bound (reduced_is g _ _) fun type hty => ?_
  refine branching (fun _ => Kept.refl g) fun nz => ?_
  reads g
  refine branching (fun k2 => ?_) fun _ => Kept.refl g
  reads g
  refine branching (fun _ => Kept.refl g) fun only => ?_
  reads g
  refine branching (fun _ => Kept.refl g) fun single => ?_
  reads g
  refine branching (fun k3 => ?_) fun _ => Kept.refl g
  refine bound (headed g _) fun hd hhd => ?_
  reads g
  refine bound (headed g _) fun hd' hhd' => ?_
  reads g
  refine branching (fun k4 => ?_) fun _ => Kept.refl g
  reads g
  refine branching (fun k5 => ?_) fun _ => Kept.refl g
  refine bound (hasRightLevels_is g _) fun b hb => ?_
  refine branching (fun e1 => ?_) fun _ => Kept.refl g
  reads g
  refine branching (fun loose0 => ?_) fun _ => Kept.refl g
  reads g
  refine branching (fun k6 => ?_) fun _ => Kept.refl g
  reads g
  refine branching (fun _ => Kept.refl g) fun few => ?_
  reads g
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at k1 k3 k4 k5
  obtain ⟨maj, tm, xm, xt, i⟩ := g.ofAnyType k1
  obtain ⟨tmaj, xty, red⟩ := hty _ xt nz
  obtain ⟨tmaj', us, xty', xus, tfn⟩ := hhd k4.1
  cases xty.one xty'
  obtain ⟨fab, us', xf, xus', ffn⟩ := hhd' k5.1
  obtain ⟨known, count⟩ := hb e1
  rw [k5.2.2] at xus'; cases xus.one xus'
  obtain ⟨_, body, xb, cv, mI, rP, isK, rules, rl, cvj, cnP, cnF, F, r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := g.ofRule k2
  cases r7 (by unfold has; rw [decide_eq_false only]; rfl)
  cases r8 (by unfold has; rw [decide_eq_false single]; rfl)
  obtain ⟨small3, small4, cvc, cvT, caps, c1, c2, c3⟩ := g.ofConstructor k3.1
  rw [k3.2] at c1
  cases c1.symm.trans r3
  have few := not_slt (g.countSmall _) (by omega) few
  have countT := g.count xty
  have countF := g.count xf
  refine bound (function_there g _ _ (by bv_omega)) fun pre hpre => ?_
  refine bound (sameArguments_is g _ _ _) fun b hs => ?_
  refine branching (fun e2 => ?_) fun _ => Kept.refl g
  reads g
  refine branching (fun k7 => ?_) fun _ => Kept.refl g
  refine bound (same_is g _ _ _) fun b he => ?_
  refine branching (fun e3 => ?_) fun _ => Kept.refl g
  refine bound (isProof_is g wf _ _ _ _) fun b hp => ?_
  refine branching (fun e4 => ?_) fun _ => Kept.refl g
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at k7
  obtain ⟨fab', tf, xf', xtf, j⟩ := g.ofAnyType k7
  cases xf.one xf'
  obtain ⟨maj', xm', proof⟩ := hp e4
  cases xm.one xm'
  obtain ⟨p, xp, _, pfn, pa⟩ := hpre.view xty
  obtain ⟨_, u, u', both⟩ := hs e2
  obtain ⟨_, _, same⟩ := both.arguments xf xp
  have pa : p.getAppArgs = tmaj.getAppArgs.take (fact m constructor).Right.toNat := by rw [pa]; congr 1; bv_omega
  have pl : p.getAppArgs.length = (fact m constructor).Right.toNat := by rw [pa, List.length_take]; omega
  have fl : fab.getAppArgs.length = (fact m constructor).Right.toNat := by rw [← countF, k6]
  rw [fl, pl, Nat.sub_self, List.drop_zero, List.drop_zero, pa] at same
  have shape : fab = mkAppN (.const (nm (fact m rule).Subject) us) (tmaj.getAppArgs.take (fact m constructor).Right.toNat) := by
    rw [← mkAppN_getApp fab, ffn, same, k5.2.1, k3.2]
  subst shape
  refine say g _ _ _ _ fun _ => .reduces (by rw [says_of]; decide) xm xf fun d w => ?_
  obtain ⟨tp, ttp, v, q1, q2, q3, q4⟩ := proof d w
  have wt := (red d ((i d w).scoped wf w)).scoped wf ((i d w).scoped wf w)
  have wfab : WS d (mkAppN (.const (nm (fact m rule).Subject) us) (tmaj.getAppArgs.take (fact m constructor).Right.toNat)) := scoped_app.2 ⟨trivial, fun a h => WS.getAppArgs wt a (List.mem_of_mem_take h)⟩
  obtain ⟨ci, ty, found', params, _⟩ := g.constants.type _ known
  rw [k5.2.1, k3.2] at found' params count
  cases r3.symm.trans found'
  refine rescueK wf w r1 (by simpa using List.find?_some r2) r3 c3 (i d w) (red d ((i d w).scoped wf w)) (by rw [tfn, k4.2]) (by rw [count us (k5.2.2 ▸ xus), ← params]; rfl) (by omega)
    ((g.ok xf).loose 0 (by rw [loose0]; decide)) (j d wfab) ((he e3).1.2.2 _ _ xty xtf d wt ((j d wfab).scoped wf wfab)) q1 q2 q3 q4
end Allegro

-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Allegro.Recursors
open Dotnet ConLeche ConLeche.Rules ConLeche.Expr Depth

/-! The rules about structures: a value is the constructor with its projections. -/

namespace Allegro
open Compiled.Diesis.Rules (Row Constant)
variable {nm : W → Name} {D : Declares} {env : Env} {m : M} {T : Table}

/-! ### Projections as arguments -/

/-- From `t` to `r` the arguments are the projections of `u` with the numbers from `i` to `n`, without `n`. -/
inductive Fields (T : Table) (s u : W) (n : Nat) (t : W) : Nat → W → Prop
  | none : Fields T s u n t n t
  | one {i r} : Fields T s u n t (i + 1) r → kind (T.node r) = 5#32 → kind (T.node (T.node r).Second) = 11#32 → (T.node (T.node r).Second).First = s → (T.node (T.node r).Second).Second.toNat = i →
      (T.node (T.node r).Second).Third = u → Fields T s u n t i (T.node r).First

theorem Fields.terms {s u : W} {n i : Nat} {t r : W} (h : Fields T s u n t i r) {e b : Expr} (x : Ex T nm t e) (y : Ex T nm u b) : i ≤ n ∧ ∃ f, Ex T nm r f ∧ e = mkAppN f ((List.range' i (n - i)).map fun j => .proj (nm s) j b) := by
  induction h with
  | none => exact ⟨Nat.le_refl _, e, x, by simp [mkAppN]⟩
  | @one i r _ k k' q1 q2 q3 ih =>
    obtain ⟨le, f, xf, rfl⟩ := ih
    refine ⟨by omega, ?_⟩
    cases xf with
    | app _ x1 x2 =>
      cases x2 with
      | proj _ x3 =>
        rw [q3] at x3; cases x3.one y
        refine ⟨_, x1, ?_⟩
        rw [show n - i = (n - (i + 1)) + 1 by omega, List.range'_succ, List.map_cons, mkAppN, q1, q2]
      | _ => simp_all
    | _ => simp_all

theorem with_value {α : Type} {x : Outcome α} {p : α → Prop} (h : x.ifReturns p) : x.ifReturns fun a => x = .value a ∧ p a := by
  cases x with
  | value a => exact ⟨rfl, h⟩
  | throws => trivial
  | unfinished => trivial

section
variable (g : Good nm D env m)
include g

theorem areProjections_is (t n s u : W) (hn : n.toNat < 2 ^ 31) : (m.AreProjections t n s u).ifReturns fun b => b = true → n.toNat ≤ (argumentsOf (node m t)).toNat ∧ ∃ r, Fields (table m) s u n.toNat t 0 r := by
  unfold Compiled.Diesis.Rules.Rules.AreProjections
  reads g
  refine branching (fun _ => nofun) fun few => ?_
  have most := not_slt (g.countSmall t) hn few
  have small := g.countSmall t
  refine loop_ifReturns (fun x => (x.1 + 1#32).toNat ≤ n.toNat ∧ Fields (table m) s u n.toNat t (x.1 + 1#32).toNat x.2 ∧ (argumentsOf (node m x.2)).toNat + (n.toNat - (x.1 + 1#32).toNat) = (argumentsOf (node m t)).toNat)
    (by have z : n - 1#32 + 1#32 = n := by bv_omega
        simp only [z]; exact ⟨Nat.le_refl _, .none, by omega⟩) fun x h => ?_
  obtain ⟨h1, h2, h3⟩ := h
  unfold Compiled.Diesis.Rules.Rules.AreProjections.loop1
  split
  case isTrue neg =>
    intro _
    have : (x.1 + 1#32).toNat = 0 := by have := range32 x.1; simp only [BitVec.slt_eq_decide, decide_eq_true_eq, BitVec.toInt_zero] at neg; bv_omega
    exact ⟨most, _, this ▸ h2⟩
  case isFalse pos =>
    have pos := slt_zero pos
    have up : (x.1 + 1#32).toNat = x.1.toNat + 1 := by bv_omega
    rw [up] at h1 h2 h3
    obtain ⟨five, _, less⟩ := g.oneLess (t := x.2) (by omega)
    change (Outcome.bind (m.Term x.2) fun r1 => Outcome.bind (m.Term r1.Second) _).ifReturns _
    run g
    split
    · rename_i e
      simp only [Bool.and_eq_true, decide_eq_true_eq] at e
      have down : (x.1 - 1#32 + 1#32).toNat = x.1.toNat := by bv_omega
      exact ⟨by simp only [down]; omega, by simp only [down]; exact h2.one five e.1 e.2.1 (by rw [table_node, table_node, e.2.2.1]) e.2.2.2, by simp only [down]; omega⟩
    · exact nofun

/-- What a constructor with the projections of a value is. -/
def Expanded (nm : W → Name) (D : Declares) (env : Env) (m : M) (l t u : W) (s : F) : Prop :=
  ∀ a b e, Ex (table m) nm l a → Ex (table m) nm t b → Ex (table m) nm u e → ∃ us, b.getAppFn = .const (nm s.Left) us ∧ (constant m s.Left).Kind ≠ 0#32 ∧ us.length = (D.parameters s.Left).length ∧ b.getAppArgs.length = s.Right.toNat ∧
    a = mkAppN (.const (nm s.Subject) us) (b.getAppArgs ++ etaProjs (nm s.Left) e ((number s).sshiftRight' 1#32).toNat)

theorem isExpanded_is (l t u f : W) : (m.IsExpanded l t u (fact m f)).ifReturns fun b => b = true → says (fact m f) = 22#32 ∧ has (number (fact m f)) 1#32 = true ∧ (∃ a, Ex (table m) nm l a) ∧ (∃ b, Ex (table m) nm t b) ∧
    (∃ r, m.Head l = .value r ∧ kind (node m r) = 4#32) ∧ Expanded nm D env m l t u (fact m f) := by
  unfold Compiled.Diesis.Rules.Rules.IsExpanded
  reads g
  refine bound (headed g _) fun hd hhd => ?_
  reads g
  refine bound (with_value (headed g _)) fun hd' ⟨headIs, hhd'⟩ => ?_
  reads g
  refine branching (fun k1 => ?_) fun _ => nofun
  reads g
  refine branching (fun _ => nofun) fun eta => ?_
  reads g
  refine branching (fun k2 => ?_) fun _ => nofun
  refine bound (hasRightLevels_is g _) fun b hb => ?_
  refine branching (fun e1 => ?_) fun _ => nofun
  reads g
  refine branching (fun k3 => ?_) fun _ => nofun
  reads g
  refine branching (fun k4 => ?_) fun _ => nofun
  reads g
  extract_lets v1
  refine branching (fun k5 => ?_) fun _ => nofun
  obtain ⟨small1, small2, _⟩ := g.ofProjections k1
  have small2 : v1.toNat < 2 ^ 20 := small2
  refine bound (areProjections_is g _ _ _ _ (by omega)) fun b hp => ?_
  refine branching (fun e2 => ?_) fun _ => nofun
  obtain ⟨few, r, fields⟩ := hp e2
  refine bound (function_there g _ _ few) fun r14 h14 => ?_
  refine branching (fun _ => nofun) fun nz => ?_
  refine bound (function_there g _ _ few) fun r15 h15 => ?_
  refine Outcome.ifReturns_mono (sameArguments_is g _ _ _) fun b hs e3 => ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq] at k2 k3
  obtain ⟨b, us, xb, xus, bfn⟩ := hhd k2.1
  obtain ⟨a, us', xa, xus', afn⟩ := hhd' k3.1
  rw [k3.2.2] at xus'; cases xus.one xus'
  obtain ⟨known, count⟩ := hb e1
  refine ⟨k1, by unfold has; rw [decide_eq_false eta]; rfl, ⟨a, xa⟩, ⟨b, xb⟩, ⟨_, headIs, k3.1⟩, fun a' b' e xa' xb' xe => ?_⟩
  cases xa.one xa'; cases xb.one xb'
  have countB := g.count xb
  have countA := g.count xa
  obtain ⟨_, u', u'', both⟩ := hs e3
  obtain ⟨c, xc, _, cfn, ca⟩ := h15.view xa
  obtain ⟨_, _, same⟩ := both.arguments xc xb
  have al : a.getAppArgs.length = (fact m f).Right.toNat + v1.toNat := by rw [← countA, k5]; bv_omega
  have bl : b.getAppArgs.length = (fact m f).Right.toNat := by rw [← countB, k4]
  rw [al, Nat.add_sub_cancel] at ca
  have cl : c.getAppArgs.length = (fact m f).Right.toNat := by rw [ca, List.length_take]; omega
  rw [cl, bl, Nat.sub_self, List.drop_zero, List.drop_zero] at same
  obtain ⟨_, f', _, shape⟩ := fields.terms xa xe
  refine ⟨us, by rw [bfn, k2.2], k2.2 ▸ known, by rw [← k2.2]; exact count us xus, bl, ?_⟩
  have ap : a.getAppArgs = f'.getAppArgs ++ etaProjs (nm (fact m f).Left) e v1.toNat := by
    rw [shape, getAppArgs_mkAppN, k2.2, etaProjs, List.range_eq_range']; rfl
  have fl : f'.getAppArgs.length = (fact m f).Right.toNat := by
    have := congrArg List.length ap
    simp only [List.length_append, etaProjs, List.length_map, List.length_range, al] at this; omega
  have : f'.getAppArgs = c.getAppArgs := by rw [ca, ap, List.take_left' fl]
  rw [← same, ← this]
  have h := mkAppN_getApp a
  rw [afn, k3.2.1, ap] at h
  exact h.symm
end

variable (wf : EnvWF env) (g : Good nm D env m)
include wf g

set_option maxHeartbeats 1000000 in
theorem becomesExpanded_kept (term rule constructor projections typed reduces to : W) : Keeps nm D env m (m.BecomesExpanded term rule constructor projections typed reduces to) := by
  unfold Compiled.Diesis.Rules.Rules.BecomesExpanded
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
  refine branching (fun k3 => ?_) fun _ => Kept.refl g
  reads g
  refine branching (fun k4 => ?_) fun _ => Kept.refl g
  refine bound (isExpanded_is g _ _ _ _) fun b hx => ?_
  refine branching (fun e1 => ?_) fun _ => Kept.refl g
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at k1 k3 k4
  obtain ⟨s1, s2, ⟨a, xa⟩, _, _, expanded⟩ := hx e1
  obtain ⟨maj, tm, xm, xt, i⟩ := g.ofAnyType k1
  obtain ⟨tmaj, xty, red⟩ := hty _ xt nz
  obtain ⟨us, tfn, known, count, len, rfl⟩ := expanded _ _ _ xa xty xm
  obtain ⟨_, body, xb, cv, mI, rP, isK, rules, rl, cvj, cnP, cnF, F, r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := g.ofRule k2
  cases r7 (by unfold has; rw [decide_eq_false only]; rfl)
  obtain ⟨small3, small4, cvc, cvT, caps, c1, c2, c3⟩ := g.ofConstructor k3.1
  rw [k3.2] at c1
  cases c1.symm.trans r3
  obtain ⟨_, _, tbl, cvT', caps', p1, p2, p3, p4, p5, p6, p7, p8⟩ := g.ofProjections s1
  obtain ⟨eta, ci, p9, p10⟩ := p8 s2
  rw [k4.2.1] at p1 p2 tfn count p3 p10
  rw [k4.2.2, k3.2] at p4 p9
  cases c3.symm.trans p2; cases r3.symm.trans p9
  rw [k4.2.1, k4.2.2, k3.2] at *
  refine say g _ _ _ _ fun _ => .reduces (by rw [says_of]; decide) xm xa fun d w => ?_
  have closed := (g.ok xa).loose 0 (by rw [k4.1]; decide)
  rw [← p7] at closed ⊢
  exact rescueEta wf w r1 (by simpa using List.find?_some r2) r3 c3 p1 eta p4 (by rw [p3]; exact p10) (i d w) (red d ((i d w).scoped wf w)) tfn (by rw [count, p3]) (by rw [len, p6]) closed

theorem equalByFields_kept (made other constructor projections typed reduces expanded sameLevels sameArguments : W) : Keeps nm D env m (m.EqualByFields made other constructor projections typed reduces expanded sameLevels sameArguments) := by
  unfold Compiled.Diesis.Rules.Rules.EqualByFields
  reads g
  extract_lets v1 next1
  have finish : ∀ type : W, (type ≠ 0#32 → ∃ e tb b, Ex (table m) nm other e ∧ Ex (table m) nm type b ∧ ∀ d, WS d e → Infer env .io d e tb ∧ Red env d tb b) → Keeps nm D env m (next1 type) := by
    intro type hty
    simp only [next1]
    refine bound (headed g _) fun hd hhd => ?_
    reads g
    refine bound (with_value (headed g _)) fun hd' ⟨headIs, hhd'⟩ => ?_
    reads g
    extract_lets v2
    refine branching (fun _ => Kept.refl g) fun nz => ?_
    reads g
    refine branching (fun k1 => ?_) fun _ => Kept.refl g
    reads g
    refine branching (fun k2 => ?_) fun _ => Kept.refl g
    reads g
    refine branching (fun k3 => ?_) fun _ => Kept.refl g
    reads g
    refine branching (fun k4 => ?_) fun _ => Kept.refl g
    refine bound (isExpanded_is g _ _ _ _) fun b hx => ?_
    refine branching (fun e1 => ?_) fun _ => Kept.refl g
    refine bound (areSameLevels_is g _ _ _) fun b hsl => ?_
    refine branching (fun e2 => ?_) fun _ => Kept.refl g
    reads g
    refine bound (areEqualLast_is g _ _ _ _) fun b hsa => ?_
    refine branching (fun e3 => ?_) fun _ => Kept.refl g
    simp only [Bool.and_eq_true, decide_eq_true_eq] at k2
    obtain ⟨s1, s2, ⟨a, xa⟩, _, ⟨r', q1, q2⟩, exp⟩ := hx e1
    obtain ⟨e, tb, b, xe, xb, i⟩ := hty nz
    obtain ⟨us', tfn, known, count, len, rfl⟩ := exp _ _ _ xa xb xe
    obtain ⟨c, us, xc, xus, cfn⟩ := hhd k1
    obtain ⟨small3, small4, cvc, cvT, caps, c1, c2, c3⟩ := g.ofConstructor k2.1
    obtain ⟨_, _, tbl, cvT', caps', p1, p2, p3, p4, p5, p6, p7, p8⟩ := g.ofProjections s1
    obtain ⟨eta, ci, p9, p10⟩ := p8 s2
    rw [k2.2.2.2] at p2 p1
    cases c3.symm.trans p2
    rw [k2.2.2.1, ← k2.2.1] at p9 p4
    cases c1.symm.trans p9
    have hnames : nm (node m hd').First = nm (fact m projections).Subject ∧ Lvs (table m) nm (node m hd').Second us' := by
      cases Outcome.value.inj (headIs.symm.trans q1)
      obtain ⟨a', us2, xa', x2, afn⟩ := hhd' q2
      rw [← xa.one xa', getAppFn_mkAppN] at afn
      injection afn with n1 n2
      exact ⟨n1.symm, n2 ▸ x2⟩
    have levels := hsl e2 _ _ xus hnames.2
    obtain ⟨_, _, _, args⟩ := hsa e3
    have args := args _ _ xc xa
    have cc := g.count xc
    have ca := g.count xa
    rw [getAppArgs_mkAppN] at args ca
    simp only [getAppArgs, List.nil_append] at args ca
    rw [cc, Nat.sub_self, List.drop_zero, ← cc, k4, ca, Nat.sub_self, List.drop_zero] at args
    refine sayEqual g xc xe fun d w w' => ?_
    obtain ⟨i, r⟩ := i d w'
    have wb := r.scoped wf (i.scoped wf w')
    have args := args d w (scoped_app.2 ⟨trivial, fun a h => (List.mem_append.mp h).elim (fun h => WS.getAppArgs wb a h) (fun h => projs w' _ a h)⟩)
    refine .structEta (tbl := tbl) i r cfn (k2.2.1 ▸ c1) (by rw [← cc, k3]; bv_omega) (by rw [tfn, k2.2.2.2]) c3 p1 eta (by rw [p4, k2.2.1]) (by rw [len, p6]) (by rw [count, p3]) (by rw [p3]; exact p10) levels ?_ ?_
    · have := Allegro.DefEqList.take args tbl.numParams
      rwa [List.take_left' (by rw [len, p6])] at this
    · have := Allegro.DefEqList.drop args tbl.numParams
      rwa [List.drop_left' (by rw [len, p6]), k2.2.2.2, ← p7] at this
  refine branching (fun k => ?_) fun _ => finish _ fun h => absurd rfl h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at k
  obtain ⟨e, tb, xe, xt, i⟩ := g.ofAnyType k
  refine bound (reduced_is g _ _) fun type hty => finish _ fun nz => ?_
  obtain ⟨b, xb, red⟩ := hty _ xt nz
  exact ⟨e, tb, b, xe, xb, fun d w => ⟨i d w, red d ((i d w).scoped wf w)⟩⟩

theorem equalUnits_kept (l lt lr r rt rr projections constructor types : W) : Keeps nm D env m (m.EqualUnits l lt lr r rt rr projections constructor types) := by
  unfold Compiled.Diesis.Rules.Rules.EqualUnits
  reads g
  extract_lets v1
  refine branching (fun k1 => ?_) fun _ => Kept.refl g
  reads g
  refine branching (fun k2 => ?_) fun _ => Kept.refl g
  refine bound (reduced_is g _ _) fun p hp => ?_
  refine bound (reduced_is g _ _) fun q hq => ?_
  refine bound (headed g _) fun hd hhd => ?_
  reads g
  refine branching (fun _ => Kept.refl g) fun nz => ?_
  reads g
  refine branching (fun _ => Kept.refl g) fun npi => ?_
  reads g
  refine branching (fun k3 => ?_) fun _ => Kept.refl g
  refine bound (hasRightLevels_is g _) fun b hb => ?_
  refine branching (fun e1 => ?_) fun _ => Kept.refl g
  reads g
  refine branching (fun k4 => ?_) fun _ => Kept.refl g
  reads g
  refine branching (fun k5 => ?_) fun _ => Kept.refl g
  reads g
  refine branching (fun k6 => ?_) fun _ => Kept.refl g
  reads g
  refine branching (fun k7 => ?_) fun _ => Kept.refl g
  refine bound (same_is g _ _ _) fun b hs => ?_
  refine branching (fun e2 => ?_) fun _ => Kept.refl g
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, not_or] at k1 k2 nz k5 k7
  obtain ⟨a, ta, xa, xta, i⟩ := g.ofAnyType ⟨k1, k2.2.1⟩
  obtain ⟨b', tb, xb, xtb, j⟩ := g.ofAnyType ⟨k2.1, k2.2.2⟩
  obtain ⟨wa, xwa, ra⟩ := hp _ xta nz.1
  obtain ⟨wb, xwb, rb⟩ := hq _ xtb nz.2
  obtain ⟨wa', us, xwa', xus, wfn⟩ := hhd k3
  cases xwa.one xwa'
  obtain ⟨known, count⟩ := hb e1
  obtain ⟨small3, small4, cvc, cvT, caps, c1, c2, c3⟩ := g.ofConstructor k7.1
  obtain ⟨_, _, tbl, cvT', caps', p1, p2, p3, p4, p5, p6, p7, p8⟩ := g.ofProjections k4
  obtain ⟨eta, _⟩ := p8 (by unfold has; rw [k5.1]; decide)
  rw [k5.2] at p1 p2 p3
  rw [k7.2.1] at c1
  have countW := g.count xwa
  obtain ⟨tele, shape⟩ := unit_shape (env := env) wfn p2 eta (by rw [count us xus, p3]) p1 p4 (by rw [← countW, k6, p6]) (by rw [p7, k5.1]; decide) c1 (peelPis_less (by rw [p6, k7.2.2]; omega) c2)
  refine sayEqual g xa xb fun d w w' => ?_
  have ia := i d w; have ib := j d w'
  have r1 := ra d (ia.scoped wf w); have r2 := rb d (ib.scoped wf w')
  refine .unitLike ia r1 (fun h => ?_) (.struct .refl shape .nil) ib r2 (fun h => ?_) ((hs e2).1.2.2 _ _ xwa xwb d (r1.scoped wf (ia.scoped wf w)) (r2.scoped wf (ib.scoped wf w')))
  · cases wa <;> simp_all [isForallE, getAppFn]
  · cases xwb with
    | pi k _ _ => exact absurd k npi
    | _ => simp [isForallE] at h
end Allegro

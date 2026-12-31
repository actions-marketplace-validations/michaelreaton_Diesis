-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Allegro.Recursors
open Dotnet ConLeche ConLeche.Rules ConLeche.Expr Depth

/-! The rules about projections, and when one out of a proposition is a proof. -/

namespace Allegro
open Compiled.Diesis.Rules (Row Constant)
variable {nm : W → Name} {D : Declares} {env : Env} {m : M} {T : Table}

section
variable (g : Good nm D env m)
include g

theorem Good.isProj {t : W} (k : kind (node m t) = 11#32) : ∃ e, Ex (table m) nm (node m t).Third e ∧ Ex (table m) nm t (.proj (nm (node m t).First) (node m t).Second.toNat e) := by
  obtain ⟨e, x, _⟩ := g.isTerm (t := t) (by rw [k]; decide)
  cases x with
  | proj _ p => exact ⟨_, p, .proj k p⟩
  | _ => simp_all

/-! ### A binder is opened with a variable -/

theorem opened_is (t v s w : W) : (m.Opened t v s w).ifReturns fun r => r ≠ 0#32 → ∃ ty b, kind (node m t) = 7#32 ∧ Ex (table m) nm t (.forallE ty b) ∧ Ex (table m) nm (node m t).First ty ∧ Ex (table m) nm (node m t).Second b ∧
    Ex (table m) nm r (b.instantiate1 (.fvar v.toNat ty)) := by
  unfold Compiled.Diesis.Rules.Rules.Opened
  reads g
  refine branching (fun k1 => ?_) fun _ h => absurd rfl h
  reads g
  refine branching (fun k2 => ?_) fun _ h => absurd rfl h
  reads g
  refine branching (fun k3 => ?_) fun _ h => absurd rfl h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at k2 k3
  refine Outcome.ifReturns_mono (withValues_is g _ _ _ _) fun r hr nz => ?_
  obtain ⟨ty, b, xt, xb, x⟩ := g.isPi k1
  have xv : Ex (table m) nm (node m s).Second (.fvar v.toNat ty) := by
    have := Ex.fvar (T := table m) (nm := nm) (t := (node m s).Second) (ty := ty) k3.1 (by simp only [table_node, k3.2.2]; exact xt)
    simpa only [table_node, k3.2.1] using this
  have one : Last (table m) nm 1 s [.fvar v.toNat ty] := .succ (.inr k2.1) xv .zero
  have := g.closes hr xb (n := (1#32).toNat) one nz
  rw [instantiateList_cons, instantiateList_nil] at this
  exact ⟨ty, b, k1, x, xt, xb, this⟩

/-! ### A term is a proposition -/

theorem isProposition_is (t f z : W) : (m.IsProposition t f z).ifReturns fun b => b = true → ∃ e u, Ex (table m) nm t e ∧ (∀ d, WS d e → ∃ s, Infer env .io d e s ∧ Red env d s (.sort u)) ∧ Level.zeroWhereZero .zero u = true := by
  unfold Compiled.Diesis.Rules.Rules.IsProposition
  reads g
  refine branching (fun k => ?_) fun _ => nofun
  reads g
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at k
  obtain ⟨e, u, xe, xu, j⟩ : ∃ e u, Ex (table m) nm t e ∧ Lv (table m) nm (fact m f).Right u ∧ ∀ d, WS d e → ∃ s, Infer env .io d e s ∧ Red env d s (.sort u) := by
    rcases k.1 with h | h
    · obtain ⟨a, u, x, y, i⟩ := g.ofIsType true h; exact ⟨a, u, k.2 ▸ x, y, fun d w => (i d w).imp fun s h => ⟨weaken h.1, h.2⟩⟩
    · obtain ⟨a, u, x, y, i⟩ := g.ofIsType false h; exact ⟨a, u, k.2 ▸ x, y, i⟩
  refine branching (fun q _ => ?_) fun _ => ?_
  · cases xu.one (.zero q)
    exact ⟨e, _, xe, j, isAlwaysZero_of fun _ => Nat.le_refl _⟩
  reads g
  refine branching (fun k2 => ?_) fun _ => nofun
  reads g
  refine branching (fun k3 => ?_) fun _ => nofun
  reads g
  intro k4
  have k4 := of_decide_eq_true k4
  simp only [Bool.and_eq_true, decide_eq_true_eq] at k2
  obtain ⟨a, b, hs, x, y, h, p⟩ := g.ofAtMost (f := z) (by unfold says; rw [k2.1]; decide)
  rw [k2.2] at x
  cases x.one xu
  cases y.one (.zero k3)
  cases h with
  | nil _ =>
    refine ⟨e, _, xe, j, isAlwaysZero_of fun φ => ?_⟩
    have := p φ (by simp [Meets])
    rw [show number (fact m z) = 0#32 by unfold number; rw [k2.1]; decide] at this
    simpa using this
  | zero k _ _ => rw [table_node, k4] at k; exact absurd k (by decide)
  | positive k _ _ => rw [table_node, k4] at k; exact absurd k (by decide)

/-! ### The telescope of a constructor -/

theorem openConstructor_kept (made w : W) : Keeps nm D env m (m.OpenConstructor made w) := by
  unfold Compiled.Diesis.Rules.Rules.OpenConstructor
  reads g
  extract_lets v1
  refine branching (fun k => ?_) fun _ => Kept.refl g
  refine bound (hasRightLevels_is g _) fun b hb => ?_
  refine branching (fun e => ?_) fun _ => Kept.refl g
  reads g
  refine bound (withLevels_is g _ _ _) fun r hr => ?_
  refine branching (fun _ => Kept.refl g) fun nz => ?_
  reads g
  refine branching (fun f => ?_) fun _ => Kept.refl g
  obtain ⟨known, count⟩ := hb e
  obtain ⟨us, l, x⟩ := g.isConstant k
  obtain ⟨ci, ty, found, params, rfl, y⟩ := g.constants.type _ known
  have xr := g.levelled (x := .term _) hr y l nz
  refine say g _ _ _ _ fun _ => .openParameters (by rw [says_of]; decide) k (by rw [number_of]; decide) l xr (((g.ok xr).fresh _).2 (by rw [f]; exact Nat.zero_le _)) ?_
  rw [number_of]
  exact ⟨ci, [], found, by rw [params]; rfl⟩

theorem openParameter_kept (f s w : W) : Keeps nm D env m (m.OpenParameter f s w) := by
  unfold Compiled.Diesis.Rules.Rules.OpenParameter
  reads g
  extract_lets v1
  refine branching (fun k => ?_) fun _ => Kept.refl g
  reads g
  refine branching (fun few => ?_) fun _ => Kept.refl g
  reads g
  refine bound (opened_is g _ _ _ _) fun r hr => ?_
  refine branching (fun _ => Kept.refl g) fun nz => ?_
  reads g
  obtain ⟨small, us, e, kc, l, x, ws, ci, fvs, found, op⟩ := g.ofOpenParameters k
  obtain ⟨ty, b, _, x', xt, xb, xr⟩ := hr nz
  cases x.one x'
  have small : (number (fact m f)).toNat < 2 ^ 24 := by
    have := range32 (number (fact m f))
    simp only [BitVec.slt_eq_decide, decide_eq_true_eq, show (16777216#32).toInt = 16777216 from rfl] at few; omega
  have next : (number (fact m f) + 1#32).toNat = (number (fact m f)).toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
  obtain ⟨p1, p2⟩ := fact_parts 27#32 (number (fact m f) + 1#32) (by decide) (.inl (by omega))
  have num : ∀ l r s : W, number ⟨27#32 ||| (number (fact m f) + 1#32) <<< 5#32, l, r, s⟩ = number (fact m f) + 1#32 := fun _ _ _ => p2
  obtain ⟨fvs', op'⟩ := opened_append _ op rfl
  refine say g _ _ _ _ fun _ => .openParameters (by rw [says_of]; exact p1) kc (by rw [num, next]; omega) l xr (by rw [num, next]; exact opened ws.1 ws.2) ?_
  rw [num, next]
  exact ⟨ci, fvs', found, by rw [op', Nat.zero_add]⟩

theorem openFields_kept (f c : W) : Keeps nm D env m (m.OpenFields f c) := by
  unfold Compiled.Diesis.Rules.Rules.OpenFields
  reads g
  extract_lets v1
  refine branching (fun k => ?_) fun _ => Kept.refl g
  reads g
  refine branching (fun k2 => ?_) fun _ => Kept.refl g
  reads g
  refine branching (fun k3 => ?_) fun _ => Kept.refl g
  reads g
  refine branching (fun k4 => ?_) fun _ => Kept.refl g
  reads g
  obtain ⟨small, us, e, kc, l, x, ws, op⟩ := g.ofOpenParameters k
  obtain ⟨_, _, shape⟩ := g.ofConstructor k2
  rw [k3, k4] at shape
  have num : ∀ l r s : W, number ⟨28#32, l, r, s⟩ = 0#32 := fun _ _ _ => by rw [number_of]; decide
  refine say g _ _ _ _ fun _ => .openFields (by rw [says_of]; decide) kc (by rw [num]; decide) small l x ws shape (by rw [num]; rfl) ?_
  rw [num]
  exact ⟨e, op, fun k rows h q => ⟨rows, by rw [← h]; congr 1; simp, q⟩⟩

set_option maxHeartbeats 1000000 in
theorem passField_kept (f t z s w : W) : Keeps nm D env m (m.PassField f t z s w) := by
  unfold Compiled.Diesis.Rules.Rules.PassField
  reads g
  extract_lets v1 v2
  refine branching (fun k => ?_) fun _ => Kept.refl g
  reads g
  refine branching (fun kp => ?_) fun _ => Kept.refl g
  refine reading (loose_is _) ?_
  refine branching (fun shut => ?_) fun _ => Kept.refl g
  refine reading (number_is _) ?_
  refine branching (fun few => ?_) fun _ => Kept.refl g
  refine reading (g.term _) ?_
  refine reading (loose_is _) ?_
  have few := Bool.and_eq_true_iff.mp few
  obtain ⟨small, small', us, e, nP, nF, F, kc, l, x, ws, shape, depth, r0, op, passed⟩ := g.ofOpenFields k
  have small : (number (fact m f)).toNat < 2 ^ 24 := by
    have := range32 (number (fact m f)); have few := few.1
    simp only [BitVec.slt_eq_decide, decide_eq_true_eq, show (16777216#32).toInt = 16777216 from rfl] at few; omega
  have small' : (fact m f).Subject.toNat < 2 ^ 24 := by
    have := range32 (fact m f).Subject; have few := few.2
    simp only [BitVec.slt_eq_decide, decide_eq_true_eq, show (16777216#32).toInt = 16777216 from rfl] at few; omega
  have next : (number (fact m f) + 1#32).toNat = (number (fact m f)).toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
  have next' : v2.toNat = (fact m f).Subject.toNat + 1 := by simp only [v2]; rw [BitVec.toNat_add]; simp; omega
  obtain ⟨p1, p2⟩ := fact_parts 28#32 (number (fact m f) + 1#32) (by decide) (.inl (by omega))
  have num : ∀ l r s : W, number ⟨28#32 ||| (number (fact m f) + 1#32) <<< 5#32, l, r, s⟩ = number (fact m f) + 1#32 := fun _ _ _ => p2
  obtain ⟨ty, b, xt, xb, x'⟩ := g.isPi kp
  cases x.one x'
  refine branching (fun free => ?_) fun _ => ?_
  · reads g
    refine say g _ _ _ _ fun _ => .openFields (by rw [says_of]; exact p1) kc (by rw [num, next]; omega) (by rw [next']; omega) l xb (by rw [next']; exact ws.2.mono (Nat.le_succ _)) shape (by rw [num, next, next', depth]; omega) ?_
    rw [num, next]
    refine ⟨r0, op, fun k rows h q => ?_⟩
    have unused : b.hasLooseBVarB 0 = false := by rw [hasLooseBVarB_eq]; exact hasLooseBVar_eq_false_of_bounded b ((g.ok xb).loose 0 (by rw [free]; decide)) (Nat.le_refl _)
    obtain ⟨rows', a, c⟩ := passed (k + 1) rows (by rw [projGuardRowsGo, unused]; exact h) q
    exact ⟨rows', by rw [← a]; congr 1; omega, c⟩
  refine bound (opened_is g _ _ _ _) fun r hr => ?_
  refine branching (fun _ => Kept.refl g) fun nz => ?_
  refine bound (isProposition_is g _ _ _) fun b' hp => ?_
  refine branching (fun e1 => ?_) fun _ => Kept.refl g
  reads g
  obtain ⟨ty', b', _, x', _, _, xr⟩ := hr nz
  cases x.one x'
  obtain ⟨dom, u, xd, i, zero⟩ := hp e1
  cases xd.one xt
  refine say g _ _ _ _ fun _ => .openFields (by rw [says_of]; exact p1) kc (by rw [num, next]; omega) (by rw [next']; omega) l xr (by rw [next']; exact opened ws.1 ws.2) shape (by rw [num, next, next', depth]; omega) ?_
  rw [num, next]
  refine ⟨r0, op, fun k rows h q => ?_⟩
  obtain ⟨s, i, red⟩ := i _ ws.1
  have : ∃ rows', projGuardRowsGo (k + 1) (nP + (number (fact m f)).toNat) (.forallE ty b) = some rows' ∧ GuardRows env .zero rows' := by
    rw [← depth]
    rw [depth, ← Nat.add_assoc, ← depth] at h
    rw [projGuardRowsGo]
    cases used : b.hasLooseBVarB 0 with
    | true =>
      have h : projGuardRowsGo k ((fact m f).Subject.toNat + 1) (b.instantiate1 (.fvar (fact m f).Subject.toNat ty)) = some rows := by rw [← h]
      simp only [ite_true, h]
      exact ⟨_, rfl, .row i red zero q⟩
    | false =>
      have closed : b.looseBVarsBounded 0 = true := looseBVarsBounded_of_not_hasLooseBVar b (by
        have : (Expr.forallE ty b).looseBVarsBounded 0 = true := (g.ok x).loose 0 (by rw [shut]; decide)
        simp only [looseBVarsBounded, Bool.and_eq_true] at this; exact this.2) (by rw [← hasLooseBVarB_eq]; exact used)
      rw [instantiate1_eq_self closed] at h
      exact ⟨rows, by rw [← h]; simp only [Bool.false_eq_true, ite_false], q⟩
  obtain ⟨rows', a, c⟩ := this
  obtain ⟨rows2, a, c⟩ := passed (k + 1) rows' a c
  exact ⟨rows2, by rw [← a]; congr 1; omega, c⟩

theorem givesProof_kept (f c t z : W) : Keeps nm D env m (m.GivesProof f c t z) := by
  unfold Compiled.Diesis.Rules.Rules.GivesProof
  reads g
  extract_lets v1
  refine branching (fun k => ?_) fun _ => Kept.refl g
  reads g
  refine branching (fun k2 => ?_) fun _ => Kept.refl g
  reads g
  refine branching (fun k3 => ?_) fun _ => Kept.refl g
  reads g
  refine branching (fun kp => ?_) fun _ => Kept.refl g
  refine bound (isProposition_is g _ _ _) fun b' hp => ?_
  refine branching (fun e1 => ?_) fun _ => Kept.refl g
  reads g
  obtain ⟨small, small', us, e, nP, nF, F, kc, l, x, ws, shape, depth, r0, op, passed⟩ := g.ofOpenFields k3
  obtain ⟨_, _, cv, cvT, caps, c1, c2, c3⟩ := g.ofConstructor k
  obtain ⟨cv', cvT', caps', c1', _, _⟩ := shape
  rw [k2] at c1
  cases c1.symm.trans c1'
  obtain ⟨p1, p2⟩ := fact_parts 29#32 (number (fact m f)) (by decide) (.inl (by omega))
  have num : ∀ l r s : W, number ⟨29#32 ||| number (fact m f) <<< 5#32, l, r, s⟩ = number (fact m f) := fun _ _ _ => p2
  obtain ⟨ty, b, xt, xb, x'⟩ := g.isPi kp
  cases x.one x'
  obtain ⟨dom, u, xd, i, zero⟩ := hp e1
  cases xd.one xt
  obtain ⟨s, i, red⟩ := i _ ws.1
  obtain ⟨rows', a, c⟩ := passed 0 _ (by rw [projGuardRowsGo]) (.row (by rw [← depth]; exact i) (by rw [← depth]; exact red) zero .nil)
  refine say g _ _ _ _ fun _ => .givesProof (by rw [says_of]; exact p1) kc l ?_
  rw [num]
  exact ⟨r0, rows', op, a, c⟩

/-! ### The sort of a structure -/

theorem endsIn_is (t s : W) (k : kind (node m s) = 3#32) : (m.EndsIn t s).ifReturns fun b => b = true → ∀ e, Ex (table m) nm t e → ∃ u, Lv (table m) nm (node m s).First u ∧ formerResSort e = some u := by
  unfold Compiled.Diesis.Rules.Rules.EndsIn
  obtain ⟨u, l, xs⟩ := g.isSort k
  refine loop_ifReturns (fun x => ∀ e, Ex (table m) nm t e → ∃ e', Ex (table m) nm x e' ∧ e.piResult = e'.piResult) (fun e x => ⟨e, x, rfl⟩) fun x h => ?_
  unfold Compiled.Diesis.Rules.Rules.EndsIn.loop1
  change (Outcome.bind (m.Term x) _).ifReturns _
  reads g
  refine branching (fun kp => ?_) fun _ yes => ?_
  · refine reading (g.term _) ?_
    intro e xe
    obtain ⟨e', x', q⟩ := h e xe
    obtain ⟨ty, b, _, xb, x2⟩ := g.isPi kp
    cases x'.one x2
    exact ⟨b, xb, q⟩
  · intro e xe
    have := of_decide_eq_true yes
    subst this
    obtain ⟨e', x', q⟩ := h _ xe
    cases x'.one xs
    exact ⟨u, l, by unfold formerResSort; rw [q]; rfl⟩

theorem isNotAlwaysZero_is (l w : W) : (m.IsNotAlwaysZero l w).ifReturns fun b => b = true → ∀ u, Lv (table m) nm l u → u.isAlwaysZero = false := by
  unfold Compiled.Diesis.Rules.Rules.IsNotAlwaysZero
  suffices h : (m.IsNotAlwaysZero l w).ifReturns fun b => b = true → ∀ u, Lv (table m) nm l u → 0 < u.eval fun _ => 1 by
    refine Outcome.ifReturns_mono h fun b h e u x => ?_
    cases z : u.isAlwaysZero with
    | false => rfl
    | true => have := h e u x; rw [ConLeche.Level.isAlwaysZero_iff.mp z] at this; exact absurd this (Nat.lt_irrefl _)
  unfold Compiled.Diesis.Rules.Rules.IsNotAlwaysZero
  refine loop_ifReturns (fun s => (∀ u, Lv (table m) nm s.1 u → 0 < u.eval fun _ => 1) → ∀ u, Lv (table m) nm l u → 0 < u.eval fun _ => 1) id fun s h => ?_
  unfold Compiled.Diesis.Rules.Rules.IsNotAlwaysZero.loop1
  change (Outcome.bind (m.Term s.1) _).ifReturns _
  reads g
  refine branching (fun k _ => h fun u x => ?_) fun _ => ?_
  · simp only [Bool.or_eq_true, decide_eq_true_eq] at k
    cases x <;> simp_all [Level.eval]
  reads g
  extract_lets next1
  refine branching (fun k => fun f => h fun u x => ?_) fun _ => ?_
  · cases x with
    | imax _ _ r => have := f _ r; simp only [Level.eval]; split <;> omega
    | _ => simp_all
  reads g
  refine branching (fun k => fun f => h fun u x => ?_) fun _ => nofun
  cases x with
  | max _ a b =>
    simp only [Level.eval]
    split at f
    · have := f _ a; omega
    · have := f _ b; omega
  | _ => simp_all

theorem isProofGiven_is (f c us nP n : W) : (m.IsProofGiven f c us nP n).ifReturns fun b => b = true → ∀ ls, Lvs (table m) nm us ls → GivesProofAt env (nm c) ls nP.toNat n.toNat := by
  unfold Compiled.Diesis.Rules.Rules.IsProofGiven
  reads g
  refine branching (fun k => ?_) fun _ => nofun
  reads g
  refine branching (fun k2 => ?_) fun _ => nofun
  reads g
  intro k3 ls l
  simp only [Bool.and_eq_true, decide_eq_true_eq] at k2 k3
  obtain ⟨us', _, l', p⟩ := g.ofGivesProof k
  rw [k3.2.2] at l'
  cases l.one l'
  rwa [k2.1, k2.2, k3.2.1] at p
end

/-! ### Taking a field -/

variable (wf : EnvWF env) (g : Good nm D env m)
include wf g

omit wf g in
theorem named {sn : Name} {tbl : ProjTable} (h : env.findTable? sn = some tbl) : tbl.structName = sn := by
  unfold Env.findTable? at h; split at h
  · simpa using List.find?_some h
  · cases h

omit wf g in
theorem entry_there {sn : Name} {tbl : ProjTable} {i : Nat} (h : env.findTable? sn = some tbl) (l : i < tbl.numFields) : env.findProj? sn i = some (tbl.entry i) := by
  unfold Env.findProj?; rw [h]; exact ite_eq_left l

theorem project_kept (before from_ reduces constructor projections to : W) : Keeps nm D env m (m.Project before from_ reduces constructor projections to) := by
  unfold Compiled.Diesis.Rules.Rules.Project
  reads g
  refine bound (function_there g _ _ (Nat.le_refl _)) fun p hp => ?_
  reads g
  extract_lets v1
  refine branching (fun k1 => ?_) fun _ => Kept.refl g
  refine bound (reduced_is g _ _) fun value hv => ?_
  refine bound (headed g _) fun hd hhd => ?_
  reads g
  refine branching (fun k2 => ?_) fun _ => Kept.refl g
  refine bound (hasRightLevels_is g _) fun b hb => ?_
  refine branching (fun e1 => ?_) fun _ => Kept.refl g
  reads g
  refine branching (fun k3 => ?_) fun _ => Kept.refl g
  reads g
  refine branching (fun k4 => ?_) fun _ => Kept.refl g
  reads g
  refine branching (fun _ => Kept.refl g) fun known => ?_
  reads g
  extract_lets v2
  refine branching (fun k5 => ?_) fun _ => Kept.refl g
  reads g
  refine branching (fun k6 => ?_) fun _ => Kept.refl g
  reads g
  refine branching (fun k7 => ?_) fun _ => Kept.refl g
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq] at k3 k4 k5
  obtain ⟨k5, neg, less, same⟩ := k5
  obtain ⟨v, us, xv, xus, vfn⟩ := hhd k2
  obtain ⟨small3, small4, cvc, cvT, caps, c1, c2, c3⟩ := g.ofConstructor k3.1
  obtain ⟨small1, small2, tbl, cvT', caps', p1, p2, p3, p4, p5, p6, p7, p8⟩ := g.ofProjections k4.1
  rw [k4.2.1] at p1 p2 p3 p5
  rw [k4.2.2] at p4
  rw [k3.2] at c1
  have small2 : v2.toNat < 2 ^ 20 := small2
  have p7 : tbl.numFields = v2.toNat := p7
  have pos : (node m p).Second.toNat < 2 ^ 31 := by
    have := range32 (node m p).Second
    simp only [BitVec.slt_eq_decide, decide_eq_false_iff_not, BitVec.toInt_zero] at neg; omega
  have less : (node m p).Second.toNat < v2.toNat := by
    have := range32 (node m p).Second; have := range32 v2
    simp only [BitVec.slt_eq_decide, decide_eq_true_eq] at less; omega
  have countV := g.count xv
  have len : v.getAppArgs.length = (fact m projections).Right.toNat + v2.toNat := by rw [← countV, k7]; bv_omega
  refine bound (function_there g _ _ (by rw [k7]; bv_omega)) fun r hr => ?_
  reads g
  refine bound (sameArguments_is g _ _ _) fun b same' => ?_
  refine branching (fun e2 => ?_) fun _ => Kept.refl g
  refine bound (function_is g _ _) fun res hres => ?_
  refine branching (fun e3 => ?_) fun _ => Kept.refl g
  subst e3
  obtain ⟨_, u, u', both⟩ := same' e2
  obtain ⟨f, xf, _, _, fa⟩ := hr.view xv
  obtain ⟨f', a, rfl, last, flen⟩ := argument_at (e := v) (n := (fact m projections).Right.toNat + (node m p).Second.toNat) (by rw [fa, len]; congr 1; bv_omega) (by rw [len]; omega)
  have xa : Ex (table m) nm (node m r).Second a := by cases xf with | app _ _ x => exact x
  rw [← hp.one both.left, ← (hres.resolve_left (g.notZero xa)).2.one both.right] at both
  obtain ⟨e, xe, xp⟩ := g.isProj k1
  obtain ⟨v', xv', red⟩ := hv _ xe (g.notZero xv)
  cases xv'.one xv
  refine congruence wf g _ _ _ _ _ _ both ⟨_, _, xp, xa, fun d w => ?_⟩
  have entry := entry_there p1 (i := (node m p).Second.toNat) (by rw [p7]; exact less)
  have levels : us.length = tbl.levelParams.length := by
    obtain ⟨ls, a, b⟩ := g.constants.parameters _ known
    obtain ⟨_, a', _, n, _⟩ := g.isLevels a.kinds
    obtain ⟨_, h', _, n', _⟩ := g.isLevels xus.kinds
    have : ls.length = us.length := by rw [a.one a', xus.one h', ← n, ← n', k5]
    rw [← this, b, List.length_map, p5]
  refine .trans (.projArg (red d w)) ?_
  have step := Red.proj (d := d) (e := v) entry (by rw [vfn]; exact congrArg (Expr.const · us) p4.symm) (by show _ < tbl.numFields; rw [p7]; exact less) (by rw [len]; exact by rw [ProjTable.entry, p6, p7]) levels (by rw [show (tbl.entry (node m p).Second.toNat).ctor = tbl.ctor from rfl, p4]; exact c1)
    (ConLeche.Rules.peelPis_isSome_instantiateLevelParams _ _ _ (by rw [len, ← same, ← k6]; exact c2))
  rw [last, fa, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by rw [len]; bv_omega), ← List.getD_eq_getElem?_getD]
  rwa [show (tbl.entry (node m p).Second.toNat).numParams = tbl.numParams from rfl, p6] at step

theorem projectionTyped_kept (term typed reduces projections field sort way givesProof withLevels values with_ : W) : Keeps nm D env m (m.ProjectionTyped term typed reduces projections field sort way givesProof withLevels values with_) := by
  unfold Compiled.Diesis.Rules.Rules.ProjectionTyped
  reads g
  extract_lets v1
  refine branching (fun k1 => ?_) fun _ => Kept.refl g
  reads g
  refine branching (fun k2 => ?_) fun _ => Kept.refl g
  refine bound (reduced_is g _ _) fun type hty => ?_
  refine bound (headed g _) fun hd hhd => ?_
  reads g
  refine branching (fun _ => Kept.refl g) fun nz => ?_
  reads g
  refine branching (fun k3 => ?_) fun _ => Kept.refl g
  refine bound (hasRightLevels_is g _) fun b hb => ?_
  refine branching (fun e1 => ?_) fun _ => Kept.refl g
  reads g
  refine branching (fun k4 => ?_) fun _ => Kept.refl g
  reads g
  refine branching (fun less => ?_) fun _ => Kept.refl g
  reads g
  refine branching (fun k5 => ?_) fun _ => Kept.refl g
  reads g
  refine branching (fun k6 => ?_) fun _ => Kept.refl g
  reads g
  refine branching (fun k7 => ?_) fun _ => Kept.refl g
  reads g
  refine branching (fun k8 => ?_) fun _ => Kept.refl g
  reads g
  refine bound (endsIn_is g _ _ k8) fun b hends => ?_
  refine branching (fun e2 => ?_) fun _ => Kept.refl g
  refine bound (isNotAlwaysZero_is g _ _) fun b hnz => ?_
  extract_lets next1
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at k2 k3 k4 k6
  obtain ⟨all, grade⟩ : ∃ all : Bool, says (fact m typed) = if all then 3#32 else 4#32 := by
    rcases k2.1 with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  obtain ⟨e, tpe, xe, xt, i⟩ := g.ofTyped all grade
  rw [k2.2] at xe
  obtain ⟨te, xte, red⟩ := hty _ xt nz
  obtain ⟨te', us, xte', xus, tfn⟩ := hhd k3.1
  cases xte.one xte'
  obtain ⟨known, count⟩ := hb e1
  obtain ⟨small1, small2, tbl, cvT, caps, p1, p2, p3, p4, p5, p6, p7, p8⟩ := g.ofProjections k4.1
  rw [k4.2.1] at p1 p2 p3 p5
  obtain ⟨body, xb, tbl', p1', bodyIs⟩ := g.ofField k6.1
  rw [k6.2] at p1'
  cases p1.symm.trans p1'
  rw [k7] at bodyIs
  obtain ⟨e', xe', xp⟩ := g.isProj k1
  cases xe.one xe'
  generalize fn : (number (fact m projections)).sshiftRight' 1#32 = nf at *
  have pos : (node m term).Second.toNat < 2 ^ 31 := by
    have := range32 (node m term).Second; have neg := k4.2.2
    simp only [BitVec.slt_eq_decide, decide_eq_false_iff_not, BitVec.toInt_zero] at neg; omega
  have less : (node m term).Second.toNat < nf.toNat := by
    have := range32 (node m term).Second; have := range32 nf
    simp only [BitVec.slt_eq_decide, decide_eq_true_eq] at less; omega
  have entry := entry_there p1 (i := (node m term).Second.toNat) (by rw [p7]; exact less)
  have countT := g.count xte
  have finish : ProjGuard env (tbl.entry (node m term).Second.toNat) us → Keeps nm D env m next1 := by
    intro guard
    simp only [next1]
    reads g
    refine branching (fun k9 => ?_) fun _ => Kept.refl g
    refine bound (withoutArguments_is g _ _ _) fun none hn => ?_
    reads g
    refine branching (fun k10 => ?_) fun _ => Kept.refl g
    refine bound (withLevels_is g _ _ _) fun open_ ho => ?_
    refine branching (fun _ => Kept.refl g) fun nz1 => ?_
    refine bound (withValues_is g _ _ _ _) fun res hres => ?_
    refine branching (fun _ => Kept.refl g) fun nz2 => ?_
    reads g
    simp only [Bool.and_eq_true, decide_eq_true_eq] at k9
    have nn : none ≠ 0#32 := by rintro rfl; rw [g.first] at k10; exact absurd k10 (by decide)
    obtain ⟨t2, hn⟩ := hn.resolve_left nn
    obtain ⟨vs, xvs, _⟩ := g.isValues (.inl k9.1)
    cases xvs with
    | nil k => rw [table_node, k9.1] at k; exact absurd k (by decide)
    | @cons _ v vs k xvs xv =>
    rw [table_node, k9.2] at xv
    cases xv.one xe
    obtain ⟨ws, xw, _, rfl⟩ := hn.values xvs xte
    cases xw with
    | cons k _ _ => rw [table_node, k10] at k; exact absurd k (by decide)
    | nil _ =>
    rw [← countT, k5, Nat.sub_self, List.drop_zero, List.append_nil] at xvs
    have lastV := (Vals.cons (T := table m) k xvs (by rw [table_node, k9.2]; exact xe)).last
    have xo := g.levelled (x := .term body) ho xb xus nz1
    have xres := g.closes hres xo (n := ((fact m projections).Right + 1#32).toNat) (vs := e :: te.getAppArgs.reverse) (by
      have : (e :: te.getAppArgs.reverse).length = ((fact m projections).Right + 1#32).toNat := by simp only [List.length_cons, List.length_reverse, ← countT, k5]; bv_omega
      rw [← this]; exact lastV) nz2
    refine sayTyped g all xp xres (fun d w => ?_) _ _ (by rw [grade]; cases all <;> decide)
    have inf := Infer.proj (sn := nm (node m term).First) (i := (node m term).Second.toNat) (i d w) (red d ((i d w).scoped wf w)) (by rw [tfn, k3.2]) entry (by rw [← countT, k5]; exact p6.symm) (by rw [count us xus, k3.2]; exact congrArg List.length p5.symm) guard
    simp only [ProjEntry.typeAt, ProjTable.entry, p5, ← bodyIs] at inf
    rwa [k3.2]
  obtain ⟨ci, ty, found, params, rfl, y⟩ := g.constants.type _ known
  rw [k3.2] at found y
  cases found.symm.trans p2
  obtain ⟨u, xu, ends⟩ := hends e2 _ y
  have struct : env.find? (tbl.entry (node m term).Second.toNat).structName = some (.indInfo cvT caps) := by
    rw [show (tbl.entry (node m term).Second.toNat).structName = tbl.structName from rfl, named p1]; exact p2
  refine branching (fun e3 => finish (.notProp struct ends (hnz e3 u xu))) fun _ => ?_
  refine bound (isProofGiven_is g _ _ _ _ _) fun b hg => ?_
  refine branching (fun e4 => finish ?_) fun _ => Kept.refl g
  cases z : u.isAlwaysZero with
  | false => exact .notProp struct ends z
  | true =>
    obtain ⟨r, rows, ⟨ci, fvs, f1, f2⟩, f3, f4⟩ := hg e4 us xus
    refine .prop struct ends z (rows := rows) ?_ f4
    unfold projGuardRows
    simp only [ProjTable.entry, p4, f1, p6, f2, f3]
end Allegro

-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Allegro.Types
open Dotnet ConLeche ConLeche.Rules ConLeche.Expr Depth

/-! The rules of equality that open no binder. -/

namespace Allegro
open Compiled.Diesis.Rules (Row Constant)
variable {nm : W → Name} {D : Declares} {env : Env} {m : M} {T : Table}

theorem sayEqual (g : Good nm D env m) {l r : W} {a b : Expr} (x : Ex (table m) nm l a) (y : Ex (table m) nm r b) (h : ∀ d, WS d a → WS d b → DefEq env d a b) : Keeps nm D env m (m.Say 2#32 l r 0#32) :=
  say g _ _ _ _ fun _ => .equal (by rw [says_of]; decide) x y h

variable (g : Good nm D env m)

/-! ### Levels -/

theorem equiv_refl (l : Level) : Level.isEquiv l l = true := Level.isEquiv_iff.2 fun _ => rfl
theorem equivList_refl : ∀ ls : List Level, Level.isEquivList ls ls = true
  | [] => rfl
  | l :: ls => by simp [Level.isEquivList, equiv_refl, equivList_refl ls]

include g

theorem atMost (f : W) (i : (fact m f).Info = 17#32) (n : kind (node m (fact m f).Subject) = 21#32) :
    ∃ l r, Lv (table m) nm (fact m f).Left l ∧ Lv (table m) nm (fact m f).Right r ∧ ∀ φ, l.eval φ ≤ r.eval φ := by
  obtain ⟨l, r, hs, xl, xr, xh, h⟩ := g.ofAtMost (f := f) (by unfold says; rw [i]; decide)
  refine ⟨l, r, xl, xr, fun φ => ?_⟩
  have z : (number (fact m f)).toInt = 0 := by unfold number; rw [i]; decide
  have := h φ (by cases xh with | nil _ => exact nofun | zero k _ _ => simp_all | positive k _ _ => simp_all)
  omega

theorem sameLevel_is (l r a b : W) : (m.SameLevel l r a b).ifReturns fun c => c = true → ∀ u v, Lv (table m) nm l u → Lv (table m) nm r v → Level.isEquiv u v = true := by
  unfold Compiled.Diesis.Rules.Rules.SameLevel
  split
  · rename_i e; subst e; intro _ u v x y; rw [x.one y]; exact equiv_refl _
  run g
  split
  case isFalse => exact nofun
  rename_i p
  simp only [Bool.and_eq_true, decide_eq_true_eq] at p
  split
  case isFalse => exact nofun
  rename_i q
  simp only [Bool.and_eq_true, decide_eq_true_eq] at q
  simp only [Outcome.value_ifReturns, decide_eq_true_eq]
  intro n u v x y
  obtain ⟨u1, v1, x1, y1, h1⟩ := atMost g a p.1 q.1
  obtain ⟨u2, v2, x2, y2, h2⟩ := atMost g b q.2.1 n
  rw [p.2.1] at x1; rw [p.2.2] at y1; rw [q.2.2.1] at x2; rw [q.2.2.2] at y2
  cases x.one x1; cases x.one y2; cases y.one y1; cases y.one x2
  exact Level.isEquiv_iff.2 fun φ => Nat.le_antisymm (h1 φ) (h2 φ)

theorem areSameLevels_is (f l r : W) : (m.AreSameLevels f l r).ifReturns fun c => c = true → ∀ u v, Lvs (table m) nm l u → Lvs (table m) nm r v → Level.isEquivList u v = true := by
  unfold Compiled.Diesis.Rules.Rules.AreSameLevels
  split
  · rename_i e; subst e; intro _ u v x y; rw [x.one y]; exact equivList_refl _
  run g
  simp only [Outcome.value_ifReturns, Bool.and_eq_true, decide_eq_true_eq]
  rintro ⟨k, rfl, rfl⟩ u v x y
  obtain ⟨u', v', x', y', h⟩ := g.ofSameLevels k
  rwa [x.one x', y.one y']

/-! ### The rules -/

theorem turnRound_kept (s : W) : Keeps nm D env m (m.TurnRound s) := by
  unfold Compiled.Diesis.Rules.Rules.TurnRound
  run g
  split
  case isFalse => exact Kept.refl g
  rename_i k
  obtain ⟨a, b, x, y, h⟩ := g.ofEqual k
  exact sayEqual g y x fun d w w' => .symm (h d w' w)

theorem equalSorts_kept (l r a b : W) : Keeps nm D env m (m.EqualSorts l r a b) := by
  unfold Compiled.Diesis.Rules.Rules.EqualSorts
  run g
  split
  case isFalse => exact Kept.refl g
  rename_i k
  split
  case isFalse => exact Kept.refl g
  rename_i k'
  refine bound (sameLevel_is g _ _ _ _) fun c hc => ?_
  split
  case isFalse => exact Kept.refl g
  rename_i e
  obtain ⟨u, x, x'⟩ := g.isSort k
  obtain ⟨v, y, y'⟩ := g.isSort k'
  exact sayEqual g x' y' fun d _ _ => .sort (hc e _ _ x y)

theorem equalLevels_kept (l r a b o : W) : Keeps nm D env m (m.EqualLevels l r a b o) := by
  unfold Compiled.Diesis.Rules.Rules.EqualLevels
  run g
  split
  case isFalse => exact Kept.refl g
  rename_i k
  split
  case isFalse => exact Kept.refl g
  rename_i k'
  refine bound (sameLevel_is g _ _ _ _) fun c hc => ?_
  split
  case isFalse => exact Kept.refl g
  rename_i e
  refine bound (areSameLevels_is g _ _ _) fun c hc' => ?_
  split
  case isFalse => exact Kept.refl g
  rename_i e'
  obtain ⟨us, x, _⟩ := g.isLevels (.inr k)
  obtain ⟨vs, y, _⟩ := g.isLevels (.inr k')
  refine say g _ _ _ _ fun _ => .sameLevels (by rw [says_of]; decide) x y ?_
  cases x with
  | nil _ => simp_all
  | cons _ x xs =>
    cases y with
    | nil _ => simp_all
    | cons _ y ys => simp only [Level.isEquivList, Bool.and_eq_true]; exact ⟨hc e _ _ x y, hc' e' _ _ xs ys⟩

theorem equalConstants_kept (l r a : W) : Keeps nm D env m (m.EqualConstants l r a) := by
  unfold Compiled.Diesis.Rules.Rules.EqualConstants
  run g
  split
  case isFalse => exact Kept.refl g
  rename_i k
  split
  case isFalse => exact Kept.refl g
  rename_i k'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at k'
  refine bound (areSameLevels_is g _ _ _) fun c hc => ?_
  split
  case isFalse => exact Kept.refl g
  rename_i e
  obtain ⟨u, x, x'⟩ := g.isConstant k
  obtain ⟨v, y, y'⟩ := g.isConstant k'.1
  rw [← k'.2] at y'
  exact sayEqual g x' y' fun d _ _ => .const (hc e _ _ x y)

theorem Good.isApply {t : W} (k : kind (node m t) = 5#32) : ∃ f a, Ex (table m) nm (node m t).First f ∧ Ex (table m) nm (node m t).Second a ∧ Ex (table m) nm t (.app f a) := by
  obtain ⟨e, x, _⟩ := g.isTerm (t := t) (by rw [k]; decide)
  cases x with
  | app _ p q => exact ⟨_, _, p, q, .app k p q⟩
  | _ => simp_all

theorem equalApplications_kept (l r f a : W) : Keeps nm D env m (m.EqualApplications l r f a) := by
  unfold Compiled.Diesis.Rules.Rules.EqualApplications
  run g
  split
  case isFalse => exact Kept.refl g
  rename_i k
  split
  case isFalse => exact Kept.refl g
  rename_i k'
  refine bound (same_is g _ _ _) fun c hc => ?_
  split
  case isFalse => exact Kept.refl g
  rename_i e
  refine bound (same_is g _ _ _) fun c hc' => ?_
  split
  case isFalse => exact Kept.refl g
  rename_i e'
  obtain ⟨_, _, p, q, x⟩ := g.isApply k
  obtain ⟨_, _, p', q', y⟩ := g.isApply k'
  exact sayEqual g x y fun d w w' => .app ((hc e).1.2.2 _ _ p p' d w.1 w'.1) ((hc' e').1.2.2 _ _ q q' d w.2 w'.2)

theorem equalProjections_kept (l r s : W) : Keeps nm D env m (m.EqualProjections l r s) := by
  unfold Compiled.Diesis.Rules.Rules.EqualProjections
  run g
  split
  case isFalse => exact Kept.refl g
  rename_i k
  split
  case isFalse => exact Kept.refl g
  rename_i k'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at k'
  refine bound (same_is g _ _ _) fun c hc => ?_
  split
  case isFalse => exact Kept.refl g
  rename_i e
  obtain ⟨_, x, _⟩ := g.isTerm (t := l) (by rw [k]; decide)
  obtain ⟨_, y, _⟩ := g.isTerm (t := r) (by rw [k'.1]; decide)
  cases x with
  | proj _ p =>
    cases y with
    | proj _ q =>
      refine sayEqual g (.proj k p) (.proj k'.1 q) fun d w w' => ?_
      simp only [table_node, ← k'.2.1, ← k'.2.2]
      exact .proj ((hc e).1.2.2 _ _ p q d w w')
    | _ => simp_all
  | _ => simp_all

theorem isNumber_shape (t : W) : (m.IsNumber_Diesis_Rules_Node (node m t)).ifReturns fun b => b = true → ∃ n, (Ex (table m) nm t (.lit (.natVal n)) ∨ n = 0 ∧ Ex (table m) nm t (.const natZeroName [])) ∧ (m.ValueOf (node m t)).ifReturns fun v => 0 ≤ v.value ∧ v.value.toNat = n := by
  have v := valueOf_is g t
  unfold Compiled.Diesis.Rules.Rules.IsNumber_Diesis_Rules_Node
  run g
  split
  · rename_i k
    exact fun _ => ⟨_, .inl (.nat k), Outcome.ifReturns_mono v fun _ h => ⟨h.1, h.2.1 k⟩⟩
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at h
    obtain ⟨k, l, z⟩ := h
    simp only [Outcome.value_ifReturns, decide_eq_true_eq]
    intro n
    refine ⟨0, .inr ⟨rfl, ?_⟩, Outcome.ifReturns_mono v fun _ h => ⟨h.1, by rw [h.2.2 (by rw [k]; decide)]; rfl⟩⟩
    have := Ex.const (nm := nm) (T := table m) k (noLevels n)
    rwa [table_node, l, (g.names.zero z).1] at this
  · exact nofun

theorem equalNumbers_kept (l r : W) : Keeps nm D env m (m.EqualNumbers l r) := by
  unfold Compiled.Diesis.Rules.Rules.EqualNumbers
  run g
  refine bound (isNumber_shape g _) fun c hc => ?_
  split
  case isFalse => exact Kept.refl g
  rename_i e
  refine bound (isNumber_shape g _) fun c hc' => ?_
  split
  case isFalse => exact Kept.refl g
  rename_i e'
  obtain ⟨n, x, v⟩ := hc e
  obtain ⟨n', y, v'⟩ := hc' e'
  refine bound v fun v hv => ?_
  refine bound v' fun v' hv' => ?_
  split
  case isFalse => exact Kept.refl g
  rename_i q
  simp only [BigInteger.eq, decide_eq_true_eq] at q
  obtain rfl : n = n' := by rw [← hv.2, ← hv'.2, q]
  rcases x with x | ⟨z, x⟩ <;> rcases y with y | ⟨z', y⟩
  · exact sayEqual g x y fun _ _ _ => .refl
  · subst z'; exact sayEqual g x y fun _ _ _ => .natZero
  · subst z; exact sayEqual g x y fun _ _ _ => .symm .natZero
  · exact sayEqual g x y fun _ _ _ => .refl

theorem equalSuccessors_kept (n b t s : W) : Keeps nm D env m (m.EqualSuccessors n b t s) := by
  unfold Compiled.Diesis.Rules.Rules.EqualSuccessors
  run g
  split
  case isFalse => exact Kept.refl g
  rename_i k
  split
  case isFalse => exact Kept.refl g
  rename_i k'
  split
  case isFalse => exact Kept.refl g
  rename_i a
  have one : (BigInteger.of 1).value = 1 := by decide
  refine bound (isConstant_is g _ _) fun c hc => ?_
  split
  case isFalse => exact Kept.refl g
  rename_i e
  obtain ⟨nz, x⟩ := hc e
  refine bound (valueOf_is g _) fun v hv => ?_
  refine bound (valueOf_is g _) fun w hw => ?_
  refine bound (sum_is _ _) fun z hz => ?_
  split
  case isFalse => exact Kept.refl g
  rename_i e
  simp only [BigInteger.eq, decide_eq_true_eq] at e
  refine bound (same_is g _ _ _) fun c hc' => ?_
  split
  case isFalse => exact Kept.refl g
  rename_i e'
  obtain ⟨_, _, p, q, y⟩ := g.isApply a
  cases p.one x
  refine sayEqual g (.nat k) y fun d _ ww => ?_
  rw [← hv.2.1 k, show v.value.toNat = w.value.toNat + 1 by have := hw.1; omega, (g.names.successor nz).1]
  exact .natSucc ((hc' e').1.2.2 _ _ (hw.2.1 k' ▸ .nat k') q d (by simp [WS]) ww.2)

theorem isProof_is (wf : EnvWF env) (t f p z : W) : (m.IsProof t f p z).ifReturns fun c => c = true → ∃ a, Ex (table m) nm t a ∧ ∀ d, WS d a → ∃ ta tta u, Infer env .io d a ta ∧ Infer env .io d ta tta ∧ Red env d tta (.sort u) ∧ Level.isEquiv u .zero = true := by
  unfold Compiled.Diesis.Rules.Rules.IsProof
  run g
  split
  case isFalse => exact nofun
  rename_i k
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at k
  split
  case isFalse => exact nofun
  rename_i k'
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at k'
  obtain ⟨a, ta, xa, xt, i⟩ : ∃ a ta, Ex (table m) nm t a ∧ Ex (table m) nm (fact m f).Right ta ∧ ∀ d, WS d a → Infer env .io d a ta := by
    rw [← k.2]
    rcases k.1 with h | h
    · obtain ⟨a, ta, x, y, i⟩ := g.ofTyped true h; exact ⟨a, ta, x, y, fun d w => weaken (i d w)⟩
    · obtain ⟨a, ta, x, y, i⟩ := g.ofTyped false h; exact ⟨a, ta, x, y, i⟩
  obtain ⟨u, xu, j⟩ : ∃ u, Lv (table m) nm (fact m p).Right u ∧ ∀ d, WS d ta → ∃ s, Infer env .io d ta s ∧ Red env d s (.sort u) := by
    rcases k'.1 with h | h
    · obtain ⟨a, u, x, y, i⟩ := g.ofIsType true h; rw [k'.2] at x; cases x.one xt; exact ⟨u, y, fun d w => (i d w).imp fun s h => ⟨weaken h.1, h.2⟩⟩
    · obtain ⟨a, u, x, y, i⟩ := g.ofIsType false h; rw [k'.2] at x; cases x.one xt; exact ⟨u, y, i⟩
  have fine (h : Level.isEquiv u .zero = true) : ∃ a, Ex (table m) nm t a ∧ ∀ d, WS d a → ∃ ta tta u, Infer env .io d a ta ∧ Infer env .io d ta tta ∧ Red env d tta (.sort u) ∧ Level.isEquiv u .zero = true :=
    ⟨a, xa, fun d w => by obtain ⟨s, p, q⟩ := j d ((i d w).scoped wf w); exact ⟨ta, s, u, i d w, p, q, h⟩⟩
  split
  · rename_i z; exact fun _ => fine (by rw [xu.one (.zero z)]; exact equiv_refl _)
  split
  case isFalse => exact nofun
  rename_i q
  simp only [Bool.and_eq_true, decide_eq_true_eq] at q
  split
  case isFalse => exact nofun
  rename_i q'
  simp only [Outcome.value_ifReturns, decide_eq_true_eq]
  intro n
  obtain ⟨u', v, x, y, h⟩ := atMost g z q.1 n
  rw [q.2] at x; cases x.one xu; cases y.one (.zero q')
  exact fine (Level.isEquiv_iff.2 fun φ => Nat.le_antisymm (h φ) (Nat.zero_le _))

theorem equalProofs_kept (wf : EnvWF env) (l a b c r a' b' c' : W) : Keeps nm D env m (m.EqualProofs l a b c r a' b' c') := by
  unfold Compiled.Diesis.Rules.Rules.EqualProofs
  refine bound (isProof_is g wf _ _ _ _) fun c hc => ?_
  split
  case isFalse => exact Kept.refl g
  rename_i e
  refine bound (isProof_is g wf _ _ _ _) fun c hc' => ?_
  split
  case isFalse => exact Kept.refl g
  rename_i e'
  obtain ⟨_, x, i⟩ := hc e
  obtain ⟨_, y, j⟩ := hc' e'
  refine sayEqual g x y fun d w w' => ?_
  obtain ⟨_, _, _, p, q, r, z⟩ := i d w
  obtain ⟨_, _, _, p', q', r', z'⟩ := j d w'
  exact .proofIrrel p q r z p' q' r' z'

theorem equalReduced_kept (wf : EnvWF env) (l a r b s : W) : Keeps nm D env m (m.EqualReduced l a r b s) := by
  unfold Compiled.Diesis.Rules.Rules.EqualReduced
  run g
  split
  case isFalse => exact Kept.refl g
  rename_i kl
  split
  case isFalse => exact Kept.refl g
  rename_i kr
  refine bound (reduced_is g _ _) fun p hp => ?_
  refine bound (reduced_is g _ _) fun q hq => ?_
  refine bound (same_is g _ _ _) fun c hc => ?_
  split
  case isFalse => exact Kept.refl g
  rename_i e
  obtain ⟨p0, q0, h⟩ := (hc e).1
  obtain ⟨_, x, _⟩ := g.isTerm (t := l) (of_decide_eq_true kl)
  obtain ⟨_, y, _⟩ := g.isTerm (t := r) (of_decide_eq_true kr)
  obtain ⟨_, x', i⟩ := hp _ x p0
  obtain ⟨_, y', j⟩ := hq _ y q0
  exact sayEqual g x y fun d w w' => eqRed (i d w) (j d w') (h _ _ x' y' d ((i d w).scoped wf w) ((j d w').scoped wf w'))
end Allegro

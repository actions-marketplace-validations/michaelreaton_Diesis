-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Allegro.Types
open Dotnet ConLeche ConLeche.Rules ConLeche.Expr Depth

/-! The rules for levels: what one is at most, under assumptions about parameters. -/

namespace Allegro
open Compiled.Diesis.Rules (Row Constant)
variable {nm : W → Name} {D : Declares} {env : Env} {m : M} {T : Table}
variable (g : Good nm D env m)

theorem small_int {p : W} (h : ¬(p.slt 4293967296#32 || (1000000#32).slt p) = true) : p.toNat < 2 ^ 26 ∨ 2 ^ 32 - 2 ^ 26 ≤ p.toNat := by
  have := range32 p
  simp only [Bool.or_eq_true, BitVec.slt_eq_decide, decide_eq_true_eq, not_or, show (4293967296#32).toInt = -1000000 from rfl, show (1000000#32).toInt = 1000000 from rfl] at h
  omega

theorem small_range {p : W} (h : ¬(p.slt 4293967296#32 || (1000000#32).slt p) = true) : -1000000 ≤ p.toInt ∧ p.toInt ≤ 1000000 := by
  simp only [Bool.or_eq_true, BitVec.slt_eq_decide, decide_eq_true_eq, not_or, show (4293967296#32).toInt = -1000000 from rfl, show (1000000#32).toInt = 1000000 from rfl] at h
  omega

include g
theorem atMost_kept {l r p s : W} {a b : Level} {hs : List (Bool × Name)} (x : Lv (table m) nm l a) (y : Lv (table m) nm r b) (z : Assumes (table m) nm s hs)
    (h : -1000000 ≤ p.toInt ∧ p.toInt ≤ 1000000 → ∀ φ, Meets φ hs → (a.eval φ : Int) ≤ b.eval φ + p.toInt) : Keeps nm D env m (m.AtMost l r p s) := by
  unfold Compiled.Diesis.Rules.Rules.AtMost
  split
  · exact Kept.refl g
  rename_i few
  obtain ⟨p1, p2⟩ := fact_parts 17#32 p (by decide) (small_int few)
  exact say g _ _ _ _ fun _ => .atMost (by rw [says_of]; exact p1) x y z (by rw [number_of, p2]; exact h (small_range few))

theorem sayAtMost {i l r s : W} {a b : Level} {hs : List (Bool × Name)} (k : i &&& 31#32 = 17#32) (x : Lv (table m) nm l a) (y : Lv (table m) nm r b) (z : Assumes (table m) nm s hs)
    (h : ∀ φ, Meets φ hs → (a.eval φ : Int) ≤ b.eval φ + (i.sshiftRight' 5#32).toInt) : Keeps nm D env m (m.Say i l r s) :=
  say g _ _ _ _ fun _ => .atMost (by rw [says_of]; exact k) x y z (by rw [number_of]; exact h)

theorem zeroIsLeast_kept (z r p s : W) : Keeps nm D env m (m.ZeroIsLeast z r p s) := by
  unfold Compiled.Diesis.Rules.Rules.ZeroIsLeast
  run g
  split
  case isFalse => exact Kept.refl g
  rename_i k
  split
  case isFalse => exact Kept.refl g
  rename_i kr
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at kr
  split
  case isFalse => exact Kept.refl g
  rename_i ks
  obtain ⟨b, y, _⟩ := g.isLevel kr.1
  obtain ⟨hs, zs⟩ := g.isAssumptions (of_decide_eq_true ks)
  refine atMost_kept g (.zero k) y zs fun _ φ _ => ?_
  have := kr.2
  simp only [BitVec.slt_eq_decide, decide_eq_false_iff_not, show (0#32).toInt = 0 from rfl] at this
  simp only [Level.eval]; omega

theorem levelAtMostItself_kept (l p s : W) : Keeps nm D env m (m.LevelAtMostItself l p s) := by
  unfold Compiled.Diesis.Rules.Rules.LevelAtMostItself
  run g
  split
  case isFalse => exact Kept.refl g
  rename_i kr
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at kr
  split
  case isFalse => exact Kept.refl g
  rename_i ks
  obtain ⟨b, y, _⟩ := g.isLevel kr.1
  obtain ⟨hs, zs⟩ := g.isAssumptions (of_decide_eq_true ks)
  refine atMost_kept g y y zs fun _ φ _ => ?_
  have := kr.2
  simp only [BitVec.slt_eq_decide, decide_eq_false_iff_not, show (0#32).toInt = 0 from rfl] at this
  omega

theorem successorAtMost_kept (f s : W) (right : Bool) : Keeps nm D env m (m.SuccessorAtMost f s right) := by
  unfold Compiled.Diesis.Rules.Rules.SuccessorAtMost
  run g
  split
  case isFalse => exact Kept.refl g
  rename_i k
  obtain ⟨a, b, hs, x, y, z, h⟩ := g.ofAtMost k
  generalize number (fact m f) = n at *
  have rn := range32 n
  cases right
  rotate_left
  · simp only [ite_true]
    split
    case isFalse => exact Kept.refl g
    rename_i ks
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ks
    refine atMost_kept g x (.succ ks.1 (ks.2 ▸ y)) z fun few φ w => ?_
    have := h φ w
    have e : (n - 1#32).toInt = n.toInt - 1 := by
      have := BitVec.toNat_sub n 1#32
      rw [show (1#32).toNat = 1 from rfl] at this
      have := range32 (n - 1#32); omega
    simp only [Level.eval]; omega
  · simp only [Bool.false_eq_true, ite_false]
    split
    case isFalse => exact Kept.refl g
    rename_i ks
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ks
    refine atMost_kept g (.succ ks.1 (ks.2 ▸ x)) y z fun few φ w => ?_
    have := h φ w
    have e : (n + 1#32).toInt = n.toInt + 1 := by
      have := BitVec.toNat_add n 1#32
      rw [show (1#32).toNat = 1 from rfl] at this
      have := range32 (n + 1#32); omega
    simp only [Level.eval]; omega

theorem maximumAtMost_kept (f s t : W) : Keeps nm D env m (m.MaximumAtMost f s t) := by
  unfold Compiled.Diesis.Rules.Rules.MaximumAtMost
  run g
  split
  case isFalse => exact Kept.refl g
  rename_i k
  simp only [Bool.and_eq_true, decide_eq_true_eq] at k
  split
  case isFalse => exact Kept.refl g
  rename_i ks
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ks
  obtain ⟨a, b, hs, x, y, z, h⟩ := g.ofAtMost k.1
  obtain ⟨a', b', hs', x', y', z', h'⟩ := g.ofAtMost (f := s) (by unfold says; rw [k.2.1]; exact k.1)
  rw [k.2.2.1] at y'; rw [k.2.2.2] at z'
  cases y.one y'; cases z.one z'
  have n : number (fact m s) = number (fact m f) := by unfold number; rw [k.2.1]
  rw [n] at h'
  rcases ks.1 with q | q
  · refine sayAtMost g k.1 (.max q (ks.2.1 ▸ x) (ks.2.2 ▸ x')) y z fun φ w => ?_
    have := h φ w; have := h' φ w; simp only [number] at *; simp only [Level.eval]; omega
  · refine sayAtMost g k.1 (.imax q (ks.2.1 ▸ x) (ks.2.2 ▸ x')) y z fun φ w => ?_
    have := h φ w; have := h' φ w; simp only [number] at *; simp only [Level.eval]; split <;> omega

theorem isPositive_is (f l s : W) : (m.IsPositive f l s).ifReturns fun c => c = true → ∃ b hs, Lv (table m) nm l b ∧ Assumes (table m) nm s hs ∧ ∀ φ, Meets φ hs → 1 ≤ b.eval φ := by
  unfold Compiled.Diesis.Rules.Rules.IsPositive
  run g
  split
  case isFalse => exact nofun
  rename_i k
  split
  case isFalse => exact nofun
  rename_i n
  simp only [Outcome.value_ifReturns, Bool.and_eq_true, decide_eq_true_eq]
  rintro ⟨kz, rfl, rfl⟩
  obtain ⟨a, b, hs, x, y, z, h⟩ := g.ofAtMost k
  cases x.one (.zero kz)
  refine ⟨b, hs, y, z, fun φ w => ?_⟩
  have := h φ w
  rw [n, show (4294967295#32).toInt = -1 from rfl] at this
  simp only [Level.eval] at this; omega

theorem atMostMaximum_kept (f p t : W) : Keeps nm D env m (m.AtMostMaximum f p t) := by
  unfold Compiled.Diesis.Rules.Rules.AtMostMaximum
  run g
  split
  case isFalse => exact Kept.refl g
  rename_i k
  split
  case isFalse => exact Kept.refl g
  rename_i ks
  simp only [Bool.or_eq_true, decide_eq_true_eq] at ks
  obtain ⟨a, b, hs, x, y, z, h⟩ := g.ofAtMost k
  obtain ⟨u, v, xu, xv, xt⟩ : ∃ u v, Lv (table m) nm (node m t).First u ∧ Lv (table m) nm (node m t).Second v ∧ (kind (node m t) = 18#32 ∧ Lv (table m) nm t (.max u v) ∨ kind (node m t) = 19#32 ∧ Lv (table m) nm t (.imax u v)) := by
    obtain ⟨l, x, _⟩ := g.isLevel (t := t) (by rcases ks with h | h <;> rw [h] <;> decide)
    cases x with
    | max k p q => exact ⟨_, _, p, q, .inl ⟨k, .max k p q⟩⟩
    | imax k p q => exact ⟨_, _, p, q, .inr ⟨k, .imax k p q⟩⟩
    | _ => simp_all
  split
  · rename_i e; rw [← e] at y; cases xv.one y
    rcases xt with ⟨_, xt⟩ | ⟨_, xt⟩ <;> refine sayAtMost g k x xt z fun φ w => ?_ <;> have := h φ w <;> simp only [number] at this <;> simp only [Level.eval]
    · omega
    · split <;> omega
  split
  case isFalse => exact Kept.refl g
  rename_i e; rw [← e] at y; cases xu.one y
  split
  · rename_i ki
    refine bound (isPositive_is g _ _ _) fun c hc => ?_
    split
    case isFalse => exact Kept.refl g
    rename_i e
    obtain ⟨_, _, q, q', pos⟩ := hc e
    cases q.one xv; cases q'.one z
    rcases xt with ⟨k', _⟩ | ⟨_, xt⟩
    · rw [ki] at k'; exact absurd k' (by decide)
    refine sayAtMost g k x xt z fun φ w => ?_
    have := h φ w; have := pos φ w; simp only [number] at *; simp only [Level.eval]; split <;> omega
  · rename_i ki
    rcases xt with ⟨_, xt⟩ | ⟨k', _⟩
    · refine sayAtMost g k x xt z fun φ w => ?_
      have := h φ w; simp only [number] at this; simp only [Level.eval]; omega
    · exact absurd k' ki

theorem ofZero {f : W} (k : (fact m f).Info = 17#32) (z : kind (node m (fact m f).Right) = 16#32) : ∃ a hs, Lv (table m) nm (fact m f).Left a ∧ Assumes (table m) nm (fact m f).Subject hs ∧ ∀ φ, Meets φ hs → a.eval φ = 0 := by
  obtain ⟨a, b, hs, x, y, z', h⟩ := g.ofAtMost (f := f) (by unfold says; rw [k]; decide)
  cases y.one (.zero z)
  refine ⟨a, hs, x, z', fun φ w => ?_⟩
  have := h φ w
  rw [show (number (fact m f)).toInt = 0 by unfold number; rw [k]; decide] at this
  simp only [Level.eval] at this; omega

theorem vanishingMaximum_kept (f r t : W) : Keeps nm D env m (m.VanishingMaximum f r t) := by
  unfold Compiled.Diesis.Rules.Rules.VanishingMaximum
  run g
  split
  case isFalse => exact Kept.refl g
  rename_i i1
  split
  case isFalse => exact Kept.refl g
  rename_i z1
  obtain ⟨a, hs, x, z, h⟩ := ofZero g i1 z1
  split
  case isFalse => exact Kept.refl g
  rename_i kt
  simp only [Bool.and_eq_true, decide_eq_true_eq] at kt
  split
  case isFalse => exact Kept.refl g
  rename_i k
  split
  case isFalse => exact Kept.refl g
  rename_i e
  simp only [Bool.and_eq_true, decide_eq_true_eq] at e
  obtain ⟨o, b, hs', x', y, z', h'⟩ := g.ofAtMost k
  cases x'.one (.zero e.1)
  rw [e.2] at z' ⊢
  cases z'.one z
  obtain ⟨l, xt, _⟩ := g.isLevel (t := t) (by rw [kt.1]; decide)
  cases xt with
  | imax _ p q =>
    simp only [table_node, kt.2] at q
    cases q.one x
    refine sayAtMost g k (.imax kt.1 p (kt.2 ▸ x)) y z fun φ w => ?_
    have := h φ w; have := h' φ w
    simp only [number, Level.eval] at *
    rw [ite_eq_left (h φ w)]; omega
  | _ => simp_all

theorem atMostByZero_kept (f r : W) : Keeps nm D env m (m.AtMostByZero f r) := by
  unfold Compiled.Diesis.Rules.Rules.AtMostByZero
  run g
  split
  case isFalse => exact Kept.refl g
  rename_i i1
  split
  case isFalse => exact Kept.refl g
  rename_i z1
  obtain ⟨a, hs, x, z, h⟩ := ofZero g i1 z1
  split
  case isFalse => exact Kept.refl g
  rename_i k
  split
  case isFalse => exact Kept.refl g
  rename_i e
  simp only [Bool.and_eq_true, decide_eq_true_eq] at e
  obtain ⟨o, b, hs', x', y, z', h'⟩ := g.ofAtMost k
  cases x'.one (.zero e.1)
  rw [e.2] at z' ⊢
  cases z'.one z
  refine sayAtMost g k x y z fun φ w => ?_
  have := h φ w; have := h' φ w
  simp only [number, Level.eval] at *
  omega

theorem eitherWay_kept (f p : W) : Keeps nm D env m (m.EitherWay f p) := by
  unfold Compiled.Diesis.Rules.Rules.EitherWay
  run g
  split
  case isFalse => exact Kept.refl g
  rename_i k
  simp only [Bool.and_eq_true, decide_eq_true_eq] at k
  split
  case isFalse => exact Kept.refl g
  rename_i kz
  split
  case isFalse => exact Kept.refl g
  rename_i kp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at kp
  obtain ⟨a, b, hs, x, y, z, h⟩ := g.ofAtMost k.1
  obtain ⟨a', b', hs', x', y', z', h'⟩ := g.ofAtMost (f := p) (by unfold says; rw [k.2.1]; exact k.1)
  rw [k.2.2.1] at x'; rw [k.2.2.2] at y'
  cases x.one x'; cases y.one y'
  rw [show number (fact m p) = number (fact m f) by unfold number; rw [k.2.1]] at h'
  cases z with
  | zero _ kn z =>
    cases z' with
    | positive _ _ z' =>
      simp only [table_node, ← kp.2.1, ← kp.2.2] at z' h'
      cases z.one z'
      refine sayAtMost g k.1 x y z fun φ w => ?_
      by_cases q : φ (nm (node m (node m (fact m f).Subject).First).First) = 0
      · exact h φ fun e he => by (rcases List.mem_cons.1 he with rfl | he); exact ⟨fun _ => rfl, fun _ => q⟩; exact w e he
      · exact h' φ fun e he => by (rcases List.mem_cons.1 he with rfl | he); exact ⟨fun h => absurd h q, nofun⟩; exact w e he
    | _ => simp_all
  | _ => simp_all

theorem assumed_kept (s n z p : W) : Keeps nm D env m (m.Assumed s n z p) := by
  unfold Compiled.Diesis.Rules.Rules.Assumed
  refine loop_ifReturns (fun x => ∀ hs, Assumes (table m) nm x.2 hs → ∃ hs', Assumes (table m) nm s hs' ∧ ∀ h ∈ hs, h ∈ hs') (fun hs h => ⟨hs, h, fun _ h => h⟩) fun x hx => ?_
  unfold Compiled.Diesis.Rules.Rules.Assumed.loop1
  split
  · change (Outcome.bind (m.Term x.2) _).ifReturns _
    run g
    split
    · rename_i k
      simp only [Bool.or_eq_true, decide_eq_true_eq] at k
      intro hs h
      obtain ⟨_, z⟩ := g.isAssumptions (t := x.2) (.inr k)
      cases z with
      | nil q => simp_all
      | zero k' q z =>
        obtain ⟨hs', y, w⟩ := hx _ (.zero k' q z)
        cases z.one h
        exact ⟨hs', y, fun e he => w e (List.mem_cons_of_mem _ he)⟩
      | positive k' q z =>
        obtain ⟨hs', y, w⟩ := hx _ (.positive k' q z)
        cases z.one h
        exact ⟨hs', y, fun e he => w e (List.mem_cons_of_mem _ he)⟩
    · exact Kept.refl g
  · change (Outcome.bind (m.Term x.2) _).ifReturns _
    run g
    split
    case isFalse => exact Kept.refl g
    rename_i kz
    split
    · rename_i k
      split
      · exact Kept.refl g
      rename_i pos
      obtain ⟨_, z⟩ := g.isAssumptions (t := x.2) (.inr (.inl k))
      cases z with
      | zero k' q z =>
        obtain ⟨hs', y, w⟩ := hx _ (.zero k' q z)
        refine bound (atMost_kept g (.param q) (.zero kz) y fun _ φ h => ?_) fun r hr => hr
        have := (h _ (w _ (List.mem_cons_self))).2 rfl
        simp only [BitVec.slt_eq_decide, decide_eq_true_eq, show (0#32).toInt = 0 from rfl] at pos
        simp only [Level.eval, table_node] at *; omega
      | _ => simp_all
    · split
      case isFalse => exact Kept.refl g
      rename_i k
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at k
      obtain ⟨_, z⟩ := g.isAssumptions (t := x.2) (.inr (.inr k.1))
      cases z with
      | positive k' q z =>
        obtain ⟨hs', y, w⟩ := hx _ (.positive k' q z)
        refine bound (atMost_kept g (.zero kz) (.param q) y fun _ φ h => ?_) fun r hr => hr
        have pp := (h _ (w _ (List.mem_cons_self))).1
        have := k.2
        simp only [BitVec.slt_eq_decide, decide_eq_false_iff_not, show (4294967295#32).toInt = -1 from rfl] at this
        have : φ (nm ((table m).node ((table m).node x.2).First).First) ≠ 0 := fun h => Bool.false_ne_true (pp h)
        simp only [Level.eval, table_node] at *; omega
      | _ => simp_all
end Allegro

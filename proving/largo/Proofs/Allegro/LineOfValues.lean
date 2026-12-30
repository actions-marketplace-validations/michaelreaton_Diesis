-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Allegro.Lines
open Dotnet ConLeche ConLeche.Rules ConLeche.Expr Depth

/-! The method that writes a line of a substitution with values. -/

namespace Allegro
open Compiled.Diesis.Rules (Row Constant)
variable {nm : W → Name} {D : Declares} {env : Env} {m : M}

theorem row_kept (g : Good nm D env m) (t o a b c r : W) : Keeps nm D env m (m.Row t o a b c r) := by
  unfold Compiled.Diesis.Rules.Rules.Row
  split
  case isFalse => exact Kept.refl g
  rename_i h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_false_iff, Bool.not_eq_false'] at h
  obtain ⟨s, pos, lim⟩ := h
  obtain ⟨vs, v⟩ := g.values s
  have so : o.toNat < 2 ^ 24 := by
    have := range32 o
    simp only [BitVec.slt_eq_decide, decide_eq_true_eq, decide_eq_false_iff_not, show (0#32).toInt = 0 from rfl, show (16777216#32).toInt = 16777216 from rfl] at pos lim
    omega
  have up : (o + 1#32).toNat = o.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
  have added := line g s v t o r
  have p0 := fun t r => part_is g v t o r (by omega)
  have p1 := fun t r => part_is g v t (o + 1#32) r (by omega)
  run g
  split
  · rename_i one
    split
    · exact added false nofun
    rename_i h
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h
    refine bound (value_is v _) fun p hp => added _ fun e => ?_
    simp only [decide_eq_true_eq] at e; subst e
    have x := Ex.bvar (nm := nm) (T := table m) one
    have n1 := v.few; have n2 := v.last.length
    have ok := g.ok x
    have b := ok.few
    have lo := ok.loose (loose (node m t)).toNat (Nat.le_refl _)
    simp only [looseBVarsBounded, decide_eq_true_eq] at lo
    simp only [table_node] at *
    rcases hp with rfl | ⟨q, y⟩
    · exact absurd rfl h.2
    have low : o.toNat ≤ (node m t).First.toNat ∧ ((node m t).First - o).toNat = (node m t).First.toNat - o.toNat := by
      rw [BitVec.toNat_sub] at q ⊢; omega
    refine ⟨_, x, ?_⟩
    rw [variable_becomes v.closed _ _ low.1 (by omega)]
    simpa only [low.2] using y
  split
  case isFalse => exact Kept.refl g
  rename_i same
  have terms : 1 ≤ (kind (node m t)).toNat ∧ (kind (node m t)).toNat ≤ 11 → ∃ e x, Ex (table m) nm t e ∧ Ex (table m) nm r x := fun h =>
    have ⟨e, he, _⟩ := g.isTerm h
    have ⟨x, hx, _⟩ := g.isTerm (t := r) (same ▸ h)
    ⟨e, x, he, hx⟩
  split
  · rename_i k
    obtain ⟨e, x, he, hx⟩ := terms (by rw [k]; decide)
    refine bound (p0 _ _) fun _ h1 => ?_
    split
    case isFalse => exact added false nofun
    rename_i e1
    refine bound (p0 _ _) fun _ h2 => added _ fun e2 => ?_
    exact line_app he hx k (same ▸ k) (e1 ▸ h1) (of_decide_eq_true e2 ▸ h2)
  split
  · rename_i k
    simp only [Bool.or_eq_true, decide_eq_true_eq] at k
    obtain ⟨e, x, he, hx⟩ := terms (by rcases k with k | k <;> rw [k] <;> decide)
    refine bound (p0 _ _) fun _ h1 => ?_
    split
    case isFalse => exact added false nofun
    rename_i e1
    refine bound (p1 _ _) fun _ h2 => added _ fun e2 => ?_
    rw [up] at h2
    exact line_binder he hx k same (e1 ▸ h1) (of_decide_eq_true e2 ▸ h2)
  split
  · rename_i k
    obtain ⟨e, x, he, hx⟩ := terms (by rw [k]; decide)
    refine bound (p0 _ _) fun _ h1 => ?_
    split
    case isFalse => exact added false nofun
    rename_i e1
    refine bound (p0 _ _) fun _ h2 => ?_
    split
    case isFalse => exact added false nofun
    rename_i e2
    refine bound (p1 _ _) fun _ h3 => added _ fun e3 => ?_
    rw [up] at h3
    exact line_let he hx k (same ▸ k) (e1 ▸ h1) (e2 ▸ h2) (of_decide_eq_true e3 ▸ h3)
  split
  case isFalse => exact Kept.refl g
  · rename_i k
    obtain ⟨e, x, he, hx⟩ := terms (by rw [k]; decide)
    split
    case isFalse => exact added false nofun
    rename_i e1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at e1
    refine bound (p0 _ _) fun _ h2 => added _ fun e2 => ?_
    exact line_proj he hx k (same ▸ k) e1.1 e1.2 (of_decide_eq_true e2 ▸ h2)
end Allegro

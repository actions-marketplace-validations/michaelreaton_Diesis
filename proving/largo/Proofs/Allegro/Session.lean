-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Allegro.LinesOfLevels
open Dotnet ConLeche ConLeche.Rules ConLeche.Expr Depth

/-! The methods that begin and end a substitution, and the one that writes a line with levels. -/

namespace Allegro
open Compiled.Diesis.Rules (Row Constant)
variable {nm : W → Name} {D : Declares} {env : Env} {m : M} {T : Table}

section
variable {t r : W} {ks : List Name} {us : List Level}
theorem level_one {x y : Thing} (hx : Is T nm t x) (hy : Is T nm r y) (same : kind (T.node t) = kind (T.node r)) (k : kind (T.node t) = 3#32 ∨ kind (T.node t) = 17#32)
    (h1 : LevelPart T nm ks us (T.node t).First (T.node r).First) : ∃ x, Is T nm t x ∧ Is T nm r (x.withLevels ks us) := by
  refine ⟨x, hx, ?_⟩
  rcases k with k | k <;> have k' := same ▸ k
  · cases x with
    | term e => cases y with
      | term e' =>
        simp only [Is] at hx hy
        cases hx with
        | sort q a => cases hy with
          | sort q' a' => simp only [Thing.withLevels, Is, instantiateLevelParams, ← h1.level a' a]; exact .sort q' a'
          | _ => simp_all
        | _ => simp_all
      | level => have := Lv.kinds hy; rw [k'] at this; simp at this
      | levels => rcases Lvs.kinds hy with h | h <;> rw [k'] at h <;> simp at h
    | level => have := Lv.kinds hx; rw [k] at this; simp at this
    | levels => rcases Lvs.kinds hx with h | h <;> rw [k] at h <;> simp at h
  · cases x with
    | level e => cases y with
      | level e' =>
        simp only [Is] at hx hy
        cases hx with
        | succ q a => cases hy with
          | succ q' a' => simp only [Thing.withLevels, Is, Level.subst, ← h1.level a' a]; exact .succ q' a'
          | _ => simp_all
        | _ => simp_all
      | term => have := Ex.kinds hy; rw [k'] at this; simp at this
      | levels => rcases Lvs.kinds hy with h | h <;> rw [k'] at h <;> simp at h
    | term => have := Ex.kinds hx; rw [k] at this; simp at this
    | levels => rcases Lvs.kinds hx with h | h <;> rw [k] at h <;> simp at h

theorem level_const {e x : Expr} (hx : Ex T nm t e) (hy : Ex T nm r x) (k : kind (T.node t) = 4#32) (k' : kind (T.node r) = 4#32) (h1 : (T.node r).First = (T.node t).First)
    (h2 : LevelPart T nm ks us (T.node t).Second (T.node r).Second) : ∃ x, Is T nm t x ∧ Is T nm r (x.withLevels ks us) := by
  refine ⟨.term e, hx, ?_⟩
  cases hx with
  | const q a => cases hy with
    | const q' a' => simp only [Thing.withLevels, Is, instantiateLevelParams, ← h2.levels a' a, ← h1]; exact .const q' a'
    | _ => simp_all
  | _ => simp_all

theorem level_let {e x : Expr} (hx : Ex T nm t e) (hy : Ex T nm r x) (k : kind (T.node t) = 8#32) (k' : kind (T.node r) = 8#32) (h1 : LevelPart T nm ks us (T.node t).First (T.node r).First)
    (h2 : LevelPart T nm ks us (T.node t).Second (T.node r).Second) (h3 : LevelPart T nm ks us (T.node t).Third (T.node r).Third) : ∃ x, Is T nm t x ∧ Is T nm r (x.withLevels ks us) := by
  refine ⟨.term e, hx, ?_⟩
  cases hx with
  | letE q a b c => cases hy with
    | letE q' a' b' c' => simp only [Thing.withLevels, Is, instantiateLevelParams, ← h1.term a' a, ← h2.term b' b, ← h3.term c' c]; exact .letE q' a' b' c'
    | _ => simp_all
  | _ => simp_all

theorem level_proj {e x : Expr} (hx : Ex T nm t e) (hy : Ex T nm r x) (k : kind (T.node t) = 11#32) (k' : kind (T.node r) = 11#32) (h1 : (T.node r).First = (T.node t).First) (h2 : (T.node r).Second = (T.node t).Second)
    (h3 : LevelPart T nm ks us (T.node t).Third (T.node r).Third) : ∃ x, Is T nm t x ∧ Is T nm r (x.withLevels ks us) := by
  refine ⟨.term e, hx, ?_⟩
  cases hx with
  | proj q a => cases hy with
    | proj q' a' => simp only [Thing.withLevels, Is, instantiateLevelParams, ← h3.term a' a, ← h1, ← h2]; exact .proj q' a'
    | _ => simp_all
  | _ => simp_all
end

theorem two_parts (k : W) (s : k.toNat < 32) (h : ¬((2#32).ult (k - 5#32) && ((1#32).ult (k - 18#32) && !decide (k = 22#32))) = true) :
    k = 5#32 ∨ k = 6#32 ∨ k = 7#32 ∨ k = 18#32 ∨ k = 19#32 ∨ k = 22#32 := by
  have all : ∀ n : Fin 32, ¬((2#32).ult (BitVec.ofNat 32 n.val - 5#32) && ((1#32).ult (BitVec.ofNat 32 n.val - 18#32) && !decide (BitVec.ofNat 32 n.val = 22#32))) = true →
      BitVec.ofNat 32 n.val = 5#32 ∨ BitVec.ofNat 32 n.val = 6#32 ∨ BitVec.ofNat 32 n.val = 7#32 ∨ BitVec.ofNat 32 n.val = 18#32 ∨ BitVec.ofNat 32 n.val = 19#32 ∨ BitVec.ofNat 32 n.val = 22#32 := by decide
  have e : BitVec.ofNat 32 k.toNat = k := by simp
  have := all ⟨k.toNat, s⟩
  simp only [e] at this
  exact this h

theorem Good.isThing (g : Good nm D env m) {t : W} (h : 1 ≤ (kind (node m t)).toNat ∧ (kind (node m t)).toNat ≤ 11 ∨ 16 ≤ (kind (node m t)).toNat ∧ (kind (node m t)).toNat ≤ 20 ∨ kind (node m t) = 22#32) : ∃ x, Is (table m) nm t x := by
  rcases h with h | h | h
  · obtain ⟨e, x, _⟩ := g.isTerm h; exact ⟨.term e, x⟩
  · obtain ⟨e, x, _⟩ := g.isLevel h; exact ⟨.level e, x⟩
  · obtain ⟨e, x, _⟩ := g.isLevels (.inr h); exact ⟨.levels e, x⟩

/-- The line is written if it was found right. -/
theorem levelLine (g : Good nm D env m) {ks : List Name} {us : List Level} (s : m._session = 2#32) (v : WithLevels nm D m ks us) (t r : W) (b : Bool)
    (ok : b = true → ∃ x, Is (table m) nm t x ∧ Is (table m) nm r (x.withLevels ks us)) :
    Keeps nm D env m (if b then m.AddRow t 0#32 r else .value (0#32, m)) := by
  split
  · rename_i h
    refine addRow g t _ r ⟨fun s' => by rw [s] at s'; exact absurd s' (by decide), fun _ us' l => ?_⟩
    rw [l.one v.levels, table_node, ← v.names]; exact ok h
  · exact Kept.refl g

theorem levelRow_kept (g : Good nm D env m) (t a b c r : W) : Keeps nm D env m (m.LevelRow t a b c r) := by
  unfold Compiled.Diesis.Rules.Rules.LevelRow
  split
  case isFalse => exact Kept.refl g
  rename_i s
  obtain ⟨ks, us, v⟩ := g.levels s
  have added := levelLine g s v t r
  have part := fun t r => levelPart_is g v t r
  run g
  split
  case isFalse => exact Kept.refl g
  rename_i same
  have terms : 1 ≤ (kind (node m t)).toNat ∧ (kind (node m t)).toNat ≤ 11 → ∃ e x, Ex (table m) nm t e ∧ Ex (table m) nm r x := fun h =>
    have ⟨e, he, _⟩ := g.isTerm h
    have ⟨x, hx, _⟩ := g.isTerm (t := r) (same ▸ h)
    ⟨e, x, he, hx⟩
  split
  · split
    · rename_i k
      simp only [Bool.or_eq_true, decide_eq_true_eq] at k
      obtain ⟨x, hx⟩ := g.isThing (t := t) (by rcases k with k | k <;> rw [k] <;> decide)
      obtain ⟨y, hy⟩ := g.isThing (t := r) (by rw [← same]; rcases k with k | k <;> rw [k] <;> decide)
      refine bound (part _ _) fun _ h1 => added _ fun e1 => ?_
      exact level_one hx hy same k (of_decide_eq_true e1 ▸ h1)
    split
    · rename_i k
      obtain ⟨e, x, he, hx⟩ := terms (by rw [k]; decide)
      split
      case isFalse => exact added false nofun
      rename_i e1
      refine bound (part _ _) fun _ h2 => added _ fun e2 => ?_
      exact level_const he hx k (same ▸ k) (of_decide_eq_true e1) (of_decide_eq_true e2 ▸ h2)
    split
    · rename_i k
      obtain ⟨e, x, he, hx⟩ := terms (by rw [k]; decide)
      refine bound (part _ _) fun _ h1 => ?_
      split
      case isFalse => exact added false nofun
      rename_i e1
      refine bound (part _ _) fun _ h2 => ?_
      split
      case isFalse => exact added false nofun
      rename_i e2
      refine bound (part _ _) fun _ h3 => added _ fun e3 => ?_
      exact level_let he hx k (same ▸ k) (e1 ▸ h1) (e2 ▸ h2) (of_decide_eq_true e3 ▸ h3)
    split
    case isFalse => exact Kept.refl g
    · rename_i k
      obtain ⟨e, x, he, hx⟩ := terms (by rw [k]; decide)
      split
      case isFalse => exact added false nofun
      rename_i e1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at e1
      refine bound (part _ _) fun _ h2 => added _ fun e2 => ?_
      exact level_proj he hx k (same ▸ k) e1.1 e1.2 (of_decide_eq_true e2 ▸ h2)
  · rename_i k
    have k := two_parts _ (kind_small _) k
    obtain ⟨x, hx⟩ := g.isThing (t := t) (by rcases k with k | k | k | k | k | k <;> rw [k] <;> decide)
    obtain ⟨y, hy⟩ := g.isThing (t := r) (by rw [← same]; rcases k with k | k | k | k | k | k <;> rw [k] <;> decide)
    refine bound (part _ _) fun _ h1 => ?_
    split
    case isFalse => exact added false nofun
    rename_i e1
    refine bound (part _ _) fun _ h2 => added _ fun e2 => ?_
    exact level_two hx hy same k (e1 ▸ h1) (of_decide_eq_true e2 ▸ h2)
end Allegro

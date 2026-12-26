-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Steps
namespace Calendar

def bump (s : Nat) : Nat := if s < 306 then 0 else 1
def month (s : Nat) : Nat := if s < 306 then mon s else mon s - 12
def early (m : Nat) : Nat := if m = 2 then 28 else if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30 else 31

/-- The twelve months, day by day, without 29 February. -/
theorem inside : ∀ s < 364,
    (dom s < early (month s) ∧ month (s + 1) = month s ∧ dom (s + 1) = dom s + 1 ∧ bump (s + 1) = bump s) ∨
    (dom s = early (month s) ∧ month s < 12 ∧ month s ≠ 2 ∧ month (s + 1) = month s + 1 ∧ dom (s + 1) = 1 ∧ bump (s + 1) = bump s) ∨
    (dom s = 31 ∧ month s = 12 ∧ month (s + 1) = 1 ∧ dom (s + 1) = 1 ∧ bump s = 0 ∧ bump (s + 1) = 1) := by
  decide +kernel

/-- The date by the short way. -/
def quick (n : Nat) : Date := ⟨100 * c n + q n + bump (s n), month (s n), dom (s n)⟩

theorem early_le (y m : Nat) : early m ≤ daysIn y m := by
  unfold early daysIn; split <;> (try split) <;> omega

theorem early_eq (y m : Nat) (h : m ≠ 2) : daysIn y m = early m := by
  unfold early daysIn; simp [h]

instance (c q : Nat) : Decidable (long c q) := by unfold long; infer_instance

theorem february (c q : Nat) (h : q ≤ 99) : daysIn (100 * c + q + 1) 2 = if long c q then 29 else 28 := by
  unfold daysIn long
  simp only [ite_true]
  congr 1
  apply propext
  omega

theorem quick_next (n : Nat) : quick (n + 1) = (quick n).next := by
  have r := ranges n
  have f := february (c n) (q n) r.1
  have a364 : bump 364 = 1 ∧ month 364 = 2 ∧ dom 364 = 28 ∧ bump 365 = 1 ∧ month 365 = 2 ∧ dom 365 = 29 ∧
    bump 0 = 0 ∧ month 0 = 3 ∧ dom 0 = 1 := by decide
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := a364
  rcases step n with ⟨hs, hq, hc, h | ⟨h, l⟩⟩ | ⟨hs, hy, ⟨h, l⟩ | ⟨h, l⟩⟩
  · have e := early_le (100 * c n + q n + bump (s n)) (month (s n))
    unfold quick Date.next
    rw [hs, hq, hc]
    rcases inside (s n) h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6⟩
    · simp only [h2, h3, h4]
      rw [ite_eq_left (Nat.lt_of_lt_of_le h1 e)]
    · simp only [h4, h5, h6]
      rw [early_eq _ _ h3, ite_eq_right (by omega), ite_eq_left h2]
    · simp only [h1, h2, h3, h4, h5, h6]
      rfl
  · unfold quick Date.next
    simp only [hs, hq, hc, h, a1, a2, a3, a4, a5, a6, f, ite_eq_left l]
    rfl
  · unfold quick Date.next
    simp only [hs, hy, h, a4, a5, a6, a7, a8, a9, f, ite_eq_left l]
    rfl
  · unfold quick Date.next
    simp only [hs, hy, h, a1, a2, a3, a7, a8, a9, f, ite_eq_right l]
    rfl

theorem quick_right (n : Nat) : quick n = dateAfter n := by
  induction n with
  | zero => decide +kernel
  | succ n h => rw [quick_next, h]; rfl

end Calendar

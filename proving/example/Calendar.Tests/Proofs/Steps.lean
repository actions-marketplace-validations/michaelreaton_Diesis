-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Rule
namespace Calendar

/-! Years are counted from March here, so that the leap day is the last day. `c` is the century, `q` the year in it, `s` the day in the year. -/
def c (n : Nat) : Nat := (4 * n + 1227) / 146097
def w (n : Nat) : Nat := (4 * n + 1227) % 146097 / 4
def q (n : Nat) : Nat := (4 * w n + 3) / 1461
def s (n : Nat) : Nat := (4 * w n + 3) % 1461 / 4
def mon (s : Nat) : Nat := (2141 * s + 197913) / 65536
def dom (s : Nat) : Nat := (2141 * s + 197913) % 65536 / 2141 + 1

def long (c q : Nat) : Prop := (q + 1) % 4 = 0 ∧ (q ≠ 99 ∨ c % 4 = 3)

theorem w_lt (n : Nat) : w n ≤ 36524 := by unfold w; omega

theorem ranges (n : Nat) : q n ≤ 99 ∧ s n ≤ 365 := by
  have := w_lt n
  unfold q s; omega

theorem four_later (x m : Nat) (h : 4 < m) :
    (x % m + 4 < m ∧ (x + 4) % m = x % m + 4 ∧ (x + 4) / m = x / m) ∨
    (m ≤ x % m + 4 ∧ (x + 4) % m + m = x % m + 4 ∧ (x + 4) / m = x / m + 1) := by
  have a := Nat.div_add_mod x m
  have b := Nat.mod_lt x (Nat.lt_trans (by decide : 0 < 4) h)
  by_cases k : x % m + 4 < m
  · refine .inl ⟨k, ?_⟩
    have e : x + 4 = (x % m + 4) + m * (x / m) := by omega
    rw [e, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by omega), Nat.mod_eq_of_lt k, Nat.div_eq_of_lt k]
    omega
  · refine .inr ⟨by omega, ?_⟩
    have e : x + 4 = (x % m + 4 - m) + m * (x / m + 1) := by rw [Nat.mul_add]; omega
    rw [e, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by omega), Nat.mod_eq_of_lt (a := x % m + 4 - m) (by omega), Nat.div_eq_of_lt (a := x % m + 4 - m) (by omega)]
    omega

/-- The next day in a century. -/
theorem century (n : Nat) :
    (w (n + 1) = w n + 1 ∧ c (n + 1) = c n ∧ (w n < 36523 ∨ w n = 36523 ∧ c n % 4 = 3)) ∨
    (w (n + 1) = 0 ∧ c (n + 1) = c n + 1 ∧ (w n = 36524 ∧ c n % 4 = 3 ∨ w n = 36523 ∧ c n % 4 ≠ 3)) := by
  have a := four_later (4 * n + 1227) 146097 (by decide)
  have b := Nat.div_add_mod (4 * n + 1227) 146097
  have d := Nat.mod_lt (4 * n + 1227) (by decide : 146097 > 0)
  have e : 4 * (n + 1) + 1227 = 4 * n + 1227 + 4 := by omega
  unfold w c
  rw [e]
  generalize (4 * n + 1227 + 4) % 146097 = r' at *
  generalize (4 * n + 1227 + 4) / 146097 = k' at *
  generalize (4 * n + 1227) % 146097 = r at *
  generalize (4 * n + 1227) / 146097 = k at *
  have m : (k + r) % 4 = 3 := by omega
  clear b e
  rcases a with ⟨a, h, i⟩ | ⟨a, h, i⟩ <;> subst i <;> omega

/-- The next day in a century, by years that begin in March. -/
theorem year (u : Nat) :
    ((4 * (u + 1) + 3) % 1461 / 4 = (4 * u + 3) % 1461 / 4 + 1 ∧ (4 * (u + 1) + 3) / 1461 = (4 * u + 3) / 1461 ∧
      ((4 * u + 3) % 1461 / 4 < 364 ∨ (4 * u + 3) % 1461 / 4 = 364 ∧ ((4 * u + 3) / 1461 + 1) % 4 = 0)) ∨
    ((4 * (u + 1) + 3) % 1461 / 4 = 0 ∧ (4 * (u + 1) + 3) / 1461 = (4 * u + 3) / 1461 + 1 ∧
      ((4 * u + 3) % 1461 / 4 = 365 ∧ ((4 * u + 3) / 1461 + 1) % 4 = 0 ∨ (4 * u + 3) % 1461 / 4 = 364 ∧ ((4 * u + 3) / 1461 + 1) % 4 ≠ 0)) := by
  have a := four_later (4 * u + 3) 1461 (by decide)
  have b := Nat.div_add_mod (4 * u + 3) 1461
  have d := Nat.mod_lt (4 * u + 3) (by decide : 1461 > 0)
  have e : 4 * (u + 1) + 3 = 4 * u + 3 + 4 := by omega
  rw [e]
  generalize (4 * u + 3 + 4) % 1461 = r' at *
  generalize (4 * u + 3 + 4) / 1461 = k' at *
  generalize (4 * u + 3) % 1461 = r at *
  generalize (4 * u + 3) / 1461 = k at *
  have m : (k + r) % 4 = 3 := by omega
  clear b e
  rcases a with ⟨a, h, i⟩ | ⟨a, h, i⟩ <;> subst i <;> omega

/-- The next day in years that begin in March. -/
theorem step (n : Nat) :
    (s (n + 1) = s n + 1 ∧ q (n + 1) = q n ∧ c (n + 1) = c n ∧ (s n < 364 ∨ s n = 364 ∧ long (c n) (q n))) ∨
    (s (n + 1) = 0 ∧ 100 * c (n + 1) + q (n + 1) = 100 * c n + q n + 1 ∧ (s n = 365 ∧ long (c n) (q n) ∨ s n = 364 ∧ ¬ long (c n) (q n))) := by
  have b := century n
  have y := year (w n)
  have z := Nat.div_add_mod (4 * w n + 3) 1461
  unfold long s q
  rcases b with ⟨b, h, k⟩ | ⟨b, h, k⟩
  · rw [b, h]
    generalize (4 * (w n + 1) + 3) % 1461 = r' at *
    generalize (4 * (w n + 1) + 3) / 1461 = k' at *
    generalize (4 * w n + 3) % 1461 = r at *
    generalize (4 * w n + 3) / 1461 = k at *
    omega
  · rw [b, h]
    rcases k with ⟨k, l⟩ | ⟨k, l⟩ <;> rw [k] <;> omega

end Calendar

-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Steps
namespace Calendar

/-- The days before the year that many years after the year 1. -/
def before (y : Nat) : Nat := 365 * y + y / 4 - y / 100 + y / 400

theorem before_step (y : Nat) : before y + 365 ≤ before (y + 1) := by unfold before; omega

theorem before_mono (a k : Nat) : before a ≤ before (a + k) := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k h => have := before_step (a + k); rw [← Nat.add_assoc]; omega

theorem before_unique (a b n : Nat) (h1 : before a ≤ n) (h2 : n < before (a + 1)) (h3 : before b ≤ n) (h4 : n < before (b + 1)) : a = b := by
  rcases Nat.lt_trichotomy a b with h | h | h
  · have := before_mono (a + 1) (b - (a + 1)); rw [show a + 1 + (b - (a + 1)) = b by omega] at this; omega
  · exact h
  · have := before_mono (b + 1) (a - (b + 1)); rw [show b + 1 + (a - (b + 1)) = a by omega] at this; omega

theorem before_split (c q : Nat) (h : q ≤ 99) : before (100 * c + q) = 36524 * c + c / 4 + 365 * q + q / 4 := by
  unfold before
  have a : (100 * c + q) / 100 = c := by omega
  have b : (100 * c + q) / 400 = c / 4 := by omega
  have d : (100 * c + q) / 4 = 25 * c + q / 4 := by omega
  rw [a, b, d]; omega

theorem century_split (m : Nat) :
    let c := (4 * m + 3) / 146097; let w := (4 * m + 3) % 146097 / 4
    m = 36524 * c + c / 4 + w ∧ (w ≤ 36523 ∨ w = 36524 ∧ c % 4 = 3) := by
  intro c w
  have b := Nat.div_add_mod (4 * m + 3) 146097
  have d := Nat.mod_lt (4 * m + 3) (by decide : 146097 > 0)
  show m = 36524 * ((4 * m + 3) / 146097) + ((4 * m + 3) / 146097) / 4 + (4 * m + 3) % 146097 / 4 ∧ ((4 * m + 3) % 146097 / 4 ≤ 36523 ∨ (4 * m + 3) % 146097 / 4 = 36524 ∧ ((4 * m + 3) / 146097) % 4 = 3)
  generalize (4 * m + 3) % 146097 = r at *
  generalize (4 * m + 3) / 146097 = k at *
  have e : (k + r) % 4 = 3 := by omega
  omega

theorem year_split (w : Nat) :
    let q := (4 * w + 3) / 1461; let s := (4 * w + 3) % 1461 / 4
    w = 365 * q + q / 4 + s ∧ (s ≤ 364 ∨ s = 365 ∧ q % 4 = 3) := by
  intro q s
  have b := Nat.div_add_mod (4 * w + 3) 1461
  have d := Nat.mod_lt (4 * w + 3) (by decide : 1461 > 0)
  show w = 365 * ((4 * w + 3) / 1461) + ((4 * w + 3) / 1461) / 4 + (4 * w + 3) % 1461 / 4 ∧ ((4 * w + 3) % 1461 / 4 ≤ 364 ∨ (4 * w + 3) % 1461 / 4 = 365 ∧ ((4 * w + 3) / 1461) % 4 = 3)
  generalize (4 * w + 3) % 1461 = r at *
  generalize (4 * w + 3) / 1461 = k at *
  have e : (k + r) % 4 = 3 := by omega
  omega

/-- Century and year of a day, both counted from 0, lie around it. -/
theorem around (m c q s w : Nat) (h1 : m = 36524 * c + c / 4 + w) (h2 : w ≤ 36523 ∨ w = 36524 ∧ c % 4 = 3)
    (h3 : w = 365 * q + q / 4 + s) (h4 : s ≤ 364 ∨ s = 365 ∧ q % 4 = 3) :
    q ≤ 99 ∧ m = before (100 * c + q) + s ∧ m < before (100 * c + q + 1) := by
  have a : q ≤ 99 := by omega
  refine ⟨a, by rw [before_split c q a]; omega, ?_⟩
  by_cases h : q = 99
  · subst h
    rw [show 100 * c + 99 + 1 = 100 * (c + 1) + 0 by omega, before_split (c + 1) 0 (by omega)]; omega
  · rw [show 100 * c + q + 1 = 100 * c + (q + 1) by omega, before_split c (q + 1) (by omega)]; omega

/-- The year by the way that begins in January is the year by the way that begins in March. -/
theorem two_ways (n : Nat) :
    100 * ((4 * n + 3) / 146097) + (4 * ((4 * n + 3) % 146097 / 4) + 3) / 1461 + 1 = 100 * c n + q n + (if s n < 306 then 0 else 1) := by
  have a := century_split n
  have b := year_split ((4 * n + 3) % 146097 / 4)
  have d := century_split (n + 306)
  have e := year_split (w n)
  rw [show 4 * (n + 306) + 3 = 4 * n + 1227 by omega] at d
  obtain ⟨_, f1, f2⟩ := around _ _ _ _ _ a.1 a.2 b.1 b.2
  obtain ⟨_, g1, g2⟩ := around _ _ _ _ _ d.1 d.2 e.1 e.2
  change n + 306 = before (100 * c n + q n) + s n at g1
  change n + 306 < before (100 * c n + q n + 1) at g2
  generalize 100 * ((4 * n + 3) / 146097) + (4 * ((4 * n + 3) % 146097 / 4) + 3) / 1461 = B at *
  generalize 100 * c n + q n = A at *
  have r := (ranges n).2
  split
  · cases A with
    | zero => unfold before at g1; omega
    | succ A =>
      have h := before_step A
      have := before_unique B A n (by omega) (by omega) (by omega) (by omega)
      omega
  · have h := before_step A
    have := before_unique B A n (by omega) (by omega) (by omega) (by omega)
    omega

end Calendar

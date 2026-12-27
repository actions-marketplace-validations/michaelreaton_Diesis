-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Dotnet

/-!
What is known of rounding a `decimal`. Nothing here is part of a statement: the kernel checks what a proof uses of it.
-/

namespace Dotnet.Decimal

theorem digits_lt (a : Decimal) : a.digits < 2 ^ 96 := Nat.mod_lt _ (by decide)
theorem scale_lt (a : Decimal) : a.scale < 256 := Nat.mod_lt _ (by decide)

theorem toNat_make (n : Bool) (d s : Nat) (hd : d < 2 ^ 96) (hs : s < 256) :
    (make n d s).bits.toNat = (if n then 2 ^ 127 else 0) + s * 2 ^ 112 + d := by
  cases n <;> simp only [make, of, negative, BitVec.toNat_ofNat, Bool.false_eq_true, ite_true, ite_false] <;> omega

@[simp] theorem digits_make (n : Bool) (d s : Nat) (hd : d < 2 ^ 96) (hs : s < 256) : (make n d s).digits = d := by
  rw [digits, toNat_make n d s hd hs]; cases n <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> omega

@[simp] theorem scale_make (n : Bool) (d s : Nat) (hd : d < 2 ^ 96) (hs : s < 256) : (make n d s).scale = s := by
  rw [scale, toNat_make n d s hd hs]; cases n <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> omega

@[simp] theorem isNegative_make (n : Bool) (d s : Nat) (hd : d < 2 ^ 96) (hs : s < 256) : (make n d s).isNegative = n := by
  rw [isNegative, toNat_make n d s hd hs]; cases n <;> simp only [Bool.false_eq_true, ite_true, ite_false, decide_eq_true_eq, decide_eq_false_iff_not] <;> omega

theorem units_le (mode : Nat) (n : Bool) (d unit : Nat) : units mode n d unit ≤ d / unit + 1 := by
  unfold units; split <;> omega

/-- What is cut off leaves room for one unit more. -/
theorem units_lt (mode : Nat) (n : Bool) (d k : Nat) (hd : d < 2 ^ 96) (hk : 0 < k) : units mode n d (10 ^ k) < 2 ^ 96 := by
  have := units_le mode n d (10 ^ k)
  have ten : 10 ≤ 10 ^ k := by simpa using Nat.pow_le_pow_right (show 0 < 10 by decide) hk
  have : d / 10 ^ k ≤ d / 10 := Nat.div_le_div_left ten (by decide)
  omega

theorem scale_cut (a : Decimal) (places mode : Nat) : (cut a places mode).scale ≤ places := by
  unfold cut
  split
  · assumption
  · have := scale_lt a
    rw [scale_make _ _ _ (units_lt _ _ _ _ (digits_lt a) (by omega)) (by omega)]
    exact Nat.le_refl _

/-- What has been rounded stays as it is when it is rounded again to as many places or more, in any mode. -/
@[simp] theorem cut_cut (a : Decimal) (places mode : Nat) (again : Nat) : cut (cut a places mode) places again = cut a places mode := by
  rw [cut, ite_eq_left (scale_cut a places mode)]

theorem cut_cut_of_le (a : Decimal) (places more mode again : Nat) (h : places ≤ more) : cut (cut a places mode) more again = cut a places mode := by
  rw [cut, ite_eq_left (Nat.le_trans (scale_cut a places mode) h)]

/-- With a number of places and a mode that there are, rounding never fails. -/
theorem roundWith_value (a : Decimal) (places mode : BitVec 32) (hp : places.toNat ≤ 28) (hm : mode.toNat ≤ 4) :
    roundWith a places mode = .value (cut a places.toNat mode.toNat) := by
  rw [roundWith, ite_eq_right (by omega), ite_eq_right (by omega)]

theorem roundTo_value (a : Decimal) (places : BitVec 32) (hp : places.toNat ≤ 28) : roundTo a places = .value (cut a places.toNat 0) :=
  roundWith_value a places 0#32 hp (by decide)

@[simp] theorem eq_self (a : Decimal) : eq a a = true := by simp [eq]
@[simp] theorem lt_self (a : Decimal) : lt a a = false := by simp [lt, Int.lt_irrefl]

/-- How far the units are from what was rounded: at most half of one in the two modes that take the nearest. -/
theorem units_near (mode : Nat) (n : Bool) (d unit : Nat) (hu : 0 < unit) (hm : mode ≤ 1) :
    2 * ((units mode n d unit : Int) * unit - d).natAbs ≤ unit := by
  have split_ := Nat.div_add_mod d unit
  have small := Nat.mod_lt d hu
  have : ((d / unit : Nat) : Int) * unit = unit * (d / unit : Nat) := Int.mul_comm _ _
  unfold units goesUp
  generalize d / unit = q at *
  generalize d % unit = r at *
  have whole : (unit : Int) * q = ((unit * q : Nat) : Int) := by simp
  generalize unit * q = m at *
  rcases (by omega : mode = 0 ∨ mode = 1) with rfl | rfl <;> simp only [ite_true, ite_false, Nat.one_ne_zero, decide_eq_true_eq] <;> split <;>
    simp only [Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul, Nat.add_zero] <;> omega

/-- Less than one in every mode. -/
theorem units_within (mode : Nat) (n : Bool) (d unit : Nat) (hu : 0 < unit) :
    ((units mode n d unit : Int) * unit - d).natAbs < unit := by
  have split_ := Nat.div_add_mod d unit
  have small := Nat.mod_lt d hu
  have : ((d / unit : Nat) : Int) * unit = unit * (d / unit : Nat) := Int.mul_comm _ _
  unfold units
  have some : goesUp mode n (d / unit) (d % unit) unit = true → 0 < d % unit := by
    unfold goesUp
    repeat' split
    all_goals simp
    all_goals omega
  generalize goesUp mode n (d / unit) (d % unit) unit = up at *
  generalize d / unit = q at *
  generalize d % unit = r at *
  have whole : (unit : Int) * q = ((unit * q : Nat) : Int) := by simp
  generalize unit * q = m at *
  cases up <;> simp only [Bool.false_eq_true, ite_true, ite_false, Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul, Nat.add_zero, true_implies, false_implies] at * <;> omega

/-- The difference of a rounded number and the number itself has no rounding of its own. -/
theorem sum_cut (a : Decimal) (places mode : Nat) (h : ¬a.scale ≤ places) :
    (sum (cut a places mode) (neg a)).natAbs = ((units mode a.isNegative a.digits (10 ^ (a.scale - places)) : Int) * (10 ^ (a.scale - places) : Nat) - a.digits).natAbs
      ∧ max (cut a places mode).scale (neg a).scale = a.scale := by
  have hs := scale_lt a
  have hd := digits_lt a
  have hu := units_lt mode a.isNegative a.digits (a.scale - places) hd (by omega)
  have sizes : max places a.scale = a.scale := by omega
  simp only [sum, cut, ite_eq_right h, neg, signed, digits_make _ _ _ hu (show places < 256 by omega), scale_make _ _ _ hu (show places < 256 by omega),
    isNegative_make _ _ _ hu (show places < 256 by omega), digits_make _ _ _ hd hs, scale_make _ _ _ hd hs, isNegative_make _ _ _ hd hs, sizes, Nat.sub_self, Int.pow_zero, Int.mul_one, and_true]
  have power : ((10 : Int) ^ (a.scale - places)) = ((10 ^ (a.scale - places) : Nat) : Int) := by simp
  rw [power]
  generalize (units mode a.isNegative a.digits (10 ^ (a.scale - places)) : Int) = u
  generalize ((10 ^ (a.scale - places) : Nat) : Int) = p
  cases a.isNegative <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, Int.neg_mul] <;> omega

/-- A number that has room keeps all its digits. -/
theorem fit_all (n : Bool) (d s left : Nat) (h : d < 2 ^ 96) : fit n d s 0 left = .value (make n d s) := by
  have same : units 0 n d (10 ^ 0) = d := by simp [units, goesUp, Nat.mod_one]
  cases left <;> simp only [fit, same, ite_eq_left h, Nat.sub_zero]

/-- The three modes that never leave more than what was there: a difference has at most as many digits as the number. -/
theorem units_room (mode : Nat) (n : Bool) (d unit : Nat) (hd : d < 2 ^ 96) (hu : 0 < unit) (hm : mode ≤ 2) :
    ((units mode n d unit : Int) * unit - d).natAbs < 2 ^ 96 := by
  by_cases small : unit ≤ d
  · have := units_within mode n d unit hu
    omega
  · have none : d / unit = 0 := Nat.div_eq_of_lt (by omega)
    have all : d % unit = d := Nat.mod_eq_of_lt (by omega)
    unfold units goesUp
    rw [none, all]
    rcases (by omega : mode = 0 ∨ mode = 1 ∨ mode = 2) with rfl | rfl | rfl <;>
      simp only [ite_true, ite_false, Nat.one_ne_zero, Nat.reduceEqDiff, decide_eq_true_eq, Bool.false_eq_true] <;> (try split) <;> simp <;> omega

/-- What rounding adds to a number, or takes away. -/
def added (a : Decimal) (places mode : Nat) : Decimal :=
  make (sumIsNegative (cut a places mode) (neg a)) (sum (cut a places mode) (neg a)).natAbs a.scale

/-- The same, seen from the number. -/
def missing (a : Decimal) (places mode : Nat) : Decimal :=
  make (sumIsNegative a (neg (cut a places mode))) (sum (cut a places mode) (neg a)).natAbs a.scale

theorem scale_neg (a : Decimal) : (neg a).scale = a.scale := scale_make _ _ _ (digits_lt a) (scale_lt a)
theorem signed_neg (a : Decimal) : (neg a).signed = -a.signed := by
  simp only [signed, neg, digits_make _ _ _ (digits_lt a) (scale_lt a), isNegative_make _ _ _ (digits_lt a) (scale_lt a)]
  cases a.isNegative <;> simp

theorem sum_turned (a b : Decimal) : (sum a (neg b)).natAbs = (sum b (neg a)).natAbs := by
  simp only [sum, scale_neg, signed_neg, Nat.max_comm a.scale b.scale, Int.neg_mul]
  omega

theorem sum_self (a : Decimal) : sum a (neg a) = 0 := by
  simp only [sum, scale_neg, signed_neg, Int.neg_mul]
  omega

/-- What is left has few digits, and is at most half a unit when the nearest is taken, else less than one. -/
theorem sum_cut_small (a : Decimal) (places mode : Nat) (hm : mode ≤ 2) :
    max (cut a places mode).scale a.scale = a.scale ∧ (sum (cut a places mode) (neg a)).natAbs < 2 ^ 96
      ∧ (mode ≤ 1 → 2 * (sum (cut a places mode) (neg a)).natAbs * 10 ^ places ≤ 10 ^ a.scale)
      ∧ (sum (cut a places mode) (neg a)).natAbs * 10 ^ places < 10 ^ a.scale := by
  by_cases h : a.scale ≤ places
  · simp only [cut, ite_eq_left h, sum_self]
    simp [Nat.pow_pos]
  · obtain ⟨size, scales⟩ := sum_cut a places mode h
    have hu : 0 < 10 ^ (a.scale - places) := Nat.pow_pos (by decide)
    have parts : 10 ^ a.scale = 10 ^ (a.scale - places) * 10 ^ places := by rw [← Nat.pow_add]; congr 1; omega
    rw [scale_neg] at scales
    rw [size, parts]
    exact ⟨scales, units_room _ _ _ _ (digits_lt a) hu hm, fun near => Nat.mul_le_mul_right _ (units_near _ _ _ _ hu near),
      Nat.mul_lt_mul_of_pos_right (units_within _ _ _ _ hu) (Nat.pow_pos (by decide))⟩

theorem sub_cut (a : Decimal) (places mode : Nat) (hm : mode ≤ 2) : sub (cut a places mode) a = .value (added a places mode) := by
  obtain ⟨scales, room, _, _⟩ := sum_cut_small a places mode hm
  rw [sub, add, scale_neg, scales, fit_all _ _ _ _ room, added]

theorem sub_of_cut (a : Decimal) (places mode : Nat) (hm : mode ≤ 2) : sub a (cut a places mode) = .value (missing a places mode) := by
  obtain ⟨scales, room, _, _⟩ := sum_cut_small a places mode hm
  rw [sub, add, scale_neg, Nat.max_comm, scales, sum_turned, fit_all _ _ _ _ room, missing]

theorem of_eq_make (d s : Nat) : of d s = make false d s := by simp only [make, Bool.false_eq_true, ite_false]

theorem abs_make (n : Bool) (d s : Nat) (hd : d < 2 ^ 96) (hs : s < 256) : abs (make n d s) = of d s := by
  rw [abs, digits_make _ _ _ hd hs, scale_make _ _ _ hd hs, of_eq_make]

theorem signed_of (d s : Nat) (hd : d < 2 ^ 96) (hs : s < 256) : (of d s).signed = d := by
  rw [of_eq_make, signed, isNegative_make _ _ _ hd hs, digits_make _ _ _ hd hs]
  simp only [Bool.false_eq_true, ite_false]

theorem scale_of (d s : Nat) (hd : d < 2 ^ 96) (hs : s < 256) : (of d s).scale = s := by
  rw [of_eq_make, scale_make _ _ _ hd hs]

/-- To compare a difference with a limit that is written in the code. -/
theorem lt_of_of (d s e t : Nat) (hd : d < 2 ^ 96) (hs : s < 256) (he : e < 2 ^ 96) (ht : t < 256) :
    lt (of d s) (of e t) = decide (d * 10 ^ t < e * 10 ^ s) := by
  have power (n : Nat) : (10 : Int) ^ n = ((10 ^ n : Nat) : Int) := by simp
  rw [lt, signed_of d s hd hs, signed_of e t he ht, scale_of d s hd hs, scale_of e t he ht, power, power]
  simp only [← Int.natCast_mul, Int.ofNat_lt]

theorem not_above (d s places e t : Nat) (small : 2 * d * 10 ^ places ≤ 10 ^ s) (limit : 10 ^ t ≤ 2 * e * 10 ^ places) : ¬e * 10 ^ s < d * 10 ^ t := by
  have one : d * 10 ^ t ≤ d * (2 * e * 10 ^ places) := Nat.mul_le_mul_left _ limit
  have two : e * (2 * d * 10 ^ places) ≤ e * 10 ^ s := Nat.mul_le_mul_left _ small
  have same : d * (2 * e * 10 ^ places) = e * (2 * d * 10 ^ places) := by ac_rfl
  omega

theorem below (d s places e t : Nat) (small : d * 10 ^ places < 10 ^ s) (limit : 10 ^ t ≤ e * 10 ^ places) : d * 10 ^ t < e * 10 ^ s := by
  have positive : 0 < e := by
    rcases Nat.eq_zero_or_pos e with rfl | h
    · have : 0 < 10 ^ t := Nat.pow_pos (by decide)
      omega
    · exact h
  have one : d * 10 ^ t ≤ d * (e * 10 ^ places) := Nat.mul_le_mul_left _ limit
  have two : e * (d * 10 ^ places) < e * 10 ^ s := Nat.mul_lt_mul_of_pos_left small positive
  have same : d * (e * 10 ^ places) = e * (d * 10 ^ places) := by ac_rfl
  omega

/-- The nearest number is at most half a unit away: `Math.Abs(Math.Round(a, 2) - a) <= 0.005m`. -/
theorem added_at_most (a : Decimal) (places mode e t : Nat) (hm : mode ≤ 1) (limit : 10 ^ t ≤ 2 * e * 10 ^ places) (he : e < 2 ^ 96) (ht : t < 256) :
    lt (of e t) (abs (added a places mode)) = false := by
  obtain ⟨_, room, near, _⟩ := sum_cut_small a places mode (by omega)
  rw [added, abs_make _ _ _ room (scale_lt a), lt_of_of _ _ _ _ he ht room (scale_lt a)]
  exact decide_eq_false (not_above _ _ _ _ _ (near hm) limit)

theorem missing_at_most (a : Decimal) (places mode e t : Nat) (hm : mode ≤ 1) (limit : 10 ^ t ≤ 2 * e * 10 ^ places) (he : e < 2 ^ 96) (ht : t < 256) :
    lt (of e t) (abs (missing a places mode)) = false := by
  obtain ⟨_, room, near, _⟩ := sum_cut_small a places mode (by omega)
  rw [missing, abs_make _ _ _ room (scale_lt a), lt_of_of _ _ _ _ he ht room (scale_lt a)]
  exact decide_eq_false (not_above _ _ _ _ _ (near hm) limit)

/-- And less than a whole unit, also when the digits are only cut off: `Math.Abs(Math.Round(a, 2, MidpointRounding.ToZero) - a) < 0.01m`. -/
theorem added_below (a : Decimal) (places mode e t : Nat) (hm : mode ≤ 2) (limit : 10 ^ t ≤ e * 10 ^ places) (he : e < 2 ^ 96) (ht : t < 256) :
    lt (abs (added a places mode)) (of e t) = true := by
  obtain ⟨_, room, _, within⟩ := sum_cut_small a places mode hm
  rw [added, abs_make _ _ _ room (scale_lt a), lt_of_of _ _ _ _ room (scale_lt a) he ht]
  exact decide_eq_true (below _ _ _ _ _ within limit)

theorem missing_below (a : Decimal) (places mode e t : Nat) (hm : mode ≤ 2) (limit : 10 ^ t ≤ e * 10 ^ places) (he : e < 2 ^ 96) (ht : t < 256) :
    lt (abs (missing a places mode)) (of e t) = true := by
  obtain ⟨_, room, _, within⟩ := sum_cut_small a places mode hm
  rw [missing, abs_make _ _ _ room (scale_lt a), lt_of_of _ _ _ _ room (scale_lt a) he ht]
  exact decide_eq_true (below _ _ _ _ _ within limit)

end Dotnet.Decimal

/-- Rounding with places and a mode that are written in the code: again what is rounded already, and how far a rounded number is from the number itself. -/
macro "by_rounding" : tactic => `(tactic|
  simp (disch := decide) [Dotnet.Decimal.roundTo_value, Dotnet.Decimal.roundWith_value, Dotnet.Decimal.round, Dotnet.Decimal.truncate, Dotnet.Decimal.cut_cut_of_le,
    Dotnet.Decimal.sub_cut, Dotnet.Decimal.sub_of_cut, Dotnet.Decimal.added_at_most, Dotnet.Decimal.missing_at_most, Dotnet.Decimal.added_below, Dotnet.Decimal.missing_below])

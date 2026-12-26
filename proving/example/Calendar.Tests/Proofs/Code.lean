-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Dates
import Years
import Claim
import DotnetProofs
open Compiled.System

namespace Calendar

theorem or_three (x : BitVec 32) : (x ||| 3#32).toNat = 4 * (x.toNat / 4) + 3 := by
  rw [BitVec.toNat_or]
  have a := Nat.two_pow_add_eq_or_of_lt (i := 2) (b := x.toNat % 4) (Nat.mod_lt _ (by decide)) (x.toNat / 4)
  have b := Nat.two_pow_add_eq_or_of_lt (i := 2) (b := 3) (by decide) (x.toNat / 4)
  have d : x.toNat = 2 ^ 2 * (x.toNat / 4) ||| x.toNat % 4 := by rw [← a]; omega
  have e : ∀ r < 4, r ||| 3 = 3 := by decide
  rw [show (3#32).toNat = 3 from rfl]
  conv => lhs; rw [d]
  rw [Nat.or_assoc, e _ (Nat.mod_lt _ (by decide)), ← b]

theorem mask (x : BitVec 64) : (x &&& 4611686018427387903#64).toNat = x.toNat % 2 ^ 62 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod _ 62

/-- Four times the number of the day, and 3. -/
theorem quarters (x : BitVec 64) (h : x.toNat % 2 ^ 62 < 3652059 * 864000000000) :
    (((x &&& 4611686018427387903#64) / 216000000000#64).setWidth 32 ||| 3#32).toNat = 4 * (x.toNat % 2 ^ 62 / 864000000000) + 3 := by
  rw [or_three, BitVec.toNat_setWidth, BitVec.toNat_udiv, mask]
  rw [show (216000000000#64).toNat = 216000000000 from rfl]
  generalize x.toNat % 2 ^ 62 = t at *
  omega

theorem trick (w : Nat) (h : w ≤ 36524) :
    2939745 * (4 * w + 3) % 4294967296 / 11758980 = (4 * w + 3) % 1461 / 4 := by
  have a := Nat.div_add_mod (4 * w + 3) 1461
  have b := Nat.mod_lt (4 * w + 3) (by decide : 1461 > 0)
  generalize (4 * w + 3) % 1461 = r at *
  generalize (4 * w + 3) / 1461 = q at *
  rw [← a]
  have d : 2939745 * (1461 * q + r) = 149 * q + 2939745 * r + 4294967296 * q := by omega
  rw [d, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  omega

/-- The number `v1` of the code is the day in the year that begins in March. -/
theorem in_year (x : BitVec 32) (n : Nat) (h : x.toNat = 4 * n + 3) (b : n < 3652059) :
    ((((2939745#32).setWidth 64 * (((x + 1224#32) % 146097#32) ||| 3#32).setWidth 64).setWidth 32 / 11758980#32).setWidth 16).setWidth 32 = BitVec.ofNat 32 (s n) := by
  have l := w_lt n
  have k := (ranges n).2
  have e : (((x + 1224#32) % 146097#32) ||| 3#32).toNat = 4 * w n + 3 := by
    rw [or_three, BitVec.toNat_umod, BitVec.toNat_add, h]
    unfold w
    rw [show (1224#32).toNat = 1224 from rfl, show (146097#32).toNat = 146097 from rfl, Nat.mod_eq_of_lt (a := 4 * n + 3 + 1224) (by omega)]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_udiv, BitVec.toNat_mul, e, BitVec.toNat_ofNat]
  have t := trick (w n) l
  change _ = s n at t
  rw [show 2939745 % 2 ^ 32 % 2 ^ 64 = 2939745 from rfl, show 11758980 % 2 ^ 32 = 11758980 from rfl,
    Nat.mod_eq_of_lt (a := 4 * w n + 3) (by omega), Nat.mod_eq_of_lt (a := 2939745 * (4 * w n + 3)) (by omega)]
  rw [show (2 : Nat) ^ 32 = 4294967296 from rfl, t]
  have i : ∀ s < 366, s % 2 ^ 16 % 4294967296 = s % 4294967296 := by decide +kernel
  exact i _ (by omega)

theorem table_month : ∀ s < 366, ((((2141#32 * BitVec.ofNat 32 s) + 197913#32).sshiftRight' 16#32).setWidth 16).setWidth 32 -
    (if (BitVec.ofNat 32 s).slt 306#32 then 0#32 else 12#32) = BitVec.ofNat 32 (month s) := by decide +kernel

theorem table_day : ∀ s < 366, ((((2141#32 * BitVec.ofNat 32 s) + 197913#32).setWidth 16).setWidth 32).sdiv 2141#32 + 1#32 = BitVec.ofNat 32 (dom s) := by decide +kernel

theorem year_is_right (t : DateTime) (valid : ticks t < 3652059 * 864000000000) :
    t.get_Year.returns fun year => year.toInt = (dateAfter (days t)).year := by
  have h := quarters t._dateData valid
  have b : days t < 3652059 := by unfold days; omega
  change _ = 4 * days t + 3 at h
  rw [← quick_right]
  have y := two_ways (days t)
  have r := ranges (days t)
  have g : c (days t) ≤ 100 := by unfold c; omega
  unfold DateTime.get_Year DateTime.GetYear Math.DivRem_uint_uint ValueTuple_of_uint_uint.new
  rw [ite_eq_right (by decide)]
  simp only [Dotnet.Outcome.value_bind, Dotnet.Outcome.value_returns]
  generalize (((t._dateData &&& 4611686018427387903#64) / 216000000000#64).setWidth 32 ||| 3#32) = x at *
  have e : (x - x / 146097#32 * 146097#32).toNat = (4 * days t + 3) % 146097 := by
    have : x - x / 146097#32 * 146097#32 = x % 146097#32 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_umod, BitVec.toNat_udiv, show (146097#32).toNat = 146097 from rfl]
      have := x.isLt
      omega
    rw [this, BitVec.toNat_umod, h]; rfl
  have z : (1#32 + (100#32 * (x / 146097#32) + (((x - x / 146097#32 * 146097#32) ||| 3#32) / 1461#32))).toNat = 100 * c (days t) + q (days t) + bump (s (days t)) := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_udiv, BitVec.toNat_udiv, or_three, e, h,
      show (146097#32).toNat = 146097 from rfl, show (1461#32).toNat = 1461 from rfl, show (100#32).toNat = 100 from rfl, show (1#32).toNat = 1 from rfl]
    change _ = 100 * c (days t) + q (days t) + bump (s (days t)) at y
    have u : bump (s (days t)) ≤ 1 := by unfold bump; split <;> omega
    generalize bump (s (days t)) = B at *
    generalize (4 * days t + 3) / 146097 = C at *
    generalize (4 * ((4 * days t + 3) % 146097 / 4) + 3) / 1461 = Q at *
    omega
  have u : bump (s (days t)) ≤ 1 := by unfold bump; split <;> omega
  show _ = ((100 * c (days t) + q (days t) + bump (s (days t)) : Nat) : Int)
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [z]; omega), z]

theorem month_is_right (t : DateTime) (valid : ticks t < 3652059 * 864000000000) :
    t.get_Month.returns fun month => month.toInt = (dateAfter (days t)).month := by
  have h := quarters t._dateData valid
  have b : days t < 3652059 := by unfold days; omega
  have k := (ranges (days t)).2
  rw [← quick_right]
  unfold DateTime.get_Month DateTime.get_UTicks Math.BigMul_uint_uint
  simp only [Dotnet.Outcome.value_bind, Dotnet.Outcome.value_returns]
  rw [in_year _ (days t) h b, table_month _ (by omega)]
  exact (by decide +kernel : ∀ s < 366, (BitVec.ofNat 32 (month s)).toInt = (month s : Int)) _ (by omega)

theorem day_is_right (t : DateTime) (valid : ticks t < 3652059 * 864000000000) :
    t.get_Day.returns fun day => day.toInt = (dateAfter (days t)).day := by
  have h := quarters t._dateData valid
  have b : days t < 3652059 := by unfold days; omega
  have k := (ranges (days t)).2
  rw [← quick_right]
  unfold DateTime.get_Day DateTime.get_UTicks Math.BigMul_uint_uint
  simp only [Dotnet.Outcome.value_bind, Dotnet.Outcome.value_returns]
  rw [in_year _ (days t) h b, table_day _ (by omega)]
  exact (by decide +kernel : ∀ s < 366, (BitVec.ofNat 32 (dom s)).toInt = (dom s : Int)) _ (by omega)

/-- **`DateTime.Year`, `Month` and `Day` are the date of the Gregorian calendar**, for every `DateTime` from
1 January 0001 to 31 December 9999 (3652059 days of 864000000000 ticks). -/
theorem dateTime_is_right (t : DateTime) (valid : ticks t < 3652059 * 864000000000) :
    (t.get_Year.returns fun year => year.toInt = (dateAfter (days t)).year) ∧
    (t.get_Month.returns fun month => month.toInt = (dateAfter (days t)).month) ∧
    (t.get_Day.returns fun day => day.toInt = (dateAfter (days t)).day) :=
  ⟨year_is_right t valid, month_is_right t valid, day_is_right t valid⟩

/-- The rule itself, as a check: the last of the 3652059 days is 31 December 9999. -/
theorem last_day : dateAfter 3652058 = ⟨9999, 12, 31⟩ := by rw [← quick_right]; decide +kernel

end Calendar

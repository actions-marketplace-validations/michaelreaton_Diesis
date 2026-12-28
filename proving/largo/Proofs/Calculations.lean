-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Operations
open Dotnet

/-! What the operations on numbers give is what Lean's operations give. -/
namespace Loop
open Machine (Val Prim primAt)

theorem of_returns {α : Type} {x : Outcome α} {claim : α → Prop} (h : x.returns claim) : x.ifReturns claim := by cases x <;> first | exact h | trivial

theorem log_small {n : BigInteger} {a : Nat} (h : n.value = a) (le : (BigInteger.getBitLength n).toNat ≤ 536870912) : a.log2 < 2 ^ 29 := by
  rw [(length_is h).1] at le
  split at le
  · subst_vars; simp
  · omega

/-- What the check before a power says. -/
theorem power_small {length : BitVec 64} {times : BitVec 32} (hl : length.toNat ≤ 536870912) (ht : times.toNat < 2 ^ 31)
    (ok : (33554432#64).slt ((length.sdiv 32#64 + 1#64) * times.signExtend 64) = false) : (length.toNat / 32 + 1) * times.toNat ≤ 33554432 := by
  have m1 : length.msb = false := by rw [BitVec.msb_eq_false_iff_two_mul_lt]; omega
  have m2 : times.msb = false := by rw [BitVec.msb_eq_false_iff_two_mul_lt]; omega
  have e : ((length.sdiv 32#64 + 1#64) * times.signExtend 64).toNat = (length.toNat / 32 + 1) * times.toNat := by
    rw [BitVec.sdiv_eq, m1, show (32#64).msb = false from by decide, BitVec.signExtend_eq_setWidth_of_msb_false m2]
    have : (length.toNat / 32 + 1) * times.toNat < 2 ^ 62 := by
      have : length.toNat / 32 + 1 ≤ 2 ^ 25 := by omega
      calc _ ≤ 2 ^ 25 * times.toNat := Nat.mul_le_mul_right _ this
        _ < _ := by omega
    simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_udiv, BitVec.udiv_eq, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (a := times.toNat) (by omega), Nat.mod_eq_of_lt (a := length.toNat / (32 % 2 ^ 64) + 1 % 2 ^ 64) (by simp; omega), Nat.mod_eq_of_lt (by simp; omega)]
  have bound : (length.toNat / 32 + 1) * times.toNat < 2 ^ 63 := by
    have : length.toNat / 32 + 1 ≤ 2 ^ 25 := by omega
    calc _ ≤ 2 ^ 25 * times.toNat := Nat.mul_le_mul_right _ this
      _ < _ := by omega
  rw [slt64 (by decide) (by rw [e]; exact bound), e] at ok
  simpa using ok

theorem ite_ok {α : Type} {c : Prop} [Decidable c] {x y : Outcome α} {claim : α → Prop} (h : c → x.ifReturns claim) (g : ¬c → y.ifReturns claim) : (if c then x else y).ifReturns claim := by
  by_cases a : c
  · rw [ite_eq_left a]; exact h a
  · rw [ite_eq_right a]; exact g a

theorem calculate_is (op : BitVec 32) {one two : BigInteger} {a b : Nat} (h1 : one.value = a) (h2 : two.value = b) :
    (Compiled.Diesis.Largo.Calculator.Calculate op one two).ifReturns fun r => ∀ k : Nat, r.value = k → ∃ p, primAt op.toNat = some p ∧ p.Gives [.num a, .num b] (.num k) := by
  have ⟨len1, _⟩ := length_is h1
  have ⟨len2, _⟩ := length_is h2
  unfold Compiled.Diesis.Largo.Calculator.Calculate
  refine ite_ok (fun _ => trivial) fun lengths => ?_
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at lengths
  rw [slt64 (by decide) (by rw [len1]; split <;> omega), slt64 (by decide) (by rw [len2]; split <;> omega)] at lengths
  simp only [decide_eq_false_iff_not, Nat.not_lt] at lengths
  have small1 := log_small h1 (by simpa using lengths.1)
  have small2 := log_small h2 (by simpa using lengths.2)
  have roomy1 : BigInteger.Roomy one.value := by simp only [BigInteger.Roomy, h1, Int.natAbs_natCast]; omega
  have roomy2 : BigInteger.Roomy two.value := by simp only [BigInteger.Roomy, h2, Int.natAbs_natCast]; omega
  have none : (BigInteger.of 0).value = 0 := by decide
  by_cases o : op = 1#32
  · subst o; rw [ite_eq_left rfl]
    refine BigInteger.checked_ifReturns fun r e k hk => ⟨_, rfl, ?_⟩
    have : k = a + b := by omega
    subst this; exact .add a b
  rw [ite_eq_right o]; clear o
  by_cases o : op = 2#32
  · subst o; rw [ite_eq_left rfl]
    have goal : ∀ k : Nat, k = a - b → ∃ p, primAt (2#32).toNat = some p ∧ p.Gives [.num a, .num b] (.num k) := fun k e => ⟨_, rfl, e ▸ .sub a b⟩
    split
    · rename_i less
      simp only [BigInteger.lt, h1, h2, decide_eq_true_eq] at less
      exact fun k hk => goal k (by omega)
    · rename_i less
      simp only [BigInteger.lt, h1, h2, decide_eq_true_eq] at less
      exact BigInteger.checked_ifReturns fun r e k hk => goal k (by omega)
  rw [ite_eq_right o]; clear o
  by_cases o : op = 3#32
  · subst o; rw [ite_eq_left rfl]
    refine BigInteger.checked_ifReturns fun r e k hk => ⟨_, rfl, ?_⟩
    have : k = a * b := by rw [h1, h2, hk] at e; exact_mod_cast e
    subst this; exact .mul a b
  rw [ite_eq_right o]; clear o
  by_cases o : op = 4#32
  · subst o; rw [ite_eq_left rfl]
    have goal : ∀ k : Nat, k = a / b → ∃ p, primAt (4#32).toNat = some p ∧ p.Gives [.num a, .num b] (.num k) := fun k e => ⟨_, rfl, e ▸ .div a b⟩
    split
    · rename_i zero
      simp only [BigInteger.eq, h2, none, decide_eq_true_eq] at zero
      have : b = 0 := by omega
      subst this
      exact fun k hk => goal k (by simp; omega)
    · simp only [BigInteger.div]
      split
      · trivial
      · intro k hk
        rw [BigInteger.value_div, h1, h2, ← Int.ofNat_tdiv] at hk
        exact goal k (by omega)
  rw [ite_eq_right o]; clear o
  by_cases o : op = 5#32
  · subst o; rw [ite_eq_left rfl]
    have goal : ∀ k : Nat, k = a % b → ∃ p, primAt (5#32).toNat = some p ∧ p.Gives [.num a, .num b] (.num k) := fun k e => ⟨_, rfl, e ▸ .mod a b⟩
    split
    · rename_i zero
      simp only [BigInteger.eq, h2, none, decide_eq_true_eq] at zero
      have : b = 0 := by omega
      subst this
      exact fun k hk => goal k (by simp; omega)
    · simp only [BigInteger.rem]
      split
      · trivial
      · intro k hk
        rw [BigInteger.value_rem, h1, h2, ← Int.ofNat_tmod] at hk
        exact goal k (by omega)
  rw [ite_eq_right o]; clear o
  by_cases o : op = 8#32
  · subst o; rw [ite_eq_left rfl]
    intro k hk
    refine ⟨_, rfl, ?_⟩
    have : k = Nat.max a b := by
      rw [show Nat.max a b = max a b from rfl]
      split at hk <;> rename_i less <;> simp only [BigInteger.lt, h1, h2, decide_eq_true_eq] at less <;> omega
    subst this; exact .max a b
  rw [ite_eq_right o]; clear o
  by_cases o : op = 9#32
  · subst o; rw [ite_eq_left rfl]
    intro k hk
    refine ⟨_, rfl, ?_⟩
    have : k = Nat.min a b := by
      rw [show Nat.min a b = min a b from rfl]
      split at hk <;> rename_i less <;> simp only [BigInteger.lt, h1, h2, decide_eq_true_eq] at less <;> omega
    subst this; exact .min a b
  rw [ite_eq_right o]; clear o
  by_cases o : op = 10#32
  · subst o; rw [ite_eq_left rfl]
    refine ite_ok (fun few => ?_) fun _ => ?_
    · intro k hk
      refine ⟨_, rfl, ?_⟩
      have two' : (BigInteger.of 2).value = 2 := by decide
      have one' : (BigInteger.of 1).value = 1 := by decide
      simp only [BigInteger.lt, h1, two', decide_eq_true_eq] at few
      have : k = a ^ b := by
        have cases : a = 0 ∨ a = 1 := by omega
        split at hk <;> rename_i zero <;> simp only [BigInteger.eq, h2, none, decide_eq_true_eq] at zero
        · have : b = 0 := by omega
          subst this; simp; omega
        · rcases cases with is | is <;> subst is
          · rw [Nat.zero_pow (by omega)]; omega
          · rw [Nat.one_pow]; omega
      subst this; exact .pow a b
    refine ite_ok (fun _ => trivial) fun _ => ?_
    simp only [Outcome.bind_ifReturns]
    refine Outcome.ifReturns_mono (toInt32_is h2) fun r ⟨e, small⟩ => ?_
    split; · trivial
    rename_i ok
    simp only [Outcome.bind_ifReturns]
    refine Outcome.ifReturns_mono (toInt32_is h2) fun r' ⟨e', _⟩ => ?_
    have : r = r' := BitVec.eq_of_toNat_eq (by omega)
    subst this
    have bound : (a.log2 / 32 + 1) * b ≤ 33554432 := by
      have := power_small (times := r) (by simpa using lengths.1) (by omega) (by simpa using ok)
      rw [e, len1] at this
      refine Nat.le_trans (Nat.mul_le_mul_right _ ?_) this
      split
      · subst_vars; simp
      · omega
    have := BigInteger.pow_returns (a := one) (n := r) (by rw [BitVec.toInt_eq_toNat_cond]; omega) (by rw [h1, e]; exact bound)
    refine Outcome.ifReturns_mono (of_returns this) fun r' e' k hk => ⟨_, rfl, ?_⟩
    have : k = a ^ b := by rw [hk, h1, e] at e'; exact_mod_cast e'
    subst this; exact .pow a b
  rw [ite_eq_right o]; clear o
  by_cases o : op = 11#32
  · subst o; rw [ite_eq_left rfl]
    intro k hk
    refine ⟨_, rfl, ?_⟩
    rw [BigInteger.value_gcd, h1, h2] at hk
    have : k = Nat.gcd a b := by simp only [Int.natAbs_natCast] at hk; exact Int.ofNat_inj.mp hk.symm
    subst this; exact .gcd a b
  rw [ite_eq_right o]; clear o
  by_cases o : op = 12#32
  · subst o; rw [ite_eq_left rfl]
    refine Outcome.ifReturns_mono (of_returns (BigInteger.and_returns roomy1 roomy2)) fun r e k hk => ⟨_, rfl, ?_⟩
    have : k = Nat.land a b := by rw [hk, h1, h2] at e; exact Int.ofNat_inj.mp e
    subst this; exact .land a b
  rw [ite_eq_right o]; clear o
  by_cases o : op = 13#32
  · subst o; rw [ite_eq_left rfl]
    refine Outcome.ifReturns_mono (of_returns (BigInteger.or_returns roomy1 roomy2)) fun r e k hk => ⟨_, rfl, ?_⟩
    have : k = Nat.lor a b := by rw [hk, h1, h2] at e; exact Int.ofNat_inj.mp e
    subst this; exact .lor a b
  rw [ite_eq_right o]; clear o
  by_cases o : op = 14#32
  · subst o; rw [ite_eq_left rfl]
    refine Outcome.ifReturns_mono (of_returns (BigInteger.xor_returns roomy1 roomy2)) fun r e k hk => ⟨_, rfl, ?_⟩
    have : k = Nat.xor a b := by rw [hk, h1, h2] at e; exact Int.ofNat_inj.mp e
    subst this; exact .xor a b
  rw [ite_eq_right o]; clear o
  have most : (BigInteger.of 536870912).value = 536870912 := by decide
  refine ite_ok (fun long => ?_) fun room => ?_
  · -- More places than the number has.
    simp only [BigInteger.lt, h2, most, decide_eq_true_eq] at long
    refine ite_ok (fun which => ?_) fun _ => trivial
    intro k hk
    have k0 : k = 0 := by rw [none] at hk; omega
    subst k0
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, BigInteger.eq, h1, none] at which
    rcases which with is | ⟨is, zero⟩
    · subst is
      refine ⟨_, rfl, ?_⟩
      have : 0 = Nat.shiftRight a b := by
        rw [show Nat.shiftRight a b = a >>> b from rfl, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt]
        exact Nat.lt_of_lt_of_le (Nat.lt_log2_self (n := a)) (Nat.pow_le_pow_right (by decide) (by omega))
      rw [this]; exact .shr a b
    · subst is
      refine ⟨_, rfl, ?_⟩
      have : a = 0 := by omega
      subst this
      have : Nat.shiftLeft 0 b = 0 := by rw [show Nat.shiftLeft 0 b = 0 <<< b from rfl, Nat.zero_shiftLeft]
      have done := Prim.Gives.shl 0 b
      rwa [this] at done
  simp only [BigInteger.lt, h2, most, decide_eq_true_eq, Int.not_lt] at room
  simp only [decide_eq_true_eq]
  by_cases o : op = 15#32
  · subst o; rw [ite_eq_left rfl]
    simp only [Outcome.bind_ifReturns]
    refine Outcome.ifReturns_mono (toInt32_is h2) fun r ⟨e, small⟩ => ?_
    simp only [BigInteger.shl]
    rw [ite_eq_right (by rw [BitVec.toInt_eq_toNat_cond]; omega)]
    have := BigInteger.shiftUp_returns (a := one) (n := r.toNat) (by rw [h1, e]; simp; omega)
    refine Outcome.ifReturns_mono (of_returns this) fun r' e' k hk => ⟨_, rfl, ?_⟩
    have : k = Nat.shiftLeft a b := by
      rw [hk, h1, e] at e'
      rw [show Nat.shiftLeft a b = a <<< b from rfl, Nat.shiftLeft_eq]; exact_mod_cast e'
    subst this; exact .shl a b
  · rw [ite_eq_right o]; clear o
    split
    case isFalse => trivial
    rename_i o; subst op
    simp only [Outcome.bind_ifReturns]
    refine Outcome.ifReturns_mono (toInt32_is h2) fun r ⟨e, small⟩ => ?_
    simp only [BigInteger.shr]
    rw [ite_eq_right (by rw [BitVec.toInt_eq_toNat_cond]; omega)]
    intro k hk
    refine ⟨_, rfl, ?_⟩
    rw [BigInteger.value_shiftDown, h1, e] at hk
    have : k = Nat.shiftRight a b := by
      rw [show Nat.shiftRight a b = a >>> b from rfl, Nat.shiftRight_eq_div_pow]; exact_mod_cast hk.symm
    subst this; exact .shr a b
end Loop

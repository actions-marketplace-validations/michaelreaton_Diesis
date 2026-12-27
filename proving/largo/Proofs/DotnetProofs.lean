-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Dotnet
import Lean.Elab.Tactic

/-!
Help for proofs about models of compiled C# methods. Nothing here is part of a statement: the
kernel checks what a proof uses of it.
-/

namespace Dotnet

/-! ### Fixed-size numbers as plain numbers -/

theorem bmod8 (x : Int) : x.bmod 256 = (x + 128) % 256 - 128 := by rw [Int.bmod_def]; split <;> omega
theorem bmod16 (x : Int) : x.bmod 65536 = (x + 32768) % 65536 - 32768 := by rw [Int.bmod_def]; split <;> omega
theorem bmod32 (x : Int) : x.bmod 4294967296 = (x + 2147483648) % 4294967296 - 2147483648 := by rw [Int.bmod_def]; split <;> omega
theorem bmod64 (x : Int) : x.bmod 18446744073709551616 = (x + 9223372036854775808) % 18446744073709551616 - 9223372036854775808 := by
  rw [Int.bmod_def]; split <;> omega

/-! What stays within the range is the number itself. -/
theorem fits8 (x : Int) (h : -128 ≤ x ∧ x < 128) : x.bmod 256 = x := by rw [bmod8]; omega
theorem fits16 (x : Int) (h : -32768 ≤ x ∧ x < 32768) : x.bmod 65536 = x := by rw [bmod16]; omega
theorem fits32 (x : Int) (h : -2147483648 ≤ x ∧ x < 2147483648) : x.bmod 4294967296 = x := by rw [bmod32]; omega
theorem fits64 (x : Int) (h : -9223372036854775808 ≤ x ∧ x < 9223372036854775808) : x.bmod 18446744073709551616 = x := by rw [bmod64]; omega

/-- `/` of C# rounds towards zero. -/
theorem tdiv_eq (a b : Int) : a.tdiv b = if 0 ≤ a then a / b else -(-a / b) := by
  split
  · exact Int.tdiv_eq_ediv_of_nonneg (by assumption)
  · rw [← Int.tdiv_eq_ediv_of_nonneg (by omega), Int.neg_tdiv, Int.neg_neg]

/-- `%` of C# has the sign of the first number. -/
theorem tmod_eq (a b : Int) : a.tmod b = if 0 ≤ a then a % b else -(-a % b) := by
  split
  · exact Int.tmod_eq_emod_of_nonneg (by assumption)
  · rw [← Int.tmod_eq_emod_of_nonneg (by omega), Int.neg_tmod, Int.neg_neg]

theorem range8 (x : BitVec 8) : x.toNat < 128 ∧ x.toInt = x.toNat ∨ 128 ≤ x.toNat ∧ x.toNat < 256 ∧ x.toInt = x.toNat - 256 := by
  have := x.isLt; have := x.toInt_eq_toNat_cond; split at this <;> omega
theorem range16 (x : BitVec 16) : x.toNat < 32768 ∧ x.toInt = x.toNat ∨ 32768 ≤ x.toNat ∧ x.toNat < 65536 ∧ x.toInt = x.toNat - 65536 := by
  have := x.isLt; have := x.toInt_eq_toNat_cond; split at this <;> omega
theorem range32 (x : BitVec 32) : x.toNat < 2147483648 ∧ x.toInt = x.toNat
    ∨ 2147483648 ≤ x.toNat ∧ x.toNat < 4294967296 ∧ x.toInt = x.toNat - 4294967296 := by
  have := x.isLt; have := x.toInt_eq_toNat_cond; split at this <;> omega
theorem range64 (x : BitVec 64) : x.toNat < 9223372036854775808 ∧ x.toInt = x.toNat
    ∨ 9223372036854775808 ≤ x.toNat ∧ x.toNat < 18446744073709551616 ∧ x.toInt = x.toNat - 18446744073709551616 := by
  have := x.isLt; have := x.toInt_eq_toNat_cond; split at this <;> omega

theorem toInt_widen {w v : Nat} (x : BitVec w) (h : w ≤ v) : (x.signExtend v).toInt = x.toInt := BitVec.toInt_signExtend_of_le h

theorem toInt_narrow {w v : Nat} (x : BitVec w) (h : v ≤ w) : (x.setWidth v).toInt = x.toInt.bmod (2 ^ v) := by
  rw [BitVec.toInt_setWidth, BitVec.toInt_eq_toNat_bmod, Int.bmod_bmod_of_dvd (Nat.pow_dvd_pow 2 h)]

theorem toInt_widen_zeros {w v : Nat} (x : BitVec w) (h : w < v) : (x.setWidth v).toInt = x.toNat := by
  have small : (x.setWidth v).toNat = x.toNat := BitVec.toNat_setWidth_of_le (by omega)
  have := x.isLt
  have : 2 ^ (w + 1) ≤ 2 ^ v := Nat.pow_le_pow_right (by omega) h
  rw [BitVec.toInt_eq_toNat_of_lt (by omega), small]

theorem toNat_wide (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := BitVec.toNat_setWidth_of_le (by omega)

/-! The product of two numbers of 32 bits fits into 64. -/
theorem toNat_mul_wide (x y : BitVec 32) : (x.setWidth 64 * y.setWidth 64).toNat = x.toNat * y.toNat := by
  have : x.toNat * y.toNat < 4294967296 * 4294967296 := Nat.mul_lt_mul_of_lt_of_lt x.isLt y.isLt
  rw [BitVec.toNat_mul, BitVec.toNat_setWidth_of_le (by omega), BitVec.toNat_setWidth_of_le (by omega), Nat.mod_eq_of_lt (by omega)]
theorem toInt_mul_wide (x y : BitVec 32) : (x.signExtend 64 * y.signExtend 64).toInt = x.toInt * y.toInt := by
  have : (x.toInt * y.toInt).natAbs ≤ 2147483648 * 2147483648 := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (by have := range32 x; omega) (by have := range32 y; omega)
  rw [BitVec.toInt_mul, toInt_widen _ (by omega), toInt_widen _ (by omega), fits64 _ (by omega)]

/-! The two halves of the product of two numbers of 64 bits, as `Math.BigMul` gives them. -/
theorem toNat_mul_shifted (x y : BitVec 64) : ((x.setWidth 128 * y.setWidth 128) >>> 64#32).toNat = x.toNat * y.toNat / 18446744073709551616 := by
  have : x.toNat * y.toNat < 18446744073709551616 * 18446744073709551616 := Nat.mul_lt_mul_of_lt_of_lt x.isLt y.isLt
  rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_setWidth_of_le (by omega), BitVec.toNat_setWidth_of_le (by omega),
    show (64#32).toNat = 64 from rfl, Nat.shiftRight_eq_div_pow]
  omega
theorem toNat_mul_upper (x y : BitVec 64) :
    (((x.setWidth 128 * y.setWidth 128) >>> 64#32).setWidth 64).toNat = x.toNat * y.toNat / 18446744073709551616 := by
  have : x.toNat * y.toNat < 18446744073709551616 * 18446744073709551616 := Nat.mul_lt_mul_of_lt_of_lt x.isLt y.isLt
  rw [BitVec.toNat_setWidth, toNat_mul_shifted]
  omega
theorem mul_lower (x y : BitVec 64) : (x.setWidth 128 * y.setWidth 128).setWidth 64 = x * y := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_mul, BitVec.toNat_mul, BitVec.toNat_setWidth_of_le (by omega), BitVec.toNat_setWidth_of_le (by omega)]
  omega
theorem mul_lower_signed (x y : BitVec 64) : (x.signExtend 128 * y.signExtend 128).setWidth 64 = x * y := by
  apply BitVec.eq_of_toInt_eq
  rw [toInt_narrow _ (by omega), BitVec.toInt_mul, toInt_widen _ (by omega), toInt_widen _ (by omega), BitVec.toInt_mul]
  exact Int.bmod_bmod_of_dvd ⟨18446744073709551616, rfl⟩
theorem toInt_mul_upper (x y : BitVec 64) :
    (((x.signExtend 128 * y.signExtend 128) >>> 64#32).setWidth 64).toInt = x.toInt * y.toInt / 18446744073709551616 := by
  have : (x.toInt * y.toInt).natAbs ≤ 9223372036854775808 * 9223372036854775808 := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (by have := range64 x; omega) (by have := range64 y; omega)
  have whole : (x.signExtend 128 * y.signExtend 128).toInt = x.toInt * y.toInt := by
    rw [BitVec.toInt_mul, toInt_widen _ (by omega), toInt_widen _ (by omega), Int.bmod_eq_of_le (by omega) (by omega)]
  rw [← whole, BitVec.toInt_eq_toNat_bmod, BitVec.toNat_setWidth, BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, show (64#32).toNat = 64 from rfl, Nat.shiftRight_eq_div_pow,
    BitVec.toInt_eq_toNat_bmod]
  have := (x.signExtend 128 * y.signExtend 128).isLt
  generalize (x.signExtend 128 * y.signExtend 128).toNat = n at *
  simp only [Int.bmod_def]
  omega

/-- `&` with a mask of the lowest `k` bits is a remainder. -/
theorem toNat_low {w : Nat} (x m : BitVec w) (k : Nat) (h : m.toNat = 2 ^ k - 1) : (x &&& m).toNat = x.toNat % 2 ^ k := by
  rw [BitVec.toNat_and, h, Nat.and_two_pow_sub_one_eq_mod]

/-! The masks that code uses most. -/
theorem low32_1 (x : BitVec 32) : (x &&& 1#32).toNat = x.toNat % 2 := toNat_low x _ 1 rfl
theorem low32_2 (x : BitVec 32) : (x &&& 3#32).toNat = x.toNat % 4 := toNat_low x _ 2 rfl
theorem low32_3 (x : BitVec 32) : (x &&& 7#32).toNat = x.toNat % 8 := toNat_low x _ 3 rfl
theorem low32_4 (x : BitVec 32) : (x &&& 15#32).toNat = x.toNat % 16 := toNat_low x _ 4 rfl
theorem low32_5 (x : BitVec 32) : (x &&& 31#32).toNat = x.toNat % 32 := toNat_low x _ 5 rfl
theorem low32_6 (x : BitVec 32) : (x &&& 63#32).toNat = x.toNat % 64 := toNat_low x _ 6 rfl
theorem low32_7 (x : BitVec 32) : (x &&& 127#32).toNat = x.toNat % 128 := toNat_low x _ 7 rfl
theorem low32_8 (x : BitVec 32) : (x &&& 255#32).toNat = x.toNat % 256 := toNat_low x _ 8 rfl
theorem low32_16 (x : BitVec 32) : (x &&& 65535#32).toNat = x.toNat % 65536 := toNat_low x _ 16 rfl
theorem low64_1 (x : BitVec 64) : (x &&& 1#64).toNat = x.toNat % 2 := toNat_low x _ 1 rfl
theorem low64_2 (x : BitVec 64) : (x &&& 3#64).toNat = x.toNat % 4 := toNat_low x _ 2 rfl
theorem low64_3 (x : BitVec 64) : (x &&& 7#64).toNat = x.toNat % 8 := toNat_low x _ 3 rfl
theorem low64_4 (x : BitVec 64) : (x &&& 15#64).toNat = x.toNat % 16 := toNat_low x _ 4 rfl
theorem low64_5 (x : BitVec 64) : (x &&& 31#64).toNat = x.toNat % 32 := toNat_low x _ 5 rfl
theorem low64_6 (x : BitVec 64) : (x &&& 63#64).toNat = x.toNat % 64 := toNat_low x _ 6 rfl
theorem low64_7 (x : BitVec 64) : (x &&& 127#64).toNat = x.toNat % 128 := toNat_low x _ 7 rfl
theorem low64_8 (x : BitVec 64) : (x &&& 255#64).toNat = x.toNat % 256 := toNat_low x _ 8 rfl
theorem low64_16 (x : BitVec 64) : (x &&& 65535#64).toNat = x.toNat % 65536 := toNat_low x _ 16 rfl
theorem low64_32 (x : BitVec 64) : (x &&& 4294967295#64).toNat = x.toNat % 4294967296 := toNat_low x _ 32 rfl

/-- To clear the lowest `k` bits is to divide and multiply again. -/
theorem clear_low {w : Nat} (x m : BitVec w) (k : Nat) (h : m = BitVec.allOnes w <<< k) : (x &&& m).toNat = x.toNat / 2 ^ k * 2 ^ k := by
  have shifted : x &&& m = (x >>> k) <<< k := by
    subst h
    ext i hi
    simp only [BitVec.getElem_and, BitVec.getElem_shiftLeft, BitVec.getElem_allOnes, BitVec.getElem_ushiftRight]
    by_cases below : i < k
    · simp [below]
    · simp [below, show k + (i - k) = i by omega, BitVec.getLsbD_eq_getElem hi]
  have := x.isLt
  rw [shifted, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt]
  exact Nat.lt_of_le_of_lt (Nat.div_mul_le_self ..) this

theorem high32_1 (x : BitVec 32) : (x &&& 4294967294#32).toNat = x.toNat / 2 * 2 := clear_low x _ 1 rfl
theorem high32_2 (x : BitVec 32) : (x &&& 4294967292#32).toNat = x.toNat / 4 * 4 := clear_low x _ 2 rfl
theorem high32_3 (x : BitVec 32) : (x &&& 4294967288#32).toNat = x.toNat / 8 * 8 := clear_low x _ 3 rfl
theorem high32_4 (x : BitVec 32) : (x &&& 4294967280#32).toNat = x.toNat / 16 * 16 := clear_low x _ 4 rfl
theorem high32_5 (x : BitVec 32) : (x &&& 4294967264#32).toNat = x.toNat / 32 * 32 := clear_low x _ 5 rfl
theorem high32_6 (x : BitVec 32) : (x &&& 4294967232#32).toNat = x.toNat / 64 * 64 := clear_low x _ 6 rfl
theorem high32_7 (x : BitVec 32) : (x &&& 4294967168#32).toNat = x.toNat / 128 * 128 := clear_low x _ 7 rfl
theorem high32_8 (x : BitVec 32) : (x &&& 4294967040#32).toNat = x.toNat / 256 * 256 := clear_low x _ 8 rfl
theorem high32_16 (x : BitVec 32) : (x &&& 4294901760#32).toNat = x.toNat / 65536 * 65536 := clear_low x _ 16 rfl
theorem high64_1 (x : BitVec 64) : (x &&& 18446744073709551614#64).toNat = x.toNat / 2 * 2 := clear_low x _ 1 rfl
theorem high64_2 (x : BitVec 64) : (x &&& 18446744073709551612#64).toNat = x.toNat / 4 * 4 := clear_low x _ 2 rfl
theorem high64_3 (x : BitVec 64) : (x &&& 18446744073709551608#64).toNat = x.toNat / 8 * 8 := clear_low x _ 3 rfl
theorem high64_4 (x : BitVec 64) : (x &&& 18446744073709551600#64).toNat = x.toNat / 16 * 16 := clear_low x _ 4 rfl
theorem high64_5 (x : BitVec 64) : (x &&& 18446744073709551584#64).toNat = x.toNat / 32 * 32 := clear_low x _ 5 rfl
theorem high64_6 (x : BitVec 64) : (x &&& 18446744073709551552#64).toNat = x.toNat / 64 * 64 := clear_low x _ 6 rfl
theorem high64_7 (x : BitVec 64) : (x &&& 18446744073709551488#64).toNat = x.toNat / 128 * 128 := clear_low x _ 7 rfl
theorem high64_8 (x : BitVec 64) : (x &&& 18446744073709551360#64).toNat = x.toNat / 256 * 256 := clear_low x _ 8 rfl
theorem high64_16 (x : BitVec 64) : (x &&& 18446744073709486080#64).toNat = x.toNat / 65536 * 65536 := clear_low x _ 16 rfl

theorem is_decide (b : Bool) (p : Prop) [Decidable p] : (b = decide p) = (b = true ↔ p) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
theorem slt_no {w : Nat} (x y : BitVec w) : (x.slt y = false) = (y.toInt ≤ x.toInt) := by
  rw [← Bool.not_eq_true, BitVec.slt_iff_toInt_lt, Int.not_lt]
theorem ult_no {w : Nat} (x y : BitVec w) : (x.ult y = false) = (y.toNat ≤ x.toNat) := by
  rw [← Bool.not_eq_true, BitVec.ult_iff_toNat_lt, Nat.not_lt]

open Lean Meta Elab Tactic in
/-- Adds what is known of every fixed-size number whose value the goal or a hypothesis speaks of: its range, and how its
values with and without a sign belong together. -/
elab "ranges" : tactic => withMainContext do
  let atoms ← IO.mkRef (#[] : Array Expr)
  let note (type : Expr) : MetaM Unit := do
    (← instantiateMVars type).forEach fun e => do
      if (e.isAppOfArity ``BitVec.toInt 2 || e.isAppOfArity ``BitVec.toNat 2) && !e.hasLooseBVars then
        unless (← atoms.get).any (·.appArg! == e.appArg!) do atoms.modify (·.push e)
  note (← getMainTarget)
  for d in ← getLCtx do
    unless d.isImplementationDetail do note d.type
  for a in ← atoms.get do
    let some w ← getNatValue? (← instantiateMVars a.appFn!.appArg!) | continue
    let lemmaName? := match w with | 8 => some ``range8 | 16 => some ``range16 | 32 => some ``range32 | 64 => some ``range64 | _ => none
    let some lemmaName := lemmaName? | continue
    liftMetaTactic fun g => do
      let p := mkApp (mkConst lemmaName) a.appArg!
      let (_, g) ← (← g.assert `range (← inferType p) p).intro1P
      return [g]

/-- Turns every fixed-size number into a plain one. -/
macro "as_numbers" : tactic => `(tactic|
  simp only [↓toNat_mul_wide, ↓toInt_mul_wide, ← BitVec.toInt_inj, BitVec.slt_iff_toInt_lt, BitVec.ult_iff_toNat_lt, slt_no, ult_no, BitVec.toInt_add, BitVec.toInt_sub, BitVec.toInt_mul, BitVec.toInt_neg,
    BitVec.toNat_udiv, BitVec.toNat_umod, BitVec.toInt_sdiv, BitVec.toInt_srem,
    BitVec.sshiftRight_eq', BitVec.toInt_sshiftRight, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
    toInt_widen, toInt_narrow, toInt_widen_zeros, BitVec.toNat_setWidth, BitVec.toInt_ofNat, BitVec.toNat_ofNat, low32_1, low32_2, low32_3, low32_4, low32_5, low32_6, low32_7, low32_8, low32_16, low64_1, low64_2, low64_3, low64_4, low64_5, low64_6, low64_7, low64_8, low64_16, low64_32,
    high32_1, high32_2, high32_3, high32_4, high32_5, high32_6, high32_7, high32_8, high32_16, high64_1, high64_2, high64_3, high64_4, high64_5, high64_6, high64_7, high64_8, high64_16,
    Nat.reduceLeDiff, Nat.reduceLT, Nat.reducePow, Nat.reduceMod, Int.reduceBmod, Int.reducePow, BitVec.reduceToInt, BitVec.reduceToNat, Nat.le_refl,
    Int.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', Bool.and_eq_false_iff, Bool.or_eq_false_iff,
    decide_eq_true_eq, decide_eq_false_iff_not, is_decide, Bool.not_eq_true, ne_eq,
    Bool.false_eq_true, Bool.true_eq_false, true_iff, false_iff, iff_true, iff_false,
    Outcome.value_bind, Outcome.throws_bind, Outcome.bind_returns, Outcome.returns_ite, Outcome.value_returns, Outcome.throws_returns,
    Outcome.bind_ifReturns, Outcome.ifReturns_ite, Outcome.value_ifReturns, Outcome.throws_ifReturns,
    true_and, and_true, false_and, and_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, ite_false, ite_true] at *)

theorem if_yes {α : Sort _} {p : Prop} [Decidable p] {a b : α} (h : p) : (if p then a else b) = a := by simp [h]
theorem if_no {α : Sort _} {p : Prop} [Decidable p] {a b : α} (h : ¬p) : (if p then a else b) = b := by simp [h]

/-- Takes away the wrapping, and the sign of C#'s division, where the hypotheses show that nothing overflows or is negative. -/
macro "fits" : tactic => `(tactic|
  try simp (disch := omega) only [fits8, fits16, fits32, fits64, Int.tdiv_eq_ediv_of_nonneg, Int.tmod_eq_emod_of_nonneg] at *)

/-- Turns calculations that wrap around, and division as C# has it, into calculations without a limit. Where the hypotheses
show that nothing overflows, nothing is left of the wrapping. -/
-- The signs come first: only when the size of a remainder is known can it be seen that what is calculated with it fits. A case that
-- cannot happen is closed at once, since a simplification that may use the contradiction can take it away.
macro "unwrap" : tactic => `(tactic|
  (fits <;> (try simp only [tdiv_eq, tmod_eq] at *) <;> (repeat' split) <;> (try omega) <;> (try simp (disch := omega) only [if_yes, if_no] at *) <;> fits <;>
   (try simp only [bmod8, bmod16, bmod32, bmod64, tdiv_eq, tmod_eq] at *)))

/-- Decides linear questions about fixed-size numbers, with branches. Unfold the methods first. -/
macro "numbers" : tactic => `(tactic|
  ((try as_numbers) <;> (repeat' split) <;> (try as_numbers) <;> (try omega) <;> ranges <;> (try as_numbers) <;> unwrap <;> (repeat' split) <;>
    (try omega) <;> ranges <;> (try as_numbers) <;> unwrap <;> omega))

theorem decide_yes (p : Prop) [Decidable p] (h : p) : decide p = true := decide_eq_true h
theorem decide_no (p : Prop) [Decidable p] (h : ¬p) : decide p = false := decide_eq_false h

/-- Compares two fixed-size numbers bit by bit, where the shifts are by fixed amounts. -/
macro "bits" : tactic => `(tactic|
  (ext i hi
   simp only [BitVec.getElem_setWidth, BitVec.getLsbD_setWidth, BitVec.getElem_or, BitVec.getLsbD_or, BitVec.getElem_and, BitVec.getLsbD_and,
    BitVec.getElem_xor, BitVec.getLsbD_xor, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.getElem_shiftLeft, BitVec.getLsbD_shiftLeft,
    BitVec.getElem_ushiftRight, BitVec.getLsbD_ushiftRight, BitVec.reduceToNat]
   try simp (disch := omega) only [decide_yes, decide_no, BitVec.getLsbD_of_ge, BitVec.getLsbD_eq_getElem, Nat.add_sub_cancel_left,
    Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.or_false, Bool.false_or, Bool.not_true, Bool.not_false]))

/-! ### Rotation -/

theorem rotateLeft32 (x n : BitVec 32) : (x <<< (n &&& 31#32)) ||| (x >>> ((32#32 - n) &&& 31#32)) = x.rotateLeft n.toNat := by
  have rest : ((32#32 - n) &&& 31#32).toNat = if n.toNat % 32 = 0 then 0 else 32 - n.toNat % 32 := by
    rw [low32_5]; have := n.isLt; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; split <;> omega
  rw [BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', rest, low32_5, BitVec.rotateLeft_def]
  split
  · next h => simp [h, BitVec.ushiftRight_eq_zero]
  · rfl

theorem rotateRight32 (x n : BitVec 32) : (x >>> (n &&& 31#32)) ||| (x <<< ((32#32 - n) &&& 31#32)) = x.rotateRight n.toNat := by
  have rest : ((32#32 - n) &&& 31#32).toNat = if n.toNat % 32 = 0 then 0 else 32 - n.toNat % 32 := by
    rw [low32_5]; have := n.isLt; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; split <;> omega
  rw [BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', rest, low32_5, BitVec.rotateRight_def]
  split
  · next h => simp [h]
  · rfl

theorem rotateRight_rotateLeft {w : Nat} (x : BitVec w) (n : Nat) : (x.rotateLeft n).rotateRight n = x := by
  ext i hi
  simp only [BitVec.getElem_rotateRight, BitVec.getElem_rotateLeft]
  have := Nat.mod_lt n (show 0 < w by omega)
  repeat' split
  all_goals congr 1
  all_goals omega

end Dotnet

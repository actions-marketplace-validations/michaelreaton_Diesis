-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import DotnetBits
open Dotnet

/-!
What `bit_by_bit`, `by_its_bits`, `by_its_numbers` and `by_its_quotients` prove, and what they have to refuse. Nothing is exported from this file.
-/

/-- Fails when a proof rests on more than Lean's own three axioms. -/
elab "#only_usual_axioms " names:ident* : command => do
  for name in names do
    let axioms ← Lean.Elab.Command.liftCoreM (Lean.collectAxioms name.getId)
    unless axioms.all (· ∈ [``propext, ``Quot.sound, ``Classical.choice]) do throwError "{name} rests on {axioms}"

theorem chosen (a b : Bool) (h : a = true) (k : (a && b) = false) : b = false := by bit_by_bit
theorem turned (x y : BitVec 8) : x &&& y = y &&& x := by bit_by_bit
theorem there_and_back (x y : BitVec 8) : x + y - y = x := by bit_by_bit
theorem zigzag (x : BitVec 32) : ((x <<< 1) ^^^ x.sshiftRight 31) >>> 1 ^^^ (0#32 - (((x <<< 1) ^^^ x.sshiftRight 31) &&& 1#32)) = x := by bit_by_bit
theorem limits_add (x y : BitVec 32) (h : x.ult 100#32) (k : y.ult 100#32) : (x + y).ult 200#32 := by bit_by_bit
theorem ten_times (x : BitVec 16) : x * 10#16 = (x <<< 3) + (x <<< 1) := by bit_by_bit
theorem by_a_variable (x y : BitVec 16) : (x <<< (y &&& 15#16)) >>> (y &&& 15#16) = x &&& (0xFFFF#16 >>> (y &&& 15#16)) := by bit_by_bit
theorem signed_by_a_variable (x y : BitVec 16) : (x.sshiftRight' (y &&& 15#16)).slt 0#16 = x.slt 0#16 := by bit_by_bit
theorem quotient_and_rest (x : BitVec 16) : (x / 10#16) * 10#16 + x % 10#16 = x := by bit_by_bit
theorem rest_is_less (x : BitVec 32) : (x % 5#32).ult 5#32 := by bit_by_bit
theorem either_shift (x : BitVec 32) (c : Bool) : (if c then x.sshiftRight 3 else x >>> 3) &&& 0xFF#32 = (x >>> 3) &&& 0xFF#32 := by bit_by_bit
theorem against_each_other (x y : BitVec 4) (h : (x * 3#4 + y == 7#4) = true) : (x + x) + x + y = 7#4 := by bit_by_bit
#only_usual_axioms chosen turned there_and_back zigzag limits_add ten_times by_a_variable signed_by_a_variable quotient_and_rest rest_is_less either_shift against_each_other

/-! ### What is false for one value or for a few -/

/-- error: the claim is false for some values, or it needs more than its bits -/
#guard_msgs (error, substring := true) in
example (x : BitVec 32) : x &&& 0xFFFFFFFE#32 = x := by bit_by_bit
/-- error: the claim is false for some values, or it needs more than its bits -/
#guard_msgs (error, substring := true) in
example (x : BitVec 32) (h : (!(x == 0x12345678#32)) = true) : (!(x + 1#32 == 0x1234567A#32)) = true := by bit_by_bit
/-- error: the claim is false for some values, or it needs more than its bits -/
#guard_msgs (error, substring := true) in
example (x y : BitVec 32) (h : x.ult 100#32) (k : y.ult 101#32) : (x + y).ult 199#32 := by bit_by_bit
/-- error: the claim is false for some values, or it needs more than its bits -/
#guard_msgs (error, substring := true) in
example (x y : BitVec 8) : (x / y) * y + x % y = x + 1#8 := by bit_by_bit
/-- error: the claim is false for some values, or it needs more than its bits -/
#guard_msgs (error, substring := true) in
example (x y : BitVec 16) : (x <<< y) >>> y = x := by bit_by_bit
/-- error: the claim is false for some values, or it needs more than its bits -/
#guard_msgs (error, substring := true) in
example (x y : BitVec 16) : x.slt y = x.ult y := by bit_by_bit

/-! ### Claims as they come from methods -/

def pack (days year : BitVec 32) : Outcome (BitVec 32) := .value ((days <<< 7#32) ||| (year.sshiftRight' 10#32 &&& 127#32))
def unpack (entry : BitVec 32) : Outcome (BitVec 32) := .value (entry.sshiftRight' 7#32)

theorem packed (days year : BitVec 32) (given1 : -8388608 ≤ days.toInt) (given2 : days.toInt < 8388608) : (pack days year).bind unpack = .value days := by
  simp only [pack, unpack, Outcome.value_bind]; by_its_bits
#only_usual_axioms packed

/-- error: the claim is false for some values, or it needs more than its bits -/
#guard_msgs (error, substring := true) in
example (days year : BitVec 32) (given1 : -8388608 ≤ days.toInt) (given2 : days.toInt ≤ 16777216) : (pack days year).bind unpack = .value days := by
  simp only [pack, unpack, Outcome.value_bind]; by_its_bits

def leapYear (year : BitVec 32) : Outcome Bool := .value (decide ((year &&& 3#32) = 0#32) && (!(decide (year.srem 25#32 = 0#32) && (!(decide ((year &&& 15#32) = 0#32))))))
def leapYearSimple (year : BitVec 32) : Outcome Bool := .value ((decide (year.srem 4#32 = 0#32) && (!(decide (year.srem 100#32 = 0#32)))) || decide (year.srem 400#32 = 0#32))
def leapYearWrong (year : BitVec 32) : Outcome Bool := .value ((decide (year.srem 4#32 = 0#32) && (!(decide (year.srem 100#32 = 0#32)))) || decide (year.srem 800#32 = 0#32))

theorem leap (year : BitVec 32) : leapYear year = leapYearSimple year := by simp only [leapYear, leapYearSimple]; by_its_quotients
theorem share (part whole : BitVec 32) (h : 0 < whole.toInt ∧ 0 ≤ part.toInt ∧ part.toInt ≤ whole.toInt) :
    0 ≤ ((part.signExtend 64 * 100#64).sdiv (whole.signExtend 64)).toInt ∧ ((part.signExtend 64 * 100#64).sdiv (whole.signExtend 64)).toInt ≤ 100 := by by_its_quotients
#only_usual_axioms leap share

/-- error: omega could not prove the goal -/
#guard_msgs (error, substring := true) in
example (year : BitVec 32) : leapYear year = leapYearWrong year := by simp only [leapYear, leapYearWrong]; by_its_quotients
/-- error: omega could not prove the goal -/
#guard_msgs (error, substring := true) in
example (part whole : BitVec 32) (h : 0 < whole.toInt ∧ 0 ≤ part.toInt ∧ part.toInt ≤ whole.toInt) :
    ((part.signExtend 64 * 100#64).sdiv (whole.signExtend 64)).toInt < 100 := by by_its_quotients

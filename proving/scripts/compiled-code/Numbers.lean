-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import DotnetProofs
open Dotnet

/-!
What `numbers` has to prove without help: the arithmetic of ordinary methods without loops. Nothing is exported from here. The script that makes the exports compiles
this file with every version of Lean, and stops if one of these is no longer proved, or if one that is false is.
-/

/-- To the nearest five cents. For `int.MinValue` it is false, since the result would lie outside of `int`. -/
theorem nickel (cents : BitVec 32) (h : -2147483645 ≤ cents.toInt) :
    let rest := if (cents.srem 5#32).slt 0#32 then cents.srem 5#32 + 5#32 else cents.srem 5#32
    let paid := if (2#32).slt rest then cents + (5#32 - rest) else cents - rest
    paid.toInt % 5 = 0 ∧ paid.toInt - cents.toInt ≤ 2 ∧ cents.toInt - paid.toInt ≤ 2 := by
  dsimp only; numbers
theorem parts (s : BitVec 32) (h : 0 ≤ s.toInt) : ((s.sdiv 3600#32) * 3600#32 + ((s.srem 3600#32).sdiv 60#32) * 60#32 + s.srem 60#32) = s := by numbers
theorem mean (a b : BitVec 32) (h : -1000000000 ≤ a.toInt ∧ a.toInt ≤ 1000000000) (g : -1000000000 ≤ b.toInt ∧ b.toInt ≤ 1000000000) :
  ((a + b).sdiv 2#32).toInt * 2 - (a.toInt + b.toInt) ≤ 1 ∧ (a.toInt + b.toInt) - ((a + b).sdiv 2#32).toInt * 2 ≤ 1 := by numbers
theorem weekday (d : BitVec 32) : let r := (d.srem 7#32 + 7#32).srem 7#32; 0 ≤ r.toInt ∧ r.toInt < 7 ∧ (d.toInt - r.toInt) % 7 = 0 := by
  dsimp only; numbers

theorem round_up (n : BitVec 32) (h : 0 ≤ n.toInt ∧ n.toInt ≤ 2147483000) : ((n + 63#32).sdiv 64#32 * 64#32).toInt % 64 = 0 ∧ n.toInt ≤ ((n + 63#32).sdiv 64#32 * 64#32).toInt := by numbers
theorem percent (a b : BitVec 32) (h : 0 ≤ a.toInt ∧ a.toInt ≤ b.toInt) (g : b.toInt ≤ 20000000) : 0 ≤ (a * 100#32).toInt ∧ (a * 100#32).toInt ≤ 2000000000 := by numbers
theorem sign (a : BitVec 32) : (a.srem 10#32).toInt < 10 ∧ -10 < (a.srem 10#32).toInt := by numbers
theorem long (a : BitVec 64) (h : -9223372036854775807 ≤ a.toInt) : ((0#64 - a).srem 24#64).toInt = - (a.srem 24#64).toInt := by numbers
theorem split24 (t : BitVec 64) : (t.sdiv 24#64 * 24#64 + t.srem 24#64) = t := by numbers

example : ∃ cents : BitVec 32, ¬(cents - (cents.srem 5#32 + 5#32)).toInt % 5 = 0 := ⟨2147483648#32, by decide⟩
/-- error: omega could not prove the goal -/
#guard_msgs (error, substring := true) in
example (a : BitVec 32) : 0 ≤ (a.srem 10#32).toInt := by numbers

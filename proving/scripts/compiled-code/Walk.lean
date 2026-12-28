-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import DotnetWalk
open Dotnet

/-!
What `by_its_walk` proves, and what it has to refuse. Nothing is exported from this file.
-/

/-- Fails when a proof rests on more than Lean's own three axioms. -/
elab "#only_usual_axioms " names:ident* : command => do
  for name in names do
    let axioms ← Lean.Elab.Command.liftCoreM (Lean.collectAxioms name.getId)
    unless axioms.all (· ∈ [``propext, ``Quot.sound, ``Classical.choice]) do throwError "{name} rests on {axioms}"

/-! ### Methods as the translator writes them -/

/-- Something that nothing is known of. -/
opaque elsewhere (n : Nat) (α : Type) [Inhabited α] : Outcome α := .value default
def Compiled.half (x : BitVec 32) : Outcome (BitVec 32) :=
  if x.slt 0#32 then .throws .argumentOutOfRange else .value (x.sdiv 2#32)
def Compiled.asked (x : BitVec 32) (n : Nat) : Outcome (BitVec 32 × Nat) :=
  (elsewhere n (BitVec 32)).bind fun r => if r.slt 1#32 then .value (x &&& 7#32, n) else (Compiled.half r).bind fun h => .value (h - r, n)
/-- Rounds up to a multiple of ten, and says so when there is none. -/
def Compiled.tens (x : BitVec 32) : Outcome (BitVec 32) :=
  if x.srem 10#32 = 0#32 then .value x
  else
    let v1 : BitVec 32 := x + (10#32 - x.srem 10#32)
    if v1.slt x then .throws .overflow else .value v1
/-- The seconds of a day as hour, minute and second, and back. -/
def Compiled.clock (s : BitVec 32) : Outcome (BitVec 32) :=
  let v1 : BitVec 32 := s.srem 86400#32
  if v1.slt 0#32 then .throws .argumentOutOfRange
  else
    let v2 : BitVec 32 := v1.sdiv 3600#32
    let v3 : BitVec 32 := (v1.srem 3600#32).sdiv 60#32
    .value ((v2 * 60#32 + v3) * 60#32 + v1.srem 60#32)
def Compiled.count.loop1 (x : BitVec 32) (state : BitVec 32 × BitVec 32) : Outcome (Step (BitVec 32 × BitVec 32) (BitVec 32)) :=
  if state.1.slt 5#32 then .value (.next (state.1 + 1#32, state.2 + (x &&& 3#32))) else .value (.done state.2)
/-- Five rounds. -/
def Compiled.count (x : BitVec 32) : Outcome (BitVec 32) := loop (Compiled.count.loop1 x) (0#32, 0#32)
open Compiled

set_option maxHeartbeats 0

/-! ### What holds -/

theorem half_value (x : BitVec 32) (given1 : 0 ≤ x.toInt) (given2 : x.toInt < 10) : (half x).returns fun r => r.toInt < 5 := by by_its_walk
theorem half_throws (x : BitVec 32) (given1 : x.slt 0#32) : half x = .throws .argumentOutOfRange := by by_its_walk
theorem half_if (x : BitVec 32) : (half x).ifReturns fun r => r.slt 0#32 = false := by by_its_walk
theorem half_returns (x : BitVec 32) (given1 : ¬ x.slt 0#32) : (half x).returns fun r => r.toNat < 1073741824 := by by_its_walk
theorem tens_if (x : BitVec 32) (given1 : 0 ≤ x.toInt) : (tens x).ifReturns fun r => r.srem 10#32 = 0#32 := by by_its_walk
theorem clock_same (s : BitVec 32) (given1 : 0 ≤ s.toInt) (given2 : s.toInt < 86400) : clock s = .value s := by by_its_walk
theorem count_few (x : BitVec 32) : (count x).returns fun r => r.toNat ≤ 15 := by by_its_walk
theorem either_answer (x : BitVec 32) (n : Nat) : (asked x n).ifReturns fun r => r.1.slt 8#32 := by by_its_walk
theorem this_answer (x : BitVec 32) (n : Nat) (given1 : elsewhere n (BitVec 32) = .value 0#32) : asked x n = .value (x &&& 7#32, n) := by by_its_walk
theorem by_its_bits_at_the_end (x y : BitVec 32) : (Outcome.value ((x ^^^ y) ^^^ y) : Outcome (BitVec 32)) = .value x := by by_its_walk
theorem without_a_method (x y : BitVec 32) (given1 : x.ult 100#32) (given2 : y.ult 100#32) : (x + y).ult 199#32 = true := by by_its_walk
#only_usual_axioms half_value half_throws half_if half_returns tens_if clock_same count_few either_answer this_answer by_its_bits_at_the_end without_a_method

/-! ### Division by a number that nobody knows -/

/-- The number down to a multiple of `step`. -/
def Compiled.down (x step : BitVec 32) : Outcome (BitVec 32) :=
  if step = 0#32 then .throws .divideByZero
  else if x.sdivOverflow step then .throws .overflow
  else .value (x - x.srem step)
/-- The number down to a multiple of `step`, and how many steps that is. -/
def Compiled.steps (x step : BitVec 32) : Outcome (BitVec 32) :=
  (Compiled.down x step).bind fun r => if r.sdivOverflow step then .throws .overflow else .value (r.srem step)
/-- Whether going down a second time changes nothing. -/
def Compiled.twice (x step : BitVec 32) : Outcome Bool :=
  (Compiled.down x step).bind fun r => (Compiled.down r step).bind fun r' => .value (decide (r' = r))

theorem down_is_a_multiple (x step : BitVec 32) : (steps x step).ifReturns fun r => r = 0#32 := by by_its_walk
theorem down_twice (x step : BitVec 32) (given1 : 0 < step.toInt) (given2 : 0 ≤ x.toInt) :
    (twice x step).ifReturns fun r => r = true := by by_its_walk
theorem less_than_the_divisor (x y : BitVec 32) (given1 : 0 ≤ x.toInt) (given2 : x.toInt < y.toInt) : x.sdiv y = 0#32 ∧ x.srem y = x := by by_its_walk
#only_usual_axioms down_is_a_multiple down_twice less_than_the_divisor

/-! ### The code that .NET has for dates -/

def Compiled.year (n : BitVec 32) : Outcome (BitVec 32) := .value (Calendar.yearCode ((n.setWidth 64 % 3652059#64) * 864000000000#64))
def Compiled.month (n : BitVec 32) : Outcome (BitVec 32) := .value (Calendar.monthCode ((n.setWidth 64 % 3652059#64) * 864000000000#64))

theorem year_of_a_day (n : BitVec 32) : (year n).returns fun year => 1 ≤ year.toInt ∧ year.toInt ≤ 9999 := by by_its_walk
theorem month_of_a_day (n : BitVec 32) : (month n).returns fun month => 1 ≤ month.toInt ∧ month.toInt ≤ 12 := by by_its_walk
#only_usual_axioms year_of_a_day month_of_a_day

/-! ### Loops of which nobody knows how many rounds they make -/

/-- Counts up to `n`, and by two beside it. -/
def Compiled.up.loop1 (n i r : BitVec 32) : Outcome (Step (BitVec 32 × BitVec 32) (BitVec 32)) :=
  if i.slt n then .value (.next (i + 1#32, r + 2#32)) else .value (.done r)
def Compiled.up (n : BitVec 16) : Outcome (BitVec 32) :=
  loop (fun (s : BitVec 32 × BitVec 32) => Compiled.up.loop1 (n.setWidth 32) s.1 s.2) (0#32, 0#32)
theorem up_is_double (n : BitVec 16) : (up n).returns fun r => (r.toNat : Int) = 2 * (n.toNat : Int) := by by_its_walk

/-- The rest by seven, by taking seven away again and again. -/
def Compiled.weekday.loop1 (x : BitVec 32) : Outcome (Step (BitVec 32) (BitVec 32)) :=
  if x.slt 7#32 then .value (.done x) else .value (.next (x - 7#32))
def Compiled.weekday (x : BitVec 32) : Outcome (BitVec 32) := if x.slt 0#32 then .throws .argument else loop Compiled.weekday.loop1 x
theorem weekday_is_the_rest (x : BitVec 32) : (weekday x).ifReturns fun r => r = x.srem 7#32 := by by_its_walk

/-- Some working days later, in a loop with a loop in it. Day 0 is a Monday. -/
def Compiled.work.loop1.loop1 (x : BitVec 32) : Outcome (Step (BitVec 32) (BitVec 32)) :=
  let v1 : BitVec 32 := x + 1#32
  if (4#32).slt (v1.srem 7#32) then .value (.next v1) else .value (.done v1)
def Compiled.work.loop1 (n day : BitVec 32) : Outcome (Step (BitVec 32 × BitVec 32) (BitVec 32)) :=
  if (0#32).slt n then (loop Compiled.work.loop1.loop1 day).bind fun r => .value (.next (n - 1#32, r)) else .value (.done day)
def Compiled.work (day n : BitVec 32) : Outcome (BitVec 32) :=
  loop (fun (s : BitVec 32 × BitVec 32) => Compiled.work.loop1 s.1 s.2) (n, day)
def Compiled.workInParts (day : BitVec 16) (n m : BitVec 4) : Outcome Bool :=
  (Compiled.work (day.setWidth 32) (n.setWidth 32 + m.setWidth 32)).bind fun x =>
    (Compiled.work (day.setWidth 32) (n.setWidth 32)).bind fun y => (Compiled.work y (m.setWidth 32)).bind fun z => .value (decide (x = z))
theorem work_goes_on (day : BitVec 16) (n : BitVec 8) :
    (work (day.setWidth 32) (n.setWidth 32)).returns fun r => (day.toNat : Int) + n.toNat ≤ r.toNat := by by_its_walk
/-- Working days added in two parts lead to the same day as added at once. -/
theorem work_in_parts (day : BitVec 16) (n m : BitVec 4) : workInParts day n m = .value true := by by_its_walk
#only_usual_axioms up_is_double weekday_is_the_rest work_goes_on work_in_parts

/-- Euclid's way to a common divisor. No number in it only goes down when it is read with a sign. -/
def Compiled.euclid.loop1 (a b : BitVec 32) : Outcome (Step (BitVec 32 × BitVec 32) (BitVec 32)) :=
  if b = 0#32 then .value (.done a) else .value (.next (b, a % b))
def Compiled.euclid (a b : BitVec 32) : Outcome (BitVec 32) := loop (fun (s : BitVec 32 × BitVec 32) => Compiled.euclid.loop1 s.1 s.2) (a, b)
theorem euclid_is_some (a b : BitVec 32) (given1 : 0#32 < a) : (euclid a b).returns fun r => 1 ≤ (r.toNat : Int) := by by_its_walk
/-- The smaller one is taken from the larger one: only both together go down. -/
def Compiled.minus.loop1 (a b : BitVec 32) : Outcome (Step (BitVec 32 × BitVec 32) (BitVec 32)) :=
  if a = b then .value (.done a) else if a.slt b then .value (.next (a, b - a)) else .value (.next (a - b, b))
def Compiled.minus (a b : BitVec 32) : Outcome (BitVec 32) := loop (fun (s : BitVec 32 × BitVec 32) => Compiled.minus.loop1 s.1 s.2) (a, b)
theorem minus_is_some (a b : BitVec 16) : (minus (1#32 + a.setWidth 32) (1#32 + b.setWidth 32)).returns fun r => 1 ≤ r.toInt := by by_its_walk
/-- One bit less in each round. The count goes up by one, and that it has a limit is not seen, so the other number has to show that the loop ends. -/
def Compiled.ones.loop1 (n c : BitVec 32) : Outcome (Step (BitVec 32 × BitVec 32) (BitVec 32)) :=
  if n = 0#32 then .value (.done c) else .value (.next (n &&& (n - 1#32), c + 1#32))
def Compiled.ones (n : BitVec 32) : Outcome (BitVec 32) := loop (fun (s : BitVec 32 × BitVec 32) => Compiled.ones.loop1 s.1 s.2) (n, 0#32)
set_option Dotnet.walk.rounds true in
theorem ones_come_to_an_end (n : BitVec 32) : (ones n).returns fun _ => True := by by_its_walk
#only_usual_axioms euclid_is_some minus_is_some ones_come_to_an_end

/-- A loop with a loop in it that does not come to an end for 77. -/
def Compiled.stuck.loop1.loop1 (x : BitVec 32) : Outcome (Step (BitVec 32) (BitVec 32)) :=
  if x = 77#32 then .value (.next x) else .value (.done (x + 1#32))
def Compiled.stuck.loop1 (n x : BitVec 32) : Outcome (Step (BitVec 32) (BitVec 32)) :=
  if x.slt n then (loop Compiled.stuck.loop1.loop1 x).bind fun r => .value (.next r) else .value (.done x)
def Compiled.stuck (n : BitVec 8) : Outcome (BitVec 32) := loop (Compiled.stuck.loop1 (n.setWidth 32)) 0#32
/-- It throws after very many rounds. -/
def Compiled.late.loop1 (n x : BitVec 32) : Outcome (Step (BitVec 32) (BitVec 32)) :=
  if x = 200000#32 then .throws .overflow else if x.slt n then .value (.next (x + 1#32)) else .value (.done x)
def Compiled.late (n : BitVec 32) : Outcome (BitVec 32) := if n.slt 0#32 then .value 0#32 else loop (Compiled.late.loop1 n) 0#32

/-! ### What is false for one value or for a few -/

/-- error: left: -/
#guard_msgs (error, substring := true) in
example (x : BitVec 32) (given1 : 0 ≤ x.toInt) (given2 : x.toInt ≤ 10) : (half x).returns fun r => r.toInt < 5 := by by_its_walk
/-- error: it may throw -/
#guard_msgs (error, substring := true) in
example (x : BitVec 32) : (half x).returns fun r => r.slt 0#32 = false := by by_its_walk
/-- error: it may throw -/
#guard_msgs (error, substring := true) in
example (x : BitVec 32) : (tens x).returns fun r => r.srem 10#32 = 0#32 := by by_its_walk
/-- error: left: -/
#guard_msgs (error, substring := true) in
example (s : BitVec 32) (given1 : 0 ≤ s.toInt) : clock s = .value s := by by_its_walk
/-- error: left: -/
#guard_msgs (error, substring := true) in
example (x : BitVec 32) : (count x).returns fun r => r.toNat < 15 := by by_its_walk
/-- error: left: -/
#guard_msgs (error, substring := true) in
example (x : BitVec 32) (n : Nat) : (asked x n).ifReturns fun r => r.1.slt 7#32 := by by_its_walk
/-- error: left: -/
#guard_msgs (error, substring := true) in
example (x y : BitVec 32) (given1 : x.ult 100#32) (given2 : y.ult 101#32) : (x + y).ult 199#32 = true := by by_its_walk
/-- error: left: -/
#guard_msgs (error, substring := true) in
example (n : BitVec 32) : (year n).returns fun year => year.toInt ≤ 9998 := by by_its_walk
/-- error: left: -/
#guard_msgs (error, substring := true) in
example (x step : BitVec 32) : (down x step).ifReturns fun r => r = x := by by_its_walk
/-- error: left: -/
#guard_msgs (error, substring := true) in
example (x y : BitVec 32) (given1 : 0 ≤ x.toInt) (given2 : x.toInt ≤ y.toInt) (given3 : 0 < y.toInt) : x.srem y = x := by by_its_walk
/-- error: -/
#guard_msgs (error, substring := true) in
example (n : BitVec 16) : (up n).returns fun r => (r.toNat : Int) < 131070 := by by_its_walk
/-- error: -/
#guard_msgs (error, substring := true) in
example (n : BitVec 8) : (stuck n).returns fun r => (r.toNat : Int) = n.toNat := by by_its_walk
/-- error: -/
#guard_msgs (error, substring := true) in
set_option Dotnet.walk.rounds true in
example (a b : BitVec 16) : (minus (a.setWidth 32) (1#32 + b.setWidth 32)).returns fun _ => True := by by_its_walk
/-- error: -/
#guard_msgs (error, substring := true) in
example (a b : BitVec 32) : (euclid a b).returns fun r => 1 ≤ (r.toNat : Int) := by by_its_walk
/-- error: -/
#guard_msgs (error, substring := true) in
example (a b : BitVec 16) : (minus (1#32 + a.setWidth 32) (1#32 + b.setWidth 32)).returns fun r => 2 ≤ r.toInt := by by_its_walk
/-- error: -/
#guard_msgs (error, substring := true) in
example (n : BitVec 32) : (late n).returns fun _ => True := by by_its_walk
/-- error: -/
#guard_msgs (error, substring := true) in
example (day : BitVec 16) (n : BitVec 8) : (work (day.setWidth 32) (n.setWidth 32)).returns fun r => (r.toNat : Int) ≤ day.toNat + n.toNat + 2 * (n.toNat / 5) := by by_its_walk

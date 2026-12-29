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

/-- The first day of the year in which day `n` lies, as `DateTime` counts it. -/
def Compiled.newYear (n : BitVec 32) (later : BitVec 32) : Outcome (BitVec 32) :=
  let v1 : BitVec 32 := Calendar.yearCode ((n.setWidth 64 % 3000000#64) * 864000000000#64) + later - 1#32
  let v2 : BitVec 32 := v1 / 100#32
  .value (((v1 * 1461#32) / 4#32 - v2) + v2 / 4#32)
/-- The day in its year, for a day that is counted from the first of January. -/
def Compiled.firstDay (n : BitVec 32) : Outcome (BitVec 32) := (Compiled.newYear n 0#32).bind fun r => .value (Calendar.yearDayCode (r.setWidth 64 * 864000000000#64))
/-- Whether both days lie in the same year, and how far they are apart. -/
def Compiled.sameYear (n m : BitVec 32) : Outcome (BitVec 32) :=
  let v1 : BitVec 64 := n.setWidth 64 % 3652059#64
  let v2 : BitVec 64 := m.setWidth 64 % 3652059#64
  if Calendar.yearCode (v1 * 864000000000#64) = Calendar.yearCode (v2 * 864000000000#64) then .value (v2.setWidth 32 - v1.setWidth 32) else .value 0#32
theorem day_in_its_year (d : BitVec 64) : 1 ≤ (Calendar.yearDayCode d).toInt ∧ (Calendar.yearDayCode d).toInt ≤ 366 := by by_its_walk
theorem month_of_any_date (d : BitVec 64) : 1 ≤ (Calendar.monthCode d).toInt ∧ (Calendar.monthCode d).toInt ≤ 12 := by by_its_walk
theorem first_of_january (n : BitVec 32) : firstDay n = .value 1#32 := by by_its_walk
theorem new_year_is_before (n : BitVec 32) : (newYear n 0#32).returns fun r => (r.toNat : Int) ≤ n.toNat % 3000000 := by by_its_walk
theorem next_year_is_later (n : BitVec 32) : (newYear n 1#32).returns fun r => (n.toNat : Int) % 3000000 < r.toNat := by by_its_walk
theorem same_year_is_near (n m : BitVec 32) : (sameYear n m).returns fun r => -366 < r.toInt ∧ r.toInt < 366 := by by_its_walk
/-- Year, month and day in one number have the order of the days. -/
theorem order_of_dates (d e : BitVec 64) (given1 : (d &&& 4611686018427387903#64).ule (e &&& 4611686018427387903#64)) :
    ((Calendar.yearCode d * 100#32 + Calendar.monthCode d) * 100#32 + Calendar.dayCode d).toInt ≤ ((Calendar.yearCode e * 100#32 + Calendar.monthCode e) * 100#32 + Calendar.dayCode e).toInt := by by_its_walk
#only_usual_axioms year_of_a_day month_of_a_day day_in_its_year month_of_any_date first_of_january new_year_is_before next_year_is_later same_year_is_near order_of_dates

/-! ### Time spans below and above zero, `checked` subtraction, and shifts by a number that nobody knows -/

/-- The hours, minutes and seconds of a span, and the seconds that they are together. -/
def Compiled.span (s : BitVec 64) : Outcome (BitVec 64) :=
  let v1 : BitVec 64 := s.sdiv 3600#64
  let v2 : BitVec 64 := (s.sdiv 60#64).srem 60#64
  .value (((v1 * 60#64) + v2) * 60#64 + s.srem 60#64)
/-- A span without a day when it lies below zero. -/
def Compiled.lessADay (s : BitVec 64) : Outcome (BitVec 64) :=
  if s.slt 0#64 then (if s.ssubOverflow 86400#64 then .throws .overflow else .value (s - 86400#64)) else .value s
def Compiled.lessThan (x y : BitVec 32) : Outcome (BitVec 32) := if x.usubOverflow y then .throws .overflow else .value (x - y)
def Compiled.times (x y : BitVec 32) : Outcome (BitVec 32) := if x.umulOverflow y then .throws .overflow else .value (x * y)
theorem span_same (s : BitVec 64) : span s = .value s := by by_its_walk
theorem less_a_day (s : BitVec 64) (given1 : -9223372036854689408 ≤ s.toInt) : (lessADay s).returns fun r => r.toInt ≤ s.toInt := by by_its_walk
theorem less_than (x y : BitVec 32) (given1 : (x.toNat : Int) ≤ y.toNat) : (lessThan y x).returns fun r => (r.toNat : Int) + x.toNat = y.toNat := by by_its_walk
theorem times_ten (x : BitVec 32) : (times x 10#32).ifReturns fun r => (r.toNat : Int) = 10 * (x.toNat : Int) := by by_its_walk
theorem power_of_two (n : BitVec 32) : (0#32).slt (1#32 <<< (n % 31#32)) = true := by by_its_walk
theorem shifted_to_the_right (x n : BitVec 32) : (x >>> n).ule x = true := by by_its_walk
theorem shifted_with_its_sign (x n : BitVec 32) (given1 : x.slt 0#32) : (x.sshiftRight' (n &&& 31#32)).slt 0#32 = true := by by_its_walk
#only_usual_axioms span_same less_a_day less_than times_ten power_of_two shifted_to_the_right shifted_with_its_sign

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
example (d : BitVec 64) : (Calendar.yearDayCode d).toInt ≤ 365 := by by_its_walk
/-- error: left: -/
#guard_msgs (error, substring := true) in
example (d : BitVec 64) : (Calendar.yearCode d).toInt ≤ 9999 := by by_its_walk
/-- error: left: -/
#guard_msgs (error, substring := true) in
example (n m : BitVec 32) : (sameYear n m).returns fun r => r.toInt < 365 := by by_its_walk
/-- error: left: -/
#guard_msgs (error, substring := true) in
example (n : BitVec 32) : (newYear n 1#32).returns fun r => (r.toNat : Int) ≤ n.toNat % 3000000 + 365 := by by_its_walk
/-- error: left: -/
#guard_msgs (error, substring := true) in
example (s : BitVec 64) : s.sdiv 60#64 * 60#64 = s := by by_its_walk
/-- error: left: -/
#guard_msgs (error, substring := true) in
example (s : BitVec 64) : (0#64).sle (s.srem 60#64) = true := by by_its_walk
/-- error: it may throw -/
#guard_msgs (error, substring := true) in
example (s : BitVec 64) : (lessADay s).returns fun r => r.toInt ≤ s.toInt := by by_its_walk
/-- error: it may throw -/
#guard_msgs (error, substring := true) in
example (x y : BitVec 32) : (lessThan y x).returns fun _ => True := by by_its_walk
/-- error: it may throw -/
#guard_msgs (error, substring := true) in
example (x : BitVec 32) : (times x 2#32).returns fun _ => True := by by_its_walk
/-- error: left: -/
#guard_msgs (error, substring := true) in
example (n : BitVec 32) : (0#32).slt (1#32 <<< (n &&& 31#32)) = true := by by_its_walk
/-- error: left: -/
#guard_msgs (error, substring := true) in
example (x n : BitVec 32) : (x.sshiftRight' (n &&& 31#32)).sle x = true := by by_its_walk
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

/-! ### Common divisors -/

/-- The common divisor of two numbers, of which the smaller one goes first. -/
def Compiled.common.loop1 (a b : BitVec 32) : Outcome (Step (BitVec 32 × BitVec 32) (BitVec 32)) :=
  if b = 0#32 then .value (.done a) else if a.sdivOverflow b then .throws .overflow else .value (.next (b, a.srem b))
def Compiled.common (a b : BitVec 32) : Outcome (BitVec 32) := loop (fun (s : BitVec 32 × BitVec 32) => Compiled.common.loop1 s.1 s.2) (a, b)
/-- The common multiple. -/
def Compiled.multiple (a b : BitVec 32) : Outcome (BitVec 32) :=
  (Compiled.common a b).bind fun r => if r = 0#32 then .throws .divideByZero else if a.sdivOverflow r then .throws .overflow else .value (a.sdiv r * b)

namespace Compiled
theorem common_divides (a b : BitVec 16) : (common (1#32 + a.setWidth 32) (1#32 + b.setWidth 32)).returns fun r => (1#32 + a.setWidth 32).srem r = 0#32 := by by_its_walk
theorem multiple_turned (a b : BitVec 8) :
    ((multiple (1#32 + a.setWidth 32) (1#32 + b.setWidth 32)).bind fun r => (multiple (1#32 + b.setWidth 32) (1#32 + a.setWidth 32)).bind fun s => .value (decide (r = s))) = .value true := by by_its_walk
theorem by_itself (x y : BitVec 32) (given1 : 0 < x.toInt) (given2 : x = y) : x.sdiv y = 1#32 := by by_its_walk
#only_usual_axioms common_divides multiple_turned by_itself
/-- error: -/
#guard_msgs (error, substring := true) in
example (a b : BitVec 16) : ((common (a.setWidth 32) (b.setWidth 32)).bind fun r => (common (a.setWidth 32) (b.setWidth 32 + 1#32)).bind fun s => .value (decide (r = s))) = .value true := by by_its_walk
/-- error: -/
#guard_msgs (error, substring := true) in
example (a b : BitVec 16) : (common (1#32 + a.setWidth 32) (1#32 + b.setWidth 32)).returns fun r => (2#32 + a.setWidth 32).srem r = 0#32 := by by_its_walk
/-- error: -/
#guard_msgs (error, substring := true) in
example (x n : BitVec 16) (given1 : 0 < n.toInt) : ((x.signExtend 32) + n.signExtend 32).srem (n.signExtend 32) = (x.signExtend 32).srem (n.signExtend 32) := by by_its_walk
end Compiled

/-! ### Every input -/

/-- Neighbours differ in one bit. -/
def Compiled.gray (x : BitVec 32) : Outcome (BitVec 32) := .value (x ^^^ x.sshiftRight 1)
def Compiled.back.loop1 (x r : BitVec 32) : Outcome (Step (BitVec 32 × BitVec 32) (BitVec 32)) :=
  if x = 0#32 then .value (.done r) else .value (.next (x.sshiftRight 1, r ^^^ x))
def Compiled.back (x : BitVec 32) : Outcome (BitVec 32) := loop (fun (s : BitVec 32 × BitVec 32) => Compiled.back.loop1 s.1 s.2) (x, 0#32)
def Compiled.there_and_back (x : BitVec 32) : Outcome Bool :=
  (Compiled.gray x).bind fun g => (Compiled.back g).bind fun r => .value (decide (r = x))
def Compiled.byte_back (b : BitVec 8) (up : Bool) : Outcome Bool := Compiled.there_and_back (if up then 256#32 + b.setWidth 32 else b.setWidth 32)
/-- Of a longer number only the last figure is asked for. -/
def Compiled.figure_back (n : BitVec 16) : Outcome Bool := Compiled.there_and_back (77#32 + (n.setWidth 32).srem 10#32)
/-- Not so for one of the numbers. -/
def Compiled.but_one (b : BitVec 8) : Outcome Bool := if b = 201#8 then .value false else Compiled.byte_back b true
/-- Asks for the last figure, and once for more. -/
def Compiled.figure_and_more (n : BitVec 16) : Outcome Bool := if n = 1000#16 then .value false else Compiled.figure_back n
/-- Does not come to an end for 77. -/
def Compiled.stays (n : BitVec 8) : Outcome Bool := (Compiled.stuck n).bind fun _ => .value true
/-- Throws for one of the numbers. -/
def Compiled.throws_once (n : BitVec 8) : Outcome Bool := if n = 99#8 then .throws .overflow else Compiled.byte_back n false

namespace Compiled
theorem byte_back_holds (b : BitVec 8) (up : Bool) : byte_back b up = .value true := by by_its_walk
theorem figure_back_holds (n : BitVec 16) : figure_back n = .value true := by by_its_walk
#only_usual_axioms byte_back_holds figure_back_holds
/-- error: -/
#guard_msgs (error, substring := true) in
example (b : BitVec 8) : but_one b = .value true := by by_its_walk
/-- error: -/
#guard_msgs (error, substring := true) in
example (n : BitVec 16) : figure_and_more n = .value true := by by_its_walk
/-- error: -/
#guard_msgs (error, substring := true) in
example (n : BitVec 8) : stays n = .value true := by by_its_walk
/-- error: -/
#guard_msgs (error, substring := true) in
example (n : BitVec 8) : throws_once n = .value true := by by_its_walk
end Compiled

/-! ### Every input between limits that are given -/

def Compiled.factorial.loop1 (n : BitVec 32) (r : BitVec 64) : Outcome (Step (BitVec 32 × BitVec 64) (BitVec 64)) :=
  if (1#32).slt n then .value (.next (n - 1#32, r * n.signExtend 64)) else .value (.done r)
def Compiled.factorial (n : BitVec 32) : Outcome (BitVec 64) := loop (fun (s : BitVec 32 × BitVec 64) => Compiled.factorial.loop1 s.1 s.2) (n, 1#64)
/-- n! is n times the one before. From 21 on the numbers are too large. -/
def Compiled.grows (n : BitVec 32) : Outcome Bool :=
  (Compiled.factorial n).bind fun a => (Compiled.factorial (n - 1#32)).bind fun b => if b = 0#64 then .throws .divideByZero else .value (decide (a.sdiv b = n.signExtend 64) && decide (a.srem b = 0#64))
/-- k! divides n! for k up to n. -/
def Compiled.divides (n k : BitVec 32) : Outcome Bool :=
  (Compiled.factorial n).bind fun a => (Compiled.factorial k).bind fun b => if b = 0#64 then .throws .divideByZero else .value (decide (a.srem b = 0#64))

namespace Compiled
theorem grows_holds (n : BitVec 32) (given1 : 1 ≤ n.toInt) (given2 : n.toInt ≤ 20) : grows n = .value true := by by_its_walk
theorem grows_unsigned (n : BitVec 32) (given1 : 1 ≤ n.toNat) (given2 : n.toNat < 21) : grows n = .value true := by by_its_walk
theorem grows_from_below (n : BitVec 32) (given1 : -5 ≤ n.toInt) (given2 : n.toInt ≤ 20) (given3 : n.toInt ≠ 0) (given4 : 0 ≤ n.toInt) : grows n = .value true := by by_its_walk
theorem divides_holds (n k : BitVec 32) (given1 : 0 ≤ k.toInt) (given2 : k.toInt ≤ n.toInt) (given3 : n.toInt ≤ 20) (given4 : 0 ≤ n.toInt) (given5 : k.toInt ≤ 20) :
    divides n k = .value true := by by_its_walk
#only_usual_axioms grows_holds grows_unsigned grows_from_below divides_holds
/-- error: -/
#guard_msgs (error, substring := true) in
example (n : BitVec 32) (given1 : 1 ≤ n.toInt) (given2 : n.toInt ≤ 21) : grows n = .value true := by by_its_walk
/-- error: -/
#guard_msgs (error, substring := true) in
example (n : BitVec 32) (given1 : 0 ≤ n.toInt) (given2 : n.toInt ≤ 20) : grows n = .value true := by by_its_walk
/-- error: -/
#guard_msgs (error, substring := true) in
example (n k : BitVec 32) (given1 : 0 ≤ k.toInt) (given2 : n.toInt ≤ 20) (given3 : 0 ≤ n.toInt) (given4 : k.toInt ≤ 20) : divides n k = .value true := by by_its_walk
end Compiled

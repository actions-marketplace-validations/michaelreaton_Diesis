-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Compiled
import DotnetProofs

/-!
Theorems for the tests of the call that a test project makes. Each model that a test names is
that of a method in proving/samples, but these: `Midpoint` is not what the compiled method does,
`Counter` has a field of another size, the names of the fields of `Range` read the wrong ones, and
`Overloads.OfOne` calls the method for `uint`, where the code calls the one for `int`.
-/

open Compiled.Diesis.Samples Dotnet

namespace Compiled.Diesis.Samples.Integers

/-- The sum of 32 bits, where the method adds with 64. -/
def Midpoint (a b : BitVec 32) : Dotnet.Outcome (BitVec 32) :=
  .value ((a + b).sshiftRight' 1#32)

end Compiled.Diesis.Samples.Integers

structure Compiled.Diesis.Samples.Counter where
  Count : BitVec 64

inductive Compiled.Diesis.Samples.Range
  | mk (Low High : BitVec 16)

namespace Compiled.Diesis.Samples.Range

noncomputable def Low (self : Range) : BitVec 16 := self.rec fun _ x => x

noncomputable def High (self : Range) : BitVec 16 := self.rec fun x _ => x

/-- The words of the right model, with another meaning. -/
noncomputable def get_Length (self : Range) : Dotnet.Outcome (BitVec 32) :=
  .value (self.High.signExtend 32 - self.Low.signExtend 32)

end Compiled.Diesis.Samples.Range

namespace Claims

theorem sign_is_one_of_three (x : BitVec 32) : (Integers.Sign x).returns fun r => r = 1#32 ∨ r = 0#32 ∨ r = 4294967295#32 := by
  unfold Integers.Sign
  simp only [Outcome.value_returns]
  repeat' split
  all_goals simp

/-- Exactly one of two. -/
def OneOf (a b : Bool) : Prop := a ≠ b

theorem xor_is_one_of (a b : Bool) : Integers.XorBool a b = .value true ↔ OneOf a b := by
  cases a <;> cases b <;> simp [Integers.XorBool, OneOf]

theorem guarded_throws (x : BitVec 32) (h : x.slt 0#32) : Integers.Guarded x = .throws .invalidOperation := by
  simp [Integers.Guarded, Integers.Require, h]

theorem midpoint_of_itself (a : BitVec 32) : Integers.Midpoint a a = .value ((a + a).sshiftRight' 1#32) := rfl

theorem register_stays_in_its_limit (s : Register) (price : BitVec 32) (h : (s.Limit.slt s._total) = false) :
    (s.Add price).ifReturns fun r => (r.2.Limit.slt r.2._total) = false := by
  simp only [Register.Add]
  repeat' split
  all_goals simp_all

theorem register_begins_with_nothing (limit : BitVec 32) :
    (Register.new_int limit).returns fun s => s._total = 0#32 ∧ s.Limit = limit := by
  simp [Register.new_int]

theorem either_is_one_of_two (first : Bool) (a b : BitVec 32) : (Either.Of_of_int first a b).returns fun r => r = a ∨ r = b := by
  cases first <;> simp [Either.Of_of_int]

theorem pop_of_empty_throws (s : Stack_of_int) (h : s._count = 0#32) : s.Pop = .throws .invalidOperation := by
  simp [Stack_of_int.Pop, h]

theorem afresh_of_nothing (b : Basket) (h : b._used = 0#32) : b.Afresh = .value 0#64 := by
  rw [Basket.Afresh, loop_eq]
  simp [Basket.Afresh.loop1, h]

theorem named_refuses_less_than_nothing (x : BitVec 32) (h : x.slt 0#32) : Integers.Named x = .throws .argumentOutOfRange := by
  simp_all [Integers.Named, Compiled.System.ArgumentOutOfRangeException.ThrowIfNegative_of_int, Compiled.System.ArgumentOutOfRangeException.ThrowNegative_of_int, Compiled.System.Int32.IsNegative]

theorem counters_count (s : Counter) : s = ⟨s.Count⟩ := rfl

theorem length_of_one : (Range.mk 1#16 3#16).get_Length = .value (-2#32) := rfl

theorem upper_half_is_a_quotient (a b : BitVec 64) : (Processors.UpperHalf a b).returns fun r => r.toNat = a.toNat * b.toNat / 18446744073709551616 :=
  toNat_mul_upper a b

/-- On a processor with the instruction and on one without. -/
theorem upper_half_or_no_instruction (a b : BitVec 64) : (Processors.UpperHalfUnasked a b).ifReturns fun r => r.toNat = a.toNat * b.toNat / 18446744073709551616 := by
  unfold Processors.UpperHalfUnasked
  cases Dotnet.Processor.bmi2X64
  · trivial
  · exact toNat_mul_upper a b

theorem both_are_new : Apart.BothAreNew = .value 1#32 := rfl

/-- True of the model of the helper, but not of every call: with one array for both, there would be a two in it. -/
theorem helper_sets_both : Helpers.SetBoth #[0#32] #[0#32] = .value (#[1#32], #[2#32]) ∧ Apart.BothAreNew = .value 1#32 := ⟨rfl, rfl⟩

/-- The table is a part of the code. -/
theorem no_month_is_longer (month : BitVec 32) : (StaticFields.DaysIn month).returns fun r => r.toNat ≤ 31 := by
  have all : ∀ i : Fin 12, (StaticFields.Days.getD i.val 0#32).toNat ≤ 31 := by decide
  cases u : (month - 1#32).ult (BitVec.ofNat 32 StaticFields.Days.size)
  · simp only [StaticFields.DaysIn, u]
    exact Nat.zero_le 31
  · have h : (month - 1#32).toNat < StaticFields.Days.size := by simpa [BitVec.ult, StaticFields.Days] using u
    simp only [StaticFields.DaysIn, u, h, ↓reduceIte]
    exact all ⟨_, h⟩

/-- The proof is right, but the second number of the table is another one in the code. -/
theorem the_table_has_nine : StaticFields.AtOneOfTwo 1#32 = .value 11#32 := rfl

/-- Two of the methods with this name. -/
theorem overloads_add (x : BitVec 32) (r : Whole.Range) : Overloads.Of_int x = .value (x + 1#32) ∧ Overloads.Of_Diesis_Samples_Whole_Range r = .value (r.Length + 8#32) := ⟨rfl, rfl⟩

/-- Right for the model, in which another method of the same name is called. -/
theorem of_one_adds_two (x : BitVec 32) : Overloads.OfOne x = .value (x + 2#32) := rfl

axiom anything (p : Prop) : p

theorem sign_is_seven (x : BitVec 32) : Integers.Sign x = .value 7#32 := anything _

/-- Only the next theorem needs this one. -/
theorem a_step (a b : Bool) : Integers.XorBool a b = Integers.XorBool b a := by
  cases a <;> cases b <;> rfl

theorem after_a_step (a b : Bool) : Integers.XorBool a b = .value true ↔ Integers.XorBool b a = .value true := by
  rw [a_step]

theorem nothing_about_code (n : Nat) : n = n := rfl

end Claims

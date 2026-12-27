-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import DotnetBits
open Dotnet

/-!
What the library has for methods that call themselves, on models as they are written for such methods: against a loop, against another one, and a claim by induction.
Nothing is exported from here. The script that makes the exports compiles this file with every version of Lean.
-/
set_option linter.unusedSimpArgs false

namespace Recursions

def Gcd.itself (self : BitVec 32 × BitVec 32 → Outcome (BitVec 32)) (a b : BitVec 32) : Outcome (BitVec 32) :=
  if b = 0#32 then .value a else if a.sdivOverflow b then .throws .overflow else self (b, a.srem b)

def Gcd (a b : BitVec 32) : Outcome (BitVec 32) := recursion (fun self (s : BitVec 32 × BitVec 32) => Gcd.itself self s.1 s.2) (a, b)

def Gcd2.loop1 (b a : BitVec 32) : Outcome (Step (BitVec 32 × BitVec 32) (BitVec 32)) :=
  if b = 0#32 then .value (.done a) else if a.sdivOverflow b then .throws .overflow else .value (.next (a.srem b, b))

def Gcd2 (a b : BitVec 32) : Outcome (BitVec 32) := loop (fun (s : BitVec 32 × BitVec 32) => Gcd2.loop1 s.1 s.2) (b, a)

theorem gcds a b : Gcd a b = Gcd2 a b := by
  simp only [Gcd, Gcd2, Outcome.value_bind, Outcome.throws_bind]
  refine recursion_as_loop (fun (s : BitVec 32 × BitVec 32) => (s.2, s.1)) ?_ _
  intro self next same s
  simp only [Gcd.itself, Gcd2.loop1, same, Outcome.value_bind, Outcome.throws_bind, Outcome.bind_ite] <;> (repeat' split) <;> simp_all

theorem gcds_turned a b : Gcd2 a b = Gcd a b := by
  simp only [Gcd, Gcd2, Outcome.value_bind, Outcome.throws_bind]
  symm
  refine recursion_as_loop (fun (s : BitVec 32 × BitVec 32) => (s.2, s.1)) ?_ _
  intro self next same s
  simp only [Gcd.itself, Gcd2.loop1, same, Outcome.value_bind, Outcome.throws_bind, Outcome.bind_ite] <;> (repeat' split) <;> simp_all

def Gcd3.itself (self : BitVec 32 × BitVec 32 → Outcome (BitVec 32)) (a b : BitVec 32) : Outcome (BitVec 32) :=
  if b ≠ 0#32 then (if a.sdivOverflow b then .throws .overflow else self (b, a.srem b)) else .value a

def Gcd3 (a b : BitVec 32) : Outcome (BitVec 32) := recursion (fun self (s : BitVec 32 × BitVec 32) => Gcd3.itself self s.1 s.2) (a, b)

theorem three a b : Gcd a b = Gcd3 a b := by
  simp only [Gcd, Gcd3, Outcome.value_bind, Outcome.throws_bind]
  refine recursion_same ?_ _
  intro self s
  simp only [Gcd.itself, Gcd3.itself, Outcome.value_bind, Outcome.throws_bind, Outcome.bind_ite] <;> (repeat' split) <;> simp_all
/-- One call of the sum of the numbers up to n. -/
def Total.itself (self : BitVec 8 → Outcome (BitVec 32)) (n : BitVec 8) : Outcome (BitVec 32) :=
  let v := n.setWidth 32
  if v = 0#32 then .value 0#32 else (self ((v - 1#32).setWidth 8)).bind fun r => .value (v + r)

def Total (n : BitVec 8) : Outcome (BitVec 32) := recursion Total.itself n

theorem total (n : BitVec 8) : (Total n).returns fun r => 2 * r.toNat = n.toNat * (n.toNat + 1) := by
  refine recursion_returns (claim := fun (n : BitVec 8) (r : BitVec 32) => 2 * r.toNat = n.toNat * (n.toNat + 1)) (by unfold Total.itself; only_calls) (fun _ => True) (·.toNat) ?_ n trivial
  intro self n _ inside
  have small := n.isLt
  unfold Total.itself
  dsimp only
  split
  · next h =>
    have : n.toNat = 0 := by have := congrArg BitVec.toNat h; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this; omega
    simp [this]
  · next h =>
    have some : n.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq (by simp [e]))
    have before : ((n.setWidth 32 - 1#32).setWidth 8).toNat = n.toNat - 1 := by simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    rw [Outcome.bind_returns]
    refine Outcome.returns_mono (inside _ trivial (by omega)) ?_
    intro r hr
    rw [before] at hr
    simp only [Outcome.value_returns]
    obtain ⟨k, e⟩ : ∃ k, n.toNat = k + 1 := ⟨n.toNat - 1, by omega⟩
    rw [e, Nat.add_sub_cancel] at hr
    have most : k * (k + 1) ≤ 255 * 256 := Nat.mul_le_mul (by omega) (by omega)
    have next : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by simp only [Nat.mul_add, Nat.add_mul]; omega
    rw [BitVec.toNat_add, BitVec.toNat_setWidth, e, next]
    omega

end Recursions

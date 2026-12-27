-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Rules
open Dotnet
open Compiled.Diesis.Largo (ValueNode ValueTable CodeNode Evaluation)

/-!
What the operations give is what Lean's operations on numbers give.
-/

namespace Machine
variable {P : List Code} {m : Mach}

set_option allowUnsafeReducibility true in
attribute [local irreducible] Array.getD

theorem of_returns {α : Type} {x : Outcome α} {claim : α → Prop} (h : x.returns claim) : x.ifReturns claim := by cases x <;> first | exact h | trivial

theorem toInt32_is {n : BigInteger} {a : Nat} (h : n.value = a) : (BigInteger.toInt32 n).ifReturns fun r => r.toNat = a ∧ a < 2 ^ 31 := by
  simp only [BigInteger.toInt32, BigInteger.toSigned, h]
  split
  case isFalse => trivial
  rename_i fits
  have small : a < 2 ^ 31 := by have := fits.2; simp at this; omega
  refine ⟨?_, small⟩
  rw [BitVec.toNat_ofInt]; omega

theorem length_is {n : BigInteger} {a : Nat} (h : n.value = a) : (BigInteger.getBitLength n).toNat = (if a = 0 then 0 else a.log2 + 1) ∧ a.log2 < 2147483584 := by
  have fits := n.fits
  simp only [BigInteger.Fits, h, Int.natAbs_natCast] at fits
  refine ⟨?_, fits⟩
  simp only [BigInteger.getBitLength, BigInteger.bitLength, h, Int.natAbs_natCast, BitVec.toNat_ofNat]
  split
  · split <;> split <;> omega
  · omega

theorem slt64 {x y : BitVec 64} (hx : x.toNat < 2 ^ 63) (hy : y.toNat < 2 ^ 63) : x.slt y = decide (x.toNat < y.toNat) := by
  rw [Bool.eq_iff_iff, BitVec.slt_iff_toInt_lt, decide_eq_true_eq, BitVec.toInt_eq_toNat_of_lt (by omega), BitVec.toInt_eq_toNat_of_lt (by omega)]
  omega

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

theorem calculate_is (op : BitVec 32) {one two : BigInteger} {a b : Nat} (h1 : one.value = a) (h2 : two.value = b) :
    (Compiled.Diesis.Largo.Machine.Calculate op one two).ifReturns fun r => ∀ k : Nat, r.value = k → ∃ p, primAt op.toNat = some p ∧ p.Gives [.num a, .num b] (.num k) := by
  have ⟨len1, _⟩ := length_is h1
  have ⟨len2, _⟩ := length_is h2
  simp only [Compiled.Diesis.Largo.Machine.Calculate, Outcome.bind_ifReturns, fits_iff]
  intro lengths
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, Bool.or_eq_false_iff] at lengths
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
    simp only [Outcome.bind_ifReturns, fits_iff]
    refine Outcome.ifReturns_mono (toInt32_is h2) fun r ⟨e, small⟩ ok => ?_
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
  by_cases o : op = 15#32
  · subst o; rw [ite_eq_left rfl]
    simp only [Outcome.bind_ifReturns, fits_iff]
    refine Outcome.ifReturns_mono (toInt32_is h2) fun r ⟨e, small⟩ ok => ?_
    have bound : b ≤ 2 ^ 29 := by
      rw [slt_of (by decide) (by omega)] at ok; simp at ok; omega
    simp only [BigInteger.shl]
    rw [ite_eq_right (by rw [BitVec.toInt_eq_toNat_cond]; omega)]
    have := BigInteger.shiftUp_returns (a := one) (n := r.toNat) (by rw [h1, e]; simp; omega)
    refine Outcome.ifReturns_mono (of_returns this) fun r' e' k hk => ⟨_, rfl, ?_⟩
    have : k = Nat.shiftLeft a b := by
      rw [hk, h1, e] at e'
      rw [show Nat.shiftLeft a b = a <<< b from rfl, Nat.shiftLeft_eq]; exact_mod_cast e'
    subst this; exact .shl a b
  · rw [ite_eq_right o]; clear o
    simp only [Outcome.bind_ifReturns, fits_iff, decide_eq_true_eq]
    intro o; subst op
    refine Outcome.ifReturns_mono (toInt32_is h2) fun r ⟨e, small⟩ => ?_
    simp only [BigInteger.shr]
    rw [ite_eq_right (by rw [BitVec.toInt_eq_toNat_cond]; omega)]
    intro k hk
    refine ⟨_, rfl, ?_⟩
    rw [BigInteger.value_shiftDown, h1, e] at hk
    have : k = Nat.shiftRight a b := by
      rw [show Nat.shiftRight a b = a >>> b from rfl, Nat.shiftRight_eq_div_pow]; exact_mod_cast hk.symm
    subst this; exact .shr a b

/-- What an operation leaves behind: more values, one of them its result. -/
def Result (m : Mach) (op : BitVec 32) (args : List Val) (r : BitVec 32 × Mach) : Prop :=
  ∃ t v p, r.2 = { m with _values := t } ∧ GivesValue m._values (r.1, t) v ∧ primAt op.toNat = some p ∧ p.Gives args v

theorem truth_gives (good : Good P m) (b : Bool) : (m.Truth b).ifReturns fun r => ∃ t, r.2 = { m with _values := t } ∧ GivesValue m._values (r.1, t) (.bool b) := by
  simp only [Compiled.Diesis.Largo.Machine.Truth, Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (nothing_gives good.values) fun ⟨i, t⟩ g => ?_
  refine Outcome.ifReturns_mono (tree_gives g.good _ _) fun ⟨j, u⟩ ⟨_, vs, a, g'⟩ => ⟨u, rfl, g'.good, g.keeps.trans g'.keeps, ?_⟩
  cases a.at.same g.is
  have := g'.is
  cases b <;> exact this

theorem number_result (good : Good P m) (n : BigInteger) (op : BitVec 32) (args : List Val) (h : ∀ k : Nat, n.value = k → ∃ p, primAt op.toNat = some p ∧ p.Gives args (.num k)) :
    ((m._values.Number n).bind fun r => .value (r.1, { m with _values := r.2 })).ifReturns (Result m op args) := by
  rw [Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (number_gives good.values n) fun ⟨i, t⟩ ⟨k, e, g⟩ => ?_
  obtain ⟨p, hp, hg⟩ := h k e
  exact ⟨t, _, p, rfl, g, hp, hg⟩

theorem resultOfOne (good : Good P m) (op first : BitVec 32) {a : Val} (ha : At m._values._nodes first a) : (m.ResultOfOne op first).ifReturns (Result m op [a]) := by
  obtain ⟨n, e, is⟩ := ha
  have inside := (Array.getElem?_eq_some_iff.mp e).1
  have e' := getElem?_of_getD inside { Kind := 0#32, First := 0#32, Second := 0#32, Number := BigInteger.of 0 }
  rw [e] at e'
  have zero : (BigInteger.of 0).value = (0 : Nat) := by decide
  simp only [Compiled.Diesis.Largo.Machine.ResultOfOne, ValueTable.Node]
  rw [ite_eq_left inside]
  simp only [Outcome.bind_ifReturns, Outcome.value_ifReturns]
  rw [← Option.some.inj e']
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, k⟩ := h
    refine number_result good _ 18#32 _ fun k' hk => ⟨.tag, rfl, ?_⟩
    have : k' = 0 := by omega
    subst this
    cases is with
    | @number _ q _ _ => exact .tag (.num q)
    | _ => simp_all
  split
  · rename_i _ o
    try simp only [decide_eq_true_eq] at o
    subst o
    simp only [fits_iff, decide_eq_true_eq, Outcome.bind_ifReturns]
    intro k
    refine BigInteger.checked_ifReturns fun s hs => ?_
    rw [← Outcome.bind_ifReturns]
    refine number_result good _ 18#32 _ fun k' hk => ⟨.tag, rfl, ?_⟩
    cases is with
    | @tree _ _ vs _ small _ _ _ =>
      have : k' = n.First.toNat + 1 := by
        rw [hk, BigInteger.value_ofInt64, BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_eq_toNat_of_lt (by omega), show (BigInteger.of 1).value = 1 from by decide] at hs
        omega
      subst this; exact .tag (.con n.First.toNat vs)
    | _ => simp_all
  · simp only [fits_iff, decide_eq_true_eq, Outcome.bind_ifReturns]
    intro k
    cases is with
    | @number _ q _ hq =>
      split
      · rename_i o; subst o
        exact ⟨m._values, _, .asNumber, rfl, ⟨good.values, List.prefix_refl _, n, e, .number k hq⟩, rfl, .asNumber q⟩
      · simp only [fits_iff, decide_eq_true_eq, Outcome.bind_ifReturns]
        intro o; subst o
        have ⟨len, small⟩ := length_is hq
        split
        · rename_i z
          simp only [BigInteger.eq, decide_eq_true_eq] at z
          refine number_result good _ 17#32 _ fun k' hk => ⟨.log, rfl, ?_⟩
          have h1 : k' = 0 := by omega
          have h2 : q = 0 := by omega
          subst h1; subst h2; exact .log 0
        · rename_i z
          simp only [BigInteger.eq, decide_eq_true_eq] at z
          refine number_result good _ 17#32 _ fun k' hk => ⟨.log, rfl, ?_⟩
          have : k' = q.log2 := by
            rw [ite_eq_right (by omega)] at len
            have l : (BigInteger.getBitLength n.Number - 1#64).toNat = q.log2 := by rw [BitVec.toNat_sub, len]; simp; omega
            rw [BigInteger.value_ofInt64, BitVec.toInt_eq_toNat_of_lt (by omega), l] at hk
            omega
          subst this; exact .log q
    | _ => simp_all

/-- What a search for a difference says, when it says that there is one. -/
theorem isDifferent (m : Mach) (first second : BitVec 32) {a b : Val} (ha : At m._values._nodes first a) (hb : At m._values._nodes second b) :
    (m.IsDifferent first second).ifReturns fun r => r = true → a ≠ b := by
  simp only [Compiled.Diesis.Largo.Machine.IsDifferent]
  refine loop_ifReturns (fun s => ∃ x y, At m._values._nodes s.1 x ∧ At m._values._nodes s.2 y ∧ (x ≠ y → a ≠ b)) ⟨a, b, ha, hb, id⟩ ?_
  rintro ⟨i, j⟩ ⟨x, y, ⟨n, e, is⟩, ⟨k, f, js⟩, imp⟩
  simp only at e f
  have hn := (Array.getElem?_eq_some_iff.mp e).1
  have hk := (Array.getElem?_eq_some_iff.mp f).1
  have e' := getElem?_of_getD hn { Kind := 0#32, First := 0#32, Second := 0#32, Number := BigInteger.of 0 }
  have f' := getElem?_of_getD hk { Kind := 0#32, First := 0#32, Second := 0#32, Number := BigInteger.of 0 }
  rw [e] at e'; rw [f] at f'
  simp only [Compiled.Diesis.Largo.Machine.IsDifferent.loop1]
  split
  · simp only [Outcome.value_ifReturns]; intro h; cases h
  simp only [ValueTable.Node]
  rw [ite_eq_left hn, ite_eq_left hk]
  simp only [Outcome.bind_ifReturns, Outcome.value_ifReturns]
  rw [← Option.some.inj e', ← Option.some.inj f']
  split
  · rename_i same
    split
    · rename_i k0
      simp only [Outcome.value_ifReturns]
      intro h
      refine imp ?_
      have k1 : k.Kind = 0#32 := same ▸ (by simpa using k0)
      cases is <;> first | (simp_all; done) | skip
      cases js <;> first | (simp_all; done) | skip
      rename_i p _ q _
      rintro ⟨⟩
      simp_all [BigInteger.eq]
    split
    · simp only [Outcome.value_ifReturns]; intro h; cases h
    split
    · rename_i h
      simp only [Outcome.value_ifReturns]
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at h
      obtain ⟨k1, ne⟩ := h
      intro _
      refine imp ?_
      have k2 : k.Kind = 1#32 := same ▸ k1
      cases is <;> first | (simp_all; done) | skip
      cases js <;> first | (simp_all; done) | skip
      intro h; injection h with h _
      exact ne (BitVec.eq_of_toNat_eq h)
    · rename_i not0 not2 h
      simp only [Outcome.value_ifReturns]
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, not_and, Decidable.not_not] at h not2
      cases is with
      | number => simp_all
      | nothing => simp_all
      | tree k1 _ g1 z1 i1 =>
        have k2 : k.Kind = 1#32 := same ▸ k1
        have first := h k1
        cases js with
        | tree _ _ g2 z2 i2 =>
          simp only [k1]
          refine ⟨_, _, ⟨_, g1, i1⟩, ⟨_, g2, i2⟩, fun ne => imp fun h => ne ?_⟩
          injection h with _ h; rw [h]
        | _ => simp_all
      | listed k1 g1 i1 g2 z2 i2 =>
        have k2 : k.Kind = 3#32 := same ▸ k1
        cases js with
        | listed _ g3 i3 g4 z4 i4 =>
          by_cases eq : n.First = k.First
          · simp only [k1, eq]
            refine ⟨_, _, ⟨_, g2, i2⟩, ⟨_, g4, i4⟩, fun ne => imp fun h => ne ?_⟩
            injection h with _ h; injection h with _ h; rw [h]
          · simp only [k1, eq]
            refine ⟨_, _, ⟨_, g1, i1⟩, ⟨_, g3, i3⟩, fun ne => imp fun h => ne ?_⟩
            injection h with _ h; injection h
        | _ => simp_all
  · rename_i differ
    simp only [Outcome.value_ifReturns]
    intro h
    refine imp ?_
    cases is <;> cases js <;> simp_all

/-- The part of a tree. -/
theorem part_is (good : Good P m) (tree : BitVec 32) (place : BigInteger) {a : Val} (ha : At m._values._nodes tree a) {i : Nat} (hi : place.value = i) :
    (m.Part tree place).ifReturns fun r => ∃ v, At m._values._nodes r v ∧ i < a.args.length ∧ v = a.part i := by
  simp only [Compiled.Diesis.Largo.Machine.Part, Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (get_tree good tree) fun t ⟨_, vs, h, l⟩ => ?_
  cases ha.same h
  refine Outcome.ifReturns_mono (toInt32_is hi) fun r ⟨e, small⟩ => ?_
  have post : ∀ v, vs[i]? = some v → i < (Val.con t.First.toNat vs).args.length ∧ v = (Val.con t.First.toNat vs).part i := by
    intro v h; simp only [Val.args, Val.part]
    have := (List.getElem?_eq_some_iff.mp h).1
    exact ⟨this, by rw [List.getD_eq_getElem?_getD, h]; rfl⟩
  refine loop_ifReturns (fun s => s.1.toNat < 2 ^ 31 ∧ ∃ ws, At m._values._nodes s.2 (.con 0 ws) ∧ ws[s.1.toNat]? = vs[i]?) ⟨by simp only [e]; exact small, vs, l.at, by simp only [e]⟩ ?_
  rintro ⟨left, rest⟩ ⟨small', ws, hw, same⟩
  simp only at small' hw same
  simp only [Compiled.Diesis.Largo.Machine.Part.loop1]
  split
  · rename_i some
    rw [slt_of (by decide) small'] at some; simp only [BitVec.toNat_ofNat, Nat.zero_mod, decide_eq_true_eq] at some
    simp only [Outcome.bind_ifReturns]
    refine Outcome.ifReturns_mono (get_listed good rest) fun k ⟨v, us, a1, a2, a3⟩ => ?_
    cases hw.same a1
    have next : (left - 1#32).toNat = left.toNat - 1 := by rw [BitVec.toNat_sub]; simp; omega
    refine ⟨by simp only [next]; omega, us, a3.at, ?_⟩
    rw [← same]; simp only [next]
    rw [show left.toNat = (left.toNat - 1) + 1 by omega]; simp
  · rename_i none
    rw [slt_of (by decide) small'] at none; simp only [BitVec.toNat_ofNat, Nat.zero_mod, decide_eq_true_eq] at none
    simp only [Outcome.bind_ifReturns]
    refine Outcome.ifReturns_mono (get_listed good rest) fun k ⟨v, us, a1, a2, a3⟩ => ?_
    cases hw.same a1
    have : left.toNat = 0 := by omega
    rw [this] at same
    exact ⟨v, a2, post v same.symm⟩

theorem firstPart_is (good : Good P m) (i : BitVec 32) : (m.GetFirstPart i).ifReturns fun j => ∃ v, At m._values._nodes i v ∧ At m._values._nodes j (v.part 0) := by
  simp only [Compiled.Diesis.Largo.Machine.GetFirstPart, Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (get_tree good i) fun t ⟨_, vs, h, l⟩ => ?_
  refine Outcome.ifReturns_mono (get_listed good t.Second) fun k ⟨v, us, a1, a2, _⟩ => ?_
  cases l.at.same a1
  exact ⟨_, h, a2⟩

/-- The search by a key. -/
theorem find_is (good : Good P m) (list key : BitVec 32) {l k : Val} (hl : At m._values._nodes list l) (hk : At m._values._nodes key k) :
    (m.Find list key).ifReturns fun r => ∃ t v, r.2 = { m with _values := t } ∧ GivesValue m._values (r.1, t) v ∧ FindIn k l v := by
  simp only [Compiled.Diesis.Largo.Machine.Find, Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (get_tree good list) fun t ⟨small, vs, h, hs⟩ => ?_
  cases hl.same h
  refine loop_ifReturns (fun s => ∃ us, ListAt m._values._nodes s.2 us ∧ ∀ w, FindIn k (.con s.1.toNat us) w → FindIn k (.con t.First.toNat vs) w) ⟨vs, hs, fun _ => id⟩ ?_
  rintro ⟨first, second⟩ ⟨us, hu, imp⟩
  simp only at hu imp
  simp only [Compiled.Diesis.Largo.Machine.Find.loop1]
  split
  · rename_i zero; subst zero
    simp only [Outcome.bind_ifReturns]
    refine Outcome.ifReturns_mono (get_nothing m second) fun _ none => ?_
    cases hu.at.same none
    refine Outcome.ifReturns_mono (nothing_gives good.values) fun ⟨i, t1⟩ g => ?_
    refine Outcome.ifReturns_mono (tree_gives g.good _ _) fun ⟨j, t2⟩ ⟨_, ws, a, g'⟩ => ?_
    cases a.at.same g.is
    exact ⟨t2, _, rfl, ⟨g'.good, g.keeps.trans g'.keeps, g'.is⟩, imp _ .none⟩
  · simp only [Outcome.bind_ifReturns, fits_iff, decide_eq_true_eq]
    intro one; subst one
    refine Outcome.ifReturns_mono (get_listed good second) fun p ⟨x, xs, a1, a2, a3⟩ => ?_
    cases hu.at.same a1
    refine Outcome.ifReturns_mono (get_listed good p.Second) fun q ⟨y, ys, b1, b2, b3⟩ => ?_
    cases a3.at.same b1
    refine Outcome.ifReturns_mono (get_nothing m q.Second) fun _ none => ?_
    cases b3.at.same none
    refine Outcome.ifReturns_mono (firstPart_is good p.First) fun i ⟨x', c1, c2⟩ => ?_
    cases a2.same c1
    refine Outcome.ifReturns_mono (firstPart_is good i) fun name ⟨x', d1, d2⟩ => ?_
    cases c2.same d1
    split
    · rename_i same; subst same
      have eq : x.key = k := d2.same hk
      simp only [Outcome.bind_ifReturns]
      refine Outcome.ifReturns_mono (nothing_gives good.values) fun ⟨i, t1⟩ g => ?_
      refine Outcome.ifReturns_mono (listed_gives g.good _ _) fun ⟨j, t2⟩ ⟨z, ws, a, b, g'⟩ => ?_
      cases a.same (a2.more g.keeps); cases b.at.same g.is
      refine Outcome.ifReturns_mono (tree_gives g'.good _ _) fun ⟨j', t3⟩ ⟨_, ws, a', g''⟩ => ?_
      cases a'.at.same g'.is
      exact ⟨t3, _, rfl, ⟨g''.good, (g.keeps.trans g'.keeps).trans g''.keeps, g''.is⟩, imp _ (.here x y eq)⟩
    · simp only [Outcome.bind_ifReturns, fits_iff]
      refine Outcome.ifReturns_mono (isDifferent m name key d2 hk) fun r differ yes => ?_
      refine Outcome.ifReturns_mono (get_tree good q.First) fun z ⟨_, zs, e1, e2⟩ => ?_
      cases b2.same e1
      exact ⟨zs, e2, fun w h => imp w (.next x _ w (differ yes) h)⟩

theorem result_is (good : Good P m) (op first second : BitVec 32) {a b : Val} (ha : At m._values._nodes first a) (hb : At m._values._nodes second b) (there : second.slt 0#32 = false) :
    (m.Result op first second).ifReturns (Result m op [a, b]) := by
  simp only [Compiled.Diesis.Largo.Machine.Result]
  rw [ite_eq_right (by simp [there])]
  by_cases o : op = 0#32
  · subst o; rw [ite_eq_left rfl]
    split
    · rename_i same; subst same
      cases ha.same hb
      exact Outcome.ifReturns_mono (truth_gives good true) fun r ⟨t, e, g⟩ => ⟨t, _, .eq, e, g, rfl, .same a⟩
    · simp only [Outcome.bind_ifReturns, fits_iff]
      refine Outcome.ifReturns_mono (isDifferent m first second ha hb) fun r h yes => ?_
      exact Outcome.ifReturns_mono (truth_gives good false) fun r ⟨t, e, g⟩ => ⟨t, _, .eq, e, g, rfl, .other a b (h yes)⟩
  rw [ite_eq_right o]; clear o
  by_cases o : op = 19#32
  · subst o; rw [ite_eq_left rfl]
    simp only [Outcome.bind_ifReturns]
    refine Outcome.ifReturns_mono (get_number good second) fun n ⟨k, e, h⟩ => ?_
    cases hb.same h
    exact Outcome.ifReturns_mono (part_is good first n.Number ha e) fun r ⟨v, h', l, eq⟩ => ⟨m._values, v, .part, rfl, ⟨good.values, List.prefix_refl _, h'⟩, rfl, eq ▸ .part a k l⟩
  rw [ite_eq_right o]; clear o
  by_cases o : op = 21#32
  · subst o; rw [ite_eq_left rfl]
    exact Outcome.ifReturns_mono (find_is good first second ha hb) fun r ⟨t, v, eq, g, h⟩ => ⟨t, v, .find, eq, g, rfl, .find a b v h⟩
  rw [ite_eq_right o]; clear o
  simp only [Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (get_number good first) fun n ⟨i, e, h⟩ => ?_
  cases ha.same h
  refine Outcome.ifReturns_mono (get_number good second) fun k ⟨j, f, h'⟩ => ?_
  cases hb.same h'
  by_cases o : op = 6#32
  · subst o; rw [ite_eq_left rfl]
    refine Outcome.ifReturns_mono (truth_gives good _) fun r ⟨t, eq, g⟩ => ⟨t, _, .lt, eq, g, rfl, ?_⟩
    have : BigInteger.lt n.Number k.Number = decide (i < j) := by simp [BigInteger.lt, e, f]
    rw [this]; exact .lt i j
  rw [ite_eq_right o]; clear o
  by_cases o : op = 7#32
  · subst o; rw [ite_eq_left rfl]
    refine Outcome.ifReturns_mono (truth_gives good _) fun r ⟨t, eq, g⟩ => ⟨t, _, .le, eq, g, rfl, ?_⟩
    have : (!BigInteger.lt k.Number n.Number) = decide (i ≤ j) := by simp [BigInteger.lt, e, f, ← decide_not]
    rw [this]; exact .le i j
  rw [ite_eq_right o]
  rw [Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (calculate_is op e f) fun s hs => ?_
  exact number_result good s op _ hs

theorem operateGives (good : Good P m) (c x : BitVec 32) : (m.OperateGives c x).ifReturns (Keeps P m) := by
  simp only [Compiled.Diesis.Largo.Machine.OperateGives, Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (get_code good c _) fun n ⟨d, e, k, is⟩ => ?_
  split
  case isFalse => trivial
  rename_i hx
  simp only [Outcome.bind_ifReturns, fits_iff, decide_eq_true_eq]
  obtain ⟨r1, c1, v1, l1, d1, w1, g1⟩ := get_fact good hx { Locals := 0#32, Code := 0#32, Value := 0#32 }
  revert l1 d1 w1
  generalize Array.getD _ (BitVec.toNat _) _ = f1
  intro l1 d1 w1 fit
  rw [fit] at d1
  refine Outcome.ifReturns_mono (get_listed good f1.Value) fun q ⟨a, vs, h, h1, h2⟩ => ?_
  cases w1.same h
  have last : ∀ {args : List Val} (r : BitVec 32 × Mach), Gives P r1 c1 (.con 0 args) → Result m n.First args r → (Compiled.Diesis.Largo.Machine.State r.2 f1.Locals c r.1).ifReturns (Keeps P m) := by
    rintro args ⟨i, m'⟩ g ⟨t, v, p, rfl, gv, hp, hg⟩
    obtain ⟨cs, rfl, p1⟩ := is_prim is k hp
    cases d1.same p1
    exact state_after good gv l1 ⟨n, e, is⟩ (g.prim hg)
  obtain ⟨s, es, z, js⟩ := h2
  have inside := (Array.getElem?_eq_some_iff.mp es).1
  have e' := getElem?_of_getD inside { Kind := 0#32, First := 0#32, Second := 0#32, Number := BigInteger.of 0 }
  rw [es] at e'
  simp only [ValueTable.Node]
  rw [ite_eq_left inside]
  simp only [Outcome.value_ifReturns]
  rw [← Option.some.inj e']
  split
  · rename_i k3
    try simp only [decide_eq_true_eq] at k3
    simp only [Outcome.bind_ifReturns]
    refine Outcome.ifReturns_mono (get_nothing m s.Second) fun _ none => ?_
    obtain ⟨b, ws, eq, hb, hl⟩ := is_first js k3
    cases eq
    cases hl.at.same none
    have few := good.values.few
    have small : s.First.toNat < 2 ^ 31 := by obtain ⟨_, i, _⟩ := hb; have := (Array.getElem?_eq_some_iff.mp i).1; omega
    refine Outcome.ifReturns_mono (result_is good n.First q.First s.First h1 hb (by rw [slt_of small (by decide)]; simp)) fun r hr => last r g1 hr
  · rename_i k3
    try simp only [decide_eq_true_eq] at k3
    cases is_nothing js (z.resolve_right k3)
    simp only [Outcome.bind_ifReturns, Compiled.Diesis.Largo.Machine.Result]
    rw [ite_eq_left (by decide)]
    exact Outcome.ifReturns_mono (resultOfOne good n.First q.First h1) fun r hr => last r g1 hr
end Machine

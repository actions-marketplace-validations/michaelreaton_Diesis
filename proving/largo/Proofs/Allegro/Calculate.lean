-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Compiled
import DotnetProofs
import Allegro.Meaning
open Dotnet ConLeche

/-! The calculations of .NET are those of con-leche. -/

namespace Allegro

theorem natAbs_toNat {n : Int} (h : 0 ≤ n) : n.natAbs = n.toNat := by omega

theorem small_int32 {q : BigInteger} (h : 0 ≤ q.value) (l : q.value < 2 ^ 31) : q.toInt32 = .value (BitVec.ofInt 32 q.value) ∧ (BitVec.ofInt 32 q.value).toNat = q.value.toNat ∧ ¬(BitVec.ofInt 32 q.value).toInt < 0 := by
  have t : (BitVec.ofInt 32 q.value).toNat = q.value.toNat := by rw [BitVec.toNat_ofInt]; simp; omega
  refine ⟨by unfold BigInteger.toInt32 BigInteger.toSigned; rw [ite_eq_left (by simp; omega)], t, ?_⟩
  have := range32 (BitVec.ofInt 32 q.value); omega

theorem ifR {α : Type} {x : Outcome α} {p : α → Prop} (h : x.returns p) : x.ifReturns p := by cases x <;> simp_all
theorem ifR_mono {α : Type} {x : Outcome α} {p q : α → Prop} (h : x.returns p) (w : ∀ a, p a → q a) : x.ifReturns q := Outcome.ifReturns_mono (ifR h) w

theorem bits_is (p : BigInteger) (h : 0 ≤ p.value) : (BigInteger.getBitLength p).toNat = BigInteger.bitLength p.value ∧ BigInteger.bitLength p.value ≤ 2147483584 ∧ p.value.natAbs.log2 ≤ BigInteger.bitLength p.value ∧
    (p.value ≠ 0 → BigInteger.bitLength p.value = p.value.natAbs.log2 + 1) := by
  have f := p.fits
  unfold BigInteger.Fits at f
  have b : BigInteger.bitLength p.value ≤ 2147483584 ∧ p.value.natAbs.log2 ≤ BigInteger.bitLength p.value ∧ (p.value ≠ 0 → BigInteger.bitLength p.value = p.value.natAbs.log2 + 1) := by
    unfold BigInteger.bitLength
    rw [ite_eq_left h]
    split
    · rename_i z; rw [z]; exact ⟨by decide, by decide, fun h => absurd rfl h⟩
    · exact ⟨by omega, by omega, fun _ => rfl⟩
  exact ⟨by unfold BigInteger.getBitLength; rw [BitVec.toNat_ofNat]; omega, b⟩

theorem hasRoom_is (p : BigInteger) (h : 0 ≤ p.value) : (Compiled.Diesis.Rules.Rules.HasRoom p).ifReturns fun b => b = true → p.value.natAbs.log2 ≤ 2 ^ 30 := by
  obtain ⟨a, b, c, _⟩ := bits_is p h
  unfold Compiled.Diesis.Rules.Rules.HasRoom
  simp only [Outcome.value_ifReturns, Bool.not_eq_true', BitVec.slt_eq_decide, decide_eq_false_iff_not, show (1073741824#64).toInt = 1073741824 from rfl]
  intro l
  have := range64 (BigInteger.getBitLength p)
  omega

theorem boundTo {α β : Type} {x : Outcome α} {f : α → Outcome β} {p : α → Prop} {q : β → Prop} (h : x.ifReturns p) (k : ∀ a, p a → (f a).ifReturns q) : (x.bind f).ifReturns q := by
  rw [Outcome.bind_ifReturns]; exact Outcome.ifReturns_mono h k

theorem gone {p q : Nat} (h : p.log2 < q) : Nat.shiftRight p q = 0 := by
  change p >>> q = 0
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) h))

theorem few_is {l : BitVec 64} {b n : Nat} {r : W} (h : l.toNat = b) (k : b ≤ 2147483584) (w : n ≤ b) (small : r.toNat ≤ 16777216)
    (f : (16777216#64).slt ((l.sshiftRight' 5#32 + 1#64) * r.signExtend 64) = false) : (n / 32 + 1) * r.toNat ≤ 33554432 := by
  have e : l.sshiftRight' 5#32 = BitVec.ofNat 64 (b / 32) := by
    apply BitVec.eq_of_toInt_eq
    rw [show l.sshiftRight' 5#32 = l.sshiftRight 5 from rfl, BitVec.toInt_sshiftRight, BitVec.toInt_eq_toNat_of_lt (by omega), h, BitVec.toInt_ofNat', Int.shiftRight_eq_div_pow, Int.bmod_eq_of_le (by omega) (by omega)]
    omega
  have t : r.signExtend 64 = BitVec.ofNat 64 r.toNat := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_eq_toNat_of_lt (by omega), BitVec.toInt_ofNat', Int.bmod_eq_of_le (by omega) (by omega)]
  have m : (b / 32 + 1) * r.toNat ≤ 67108864 * 16777216 := Nat.mul_le_mul (by omega) small
  rw [e, t, show BitVec.ofNat 64 (b / 32) + 1#64 = BitVec.ofNat 64 (b / 32 + 1) from (BitVec.ofNat_add _ _).symm, ← BitVec.ofNat_mul] at f
  simp only [BitVec.slt_eq_decide, decide_eq_false_iff_not, BitVec.toInt_ofNat'] at f
  rw [Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega)] at f
  have : (n / 32 + 1) * r.toNat ≤ (b / 32 + 1) * r.toNat := Nat.mul_le_mul (by omega) (Nat.le_refl _)
  omega

/-- What each calculation with numbers gives, by its number. -/
def Right (o : W) (v p q : Nat) : Prop :=
  match o with
  | 1#32 => v = p + q
  | 2#32 => v = p - q
  | 3#32 => v = p * q
  | 4#32 => v = p ^ q
  | 7#32 => v = p / q
  | 8#32 => v = p % q
  | 9#32 => v = Nat.gcd p q
  | 10#32 => v = Nat.land p q
  | 11#32 => v = Nat.lor p q
  | 12#32 => v = Nat.xor p q
  | 13#32 => v = Nat.shiftLeft p q
  | 14#32 => v = Nat.shiftRight p q
  | _ => False

/-- The result that .NET gives for this operation on numbers that are not negative, if it is not negative, is con-leche's. -/
theorem result_is (o : W) (p q : BigInteger) (hp : 0 ≤ p.value) (hq : 0 ≤ q.value) :
    (Compiled.Diesis.Rules.Rules.Result o p q).ifReturns fun v => 0 ≤ v.value → Right o v.value.toNat p.value.toNat q.value.toNat := by
  have back : ∀ c : W, o - 1#32 = c → o = c + 1#32 := fun c h => by rw [← h, BitVec.sub_add_cancel]
  have none : ∀ {P : Prop}, (0 : Int) ≤ (BigInteger.negative 1).value → P := fun h => absurd h (by decide)
  have zero : (BigInteger.of 0).value = 0 := by decide
  have one : (BigInteger.of 1).value = 1 := by decide
  have most : (BigInteger.of 16777216).value = 16777216 := by decide
  have most' : (BigInteger.of 2147483647).value = 2147483647 := by decide
  obtain ⟨P, hP⟩ := Int.eq_ofNat_of_zero_le hp
  obtain ⟨Q, hQ⟩ := Int.eq_ofNat_of_zero_le hq
  have eP : p.value.toNat = P := by omega
  have eQ : q.value.toNat = Q := by omega
  have checked : ∀ n : Int, (BigInteger.checked n).ifReturns fun v => v.value = n := fun n => by unfold BigInteger.checked; split <;> simp
  rw [eP, eQ]
  generalize hR : Right o = R
  unfold Compiled.Diesis.Rules.Rules.Result
  simp only
  by_cases h : o - 1#32 = 0#32
  · rw [ite_eq_left h]; obtain rfl := back _ h; subst hR
    exact Outcome.ifReturns_mono (checked _) fun v h _ => by change _ = _; omega
  rw [ite_eq_right h]
  clear h
  by_cases h : o - 1#32 = 1#32
  · rw [ite_eq_left h]; obtain rfl := back _ h; subst hR
    split
    · exact Outcome.ifReturns_mono (checked _) fun v h _ => by change _ = _; omega
    · rename_i h; simp only [BigInteger.lt, decide_eq_true_eq] at h
      intro _; change _ = _; simp only [zero]; omega
  rw [ite_eq_right h]
  clear h
  by_cases h : o - 1#32 = 2#32
  · rw [ite_eq_left h]; obtain rfl := back _ h; subst hR
    exact Outcome.ifReturns_mono (checked _) fun v h _ => by change _ = _; rw [h, hP, hQ, ← Int.natCast_mul, Int.toNat_natCast]
  rw [ite_eq_right h]
  clear h
  by_cases h : o - 1#32 = 3#32
  · rw [ite_eq_left h]; obtain rfl := back _ h; subst hR
    split
    · exact none
    split
    case isFalse small =>
      simp only [BigInteger.lt, one, decide_eq_true_eq] at small
      split
      · rename_i z; simp only [BigInteger.eq, zero, decide_eq_true_eq] at z
        intro _; change _ = _; simp only [one]; rw [show Q = 0 by omega]; exact (Nat.pow_zero _).symm
      · rename_i z; simp only [BigInteger.eq, zero, decide_eq_true_eq] at z
        intro _; change _ = _; rw [eP]
        obtain h | h : P = 0 ∨ P = 1 := by omega
        · rw [h, Nat.zero_pow (by omega)]
        · rw [h, Nat.one_pow]
    split
    · exact none
    rename_i l; simp only [BigInteger.lt, most, decide_eq_true_eq] at l
    obtain ⟨a, b, c⟩ := small_int32 hq (by omega)
    simp only [a, Outcome.value_bind]
    split
    · exact none
    rename_i few
    refine ifR_mono (BigInteger.pow_returns (by omega) ?_) fun v h _ => ?_
    · obtain ⟨g, k, l, _⟩ := bits_is p hp
      exact few_is g k l (by rw [b]; omega) (by simpa using few)
    · change _ = _; rw [h, b, eQ, hP, ← Int.natCast_pow, Int.toNat_natCast]
  rw [ite_eq_right h]
  clear h
  by_cases h : o - 1#32 = 4#32
  · rw [ite_eq_left h]; exact none
  rw [ite_eq_right h]
  clear h
  by_cases h : o - 1#32 = 5#32
  · rw [ite_eq_left h]; exact none
  rw [ite_eq_right h]
  clear h
  by_cases h : o - 1#32 = 6#32
  · rw [ite_eq_left h]; obtain rfl := back _ h; subst hR
    split
    · rename_i z; simp only [BigInteger.eq, zero, decide_eq_true_eq] at z
      intro _; change _ = _; simp only [zero]; rw [show Q = 0 by omega]; simp
    · rename_i z; simp only [BigInteger.eq, zero, decide_eq_true_eq] at z
      unfold BigInteger.div; rw [ite_eq_right z]
      intro _; change _ = _; simp only [BigInteger.value_div]; rw [hP, hQ, ← Int.ofNat_tdiv, Int.toNat_natCast]
  rw [ite_eq_right h]
  clear h
  by_cases h : o - 1#32 = 7#32
  · rw [ite_eq_left h]; obtain rfl := back _ h; subst hR
    split
    · rename_i z; simp only [BigInteger.eq, zero, decide_eq_true_eq] at z
      intro _; change _ = _; rw [show Q = 0 by omega]; simp [eP]
    · rename_i z; simp only [BigInteger.eq, zero, decide_eq_true_eq] at z
      unfold BigInteger.rem; rw [ite_eq_right z]
      intro _; change _ = _; simp only [BigInteger.value_rem]; rw [hP, hQ, ← Int.ofNat_tmod, Int.toNat_natCast]
  rw [ite_eq_right h]
  clear h
  by_cases h : o - 1#32 = 8#32
  · rw [ite_eq_left h]; obtain rfl := back _ h; subst hR
    intro _; change _ = _; simp only [BigInteger.value_gcd]; rw [hP, hQ]; rfl
  rw [ite_eq_right h]
  clear h
  by_cases h : o - 1#32 = 9#32
  · rw [ite_eq_left h]; obtain rfl := back _ h; subst hR
    refine boundTo (hasRoom_is p hp) fun b hb => ?_
    cases b
    · exact none
    rw [ite_eq_left rfl]
    refine boundTo (hasRoom_is q hq) fun b hb' => ?_
    cases b
    · exact none
    rw [ite_eq_left rfl]
    have := hb rfl; have := hb' rfl
    refine ifR_mono (BigInteger.and_returns (show _ < _ by omega) (show _ < _ by omega)) fun v h _ => ?_
    change _ = _; rw [h, hP, hQ]; rfl
  rw [ite_eq_right h]
  clear h
  by_cases h : o - 1#32 = 10#32
  · rw [ite_eq_left h]; obtain rfl := back _ h; subst hR
    refine boundTo (hasRoom_is p hp) fun b hb => ?_
    cases b
    · exact none
    rw [ite_eq_left rfl]
    refine boundTo (hasRoom_is q hq) fun b hb' => ?_
    cases b
    · exact none
    rw [ite_eq_left rfl]
    have := hb rfl; have := hb' rfl
    refine ifR_mono (BigInteger.or_returns (show _ < _ by omega) (show _ < _ by omega)) fun v h _ => ?_
    change _ = _; rw [h, hP, hQ]; rfl
  rw [ite_eq_right h]
  clear h
  by_cases h : o - 1#32 = 11#32
  · rw [ite_eq_left h]; obtain rfl := back _ h; subst hR
    refine boundTo (hasRoom_is p hp) fun b hb => ?_
    cases b
    · exact none
    rw [ite_eq_left rfl]
    refine boundTo (hasRoom_is q hq) fun b hb' => ?_
    cases b
    · exact none
    rw [ite_eq_left rfl]
    have := hb rfl; have := hb' rfl
    refine ifR_mono (BigInteger.xor_returns (show _ < _ by omega) (show _ < _ by omega)) fun v h _ => ?_
    change _ = _; rw [h, hP, hQ]; rfl
  rw [ite_eq_right h]
  clear h
  by_cases h : o - 1#32 = 12#32
  · rw [ite_eq_left h]; obtain rfl := back _ h; subst hR
    split
    · rename_i z; simp only [BigInteger.eq, zero, decide_eq_true_eq] at z
      intro _; change _ = _; simp only [zero]; rw [show P = 0 by omega]; exact (Nat.zero_shiftLeft _).symm
    split
    · exact none
    rename_i l; simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, BigInteger.lt, most, decide_eq_true_eq, decide_eq_false_iff_not, BitVec.slt_eq_decide, show (536870912#64).toInt = 536870912 from rfl] at l
    have := (bits_is p hp).2.2.1; have := (bits_is p hp).2.1; have := (bits_is p hp).1; have := range64 (BigInteger.getBitLength p)
    obtain ⟨a, b, c⟩ := small_int32 hq (by omega)
    simp only [a, Outcome.value_bind, ite_true]
    unfold BigInteger.shl; rw [ite_eq_right c]
    refine ifR_mono (BigInteger.shiftUp_returns (by omega)) fun v h _ => ?_
    change _ = _; rw [h, b, eQ, hP, show (2 : Int) = ((2 : Nat) : Int) from rfl, ← Int.natCast_pow, ← Int.natCast_mul, Int.toNat_natCast]
    exact (Nat.shiftLeft_eq _ _).symm
  rw [ite_eq_right h]
  clear h
  by_cases h : o - 1#32 = 13#32
  · rw [ite_eq_left h]; obtain rfl := back _ h; subst hR
    split
    · rename_i l; simp only [BigInteger.lt, most', decide_eq_true_eq] at l
      intro _; change _ = _; simp only [zero]
      exact (gone (by have := p.fits; unfold BigInteger.Fits at this; rw [hP, Int.natAbs_natCast] at this; omega)).symm
    · rename_i l; simp only [BigInteger.lt, most', decide_eq_true_eq] at l
      obtain ⟨a, b, c⟩ := small_int32 hq (by omega)
      simp only [a, Outcome.value_bind]
      unfold BigInteger.shr; rw [ite_eq_right c]
      intro _; change _ = _; simp only [BigInteger.value_shiftDown]
      rw [b, eQ, hP, ← Int.natCast_ediv, Int.toNat_natCast]
      exact (Nat.shiftRight_eq_div_pow _ _).symm
  rw [ite_eq_right h]; exact none
end Allegro

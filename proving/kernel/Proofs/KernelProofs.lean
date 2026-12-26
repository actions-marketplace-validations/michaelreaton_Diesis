-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Compiled
import DotnetPatterns
open Compiled.Diesis Dotnet

/-!
What the kernel of Diesis takes for granted about four of its own small calculations, for every input. README.md says in plain words what each theorem means and what it does not.
-/

namespace Kernel

/-! ### Keys: two numbers of 32 bits in one of 64 -/

/-- The value of a number that is made of two. -/
theorem packed (a b : BitVec 32) : ((a.setWidth 64 <<< 32#32) ||| b.setWidth 64).toNat = a.toNat * 2 ^ 32 + b.toNat := by
  have := b.isLt
  rw [BitVec.toNat_or, BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, toNat_wide, toNat_wide, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by simp; omega),
    show (32#32).toNat = 32 from rfl, Nat.mul_comm]
  exact (Nat.two_pow_add_eq_or_of_lt this _).symm

/-- Both halves can be read off it. -/
theorem packed_eq (a b c d : BitVec 32) : (a.setWidth 64 <<< 32#32) ||| b.setWidth 64 = (c.setWidth 64 <<< 32#32) ||| d.setWidth 64 ↔ a = c ∧ b = d := by
  rw [← BitVec.toNat_inj, packed, packed, ← BitVec.toNat_inj, ← BitVec.toNat_inj]
  have := b.isLt; have := d.isLt
  omega

/-- Two questions whether two things are equal have one key only if they are one question. Whether values are equal may be asked in either order, and for terms the order counts. -/
theorem equality_keys_are_exact :
    (∀ a b c d, ValueStore.ConversionKey a b = ValueStore.ConversionKey c d ↔ a = c ∧ b = d ∨ a = d ∧ b = c) ∧
    (∀ x y z w, TypeChecker.EqualityKey x y = TypeChecker.EqualityKey z w ↔ x = z ∧ y = w) := by
  constructor
  · intro a b c d
    simp only [ValueStore.ConversionKey, Outcome.value.injEq]
    split <;> split <;> rw [packed_eq] <;> numbers
  · intro ⟨x⟩ ⟨y⟩ ⟨z⟩ ⟨w⟩
    simp only [TypeChecker.EqualityKey, Outcome.value.injEq, packed_eq, ExprId.mk.injEq]

/-- A term below some binders has one key only if the term and the number of binders are the same. That number is the last byte of the level. No key is the word that stands for "nothing here". -/
theorem plan_keys_are_exact :
    (∀ term level other level', ValueChecker.PlanKey term level = ValueChecker.PlanKey other level' ↔ term = other ∧ level.toNat % 256 = level'.toNat % 256) ∧
    (∀ term level, ValueChecker.PlanKey term level ≠ .value (BitVec.allOnes 64)) := by
  have byte : ∀ level : BitVec 32, ((level.setWidth 8).setWidth 32).toNat = level.toNat % 256 := fun level => by simp; omega
  constructor
  · intro term level other level'
    simp only [ValueChecker.PlanKey, Outcome.value.injEq]
    rw [BitVec.or_comm, BitVec.or_comm (BitVec.setWidth 64 other), packed_eq, ← BitVec.toNat_inj, byte, byte, and_comm]
  · intro term level
    simp only [ValueChecker.PlanKey, ne_eq, Outcome.value.injEq]
    rw [BitVec.or_comm, ← BitVec.toNat_inj, packed, byte, BitVec.toNat_allOnes]
    have := term.isLt
    omega

/-! ### Numbers of terms: every third one -/

/-- Term `n` has the number `3 * n`, and the way back gives `n`. The first number of a term from a place on is a multiple of three and less than three away, or the method throws because there is none. -/
theorem term_numbers_are_exact :
    (∀ n : BitVec 32, 3 * n.toNat < 2 ^ 32 →
      (TermNodes.Nth n).returns fun term => term.Value.toNat = 3 * n.toNat ∧ TermNodes.Before term.Value = .value n) ∧
    (∀ place : BitVec 64, 0 ≤ place.toInt → place.toInt ≤ 2147483646 →
      (TermNodes.From place).returns fun number => number.toInt % 3 = 0 ∧ place.toInt ≤ number.toInt ∧ number.toInt < place.toInt + 3) ∧
    (∀ place : BitVec 64, 2147483646 < place.toInt → TermNodes.From place = .throws .overflow) := by
  refine ⟨fun n fits => ?_, fun place lowest highest => ?_, fun place above => ?_⟩
  · simp only [TermNodes.Nth, ExprId.new, TermNodes.Before, Outcome.value_returns]
    constructor
    · numbers
    · rw [BitVec.mul_assoc]; simp
  all_goals
    simp only [TermNodes.From, BitVec.saddOverflow, BitVec.smulOverflow, ge_iff_le, Bool.or_eq_true, decide_eq_true_eq, Nat.reduceSub, Int.reducePow]
    numbers

/-! ### Ranks: the variables of a term by their order -/

/-- How many bits of a set are below a place. -/
def below (set : BitVec 64) (place : Nat) : Nat := (List.range place).countP (set.getLsbD ·)

theorem below_next (set : BitVec 64) (p : Nat) : below set (p + 1) = below set p + if set.getLsbD p then 1 else 0 := by
  simp [below, List.range_succ, List.countP_append, List.countP_cons]

theorem below_mono (set : BitVec 64) {p q : Nat} (h : p ≤ q) : below set p ≤ below set q := by
  induction q with
  | zero => simp_all
  | succ q ih => rw [below_next]; rcases Nat.lt_or_ge p (q + 1) with a | a
                 · have := ih (by omega); omega
                 · have : p = q + 1 := by omega
                   subst this; rw [below_next]; exact Nat.le_refl _

/-- The lowest bit of a set that is not empty, and what the two usual steps with it give. -/
theorem lowest_bit (s : BitVec 64) (h : s ≠ 0#64) : ∃ p, p < 64 ∧ s.getLsbD p ∧ (∀ q, q < p → s.getLsbD q = false) ∧
    (∀ q, (s &&& (s - 1#64)).getLsbD q = (s.getLsbD q && decide (q ≠ p))) ∧ (∀ q, (s &&& (0#64 - s)).getLsbD q = decide (q = p)) := by
  have some : ∃ p, s.getLsbD p := by
    apply Classical.byContradiction; intro none; apply h
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simpa using fun a => none ⟨i, a⟩
  obtain ⟨p, at_p, least⟩ : ∃ p, s.getLsbD p ∧ ∀ q, q < p → s.getLsbD q = false := by
    obtain ⟨p, hp⟩ := some
    induction p using Nat.strongRecOn with
    | ind p ih =>
      by_cases c : ∃ q, q < p ∧ s.getLsbD q
      · obtain ⟨q, a, b⟩ := c; exact ih q a b
      · exact ⟨p, hp, fun q a => by simpa using fun b => c ⟨q, a, b⟩⟩
  have within : p < 64 := by
    apply Classical.byContradiction; intro a
    rw [BitVec.getLsbD_of_ge _ _ (by omega)] at at_p; cases at_p
  -- One less: the bits below p become ones, p becomes zero, and those above stay.
  have less : ∀ q, q < 64 → (s - 1#64).getLsbD q = if q < p then true else (s.getLsbD q && decide (q ≠ p)) := by
    have whole : s.toNat = 2 ^ p * (2 * (s.toNat / 2 ^ (p + 1))) + 2 ^ p := by
      have low : s.toNat % 2 ^ (p + 1) = 2 ^ p := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow]
        by_cases a : i < p
        · have := least i a; simp only [BitVec.getLsbD] at this; simp [this]; omega
        · by_cases b : i = p
          · subst b; simp only [BitVec.getLsbD] at at_p; simp [at_p]
          · simp [show ¬i < p + 1 by omega, show p ≠ i by omega]
      have := Nat.div_add_mod s.toNat (2 ^ (p + 1))
      have twice : ∀ k, 2 ^ (p + 1) * k = 2 ^ p * (2 * k) := fun k => by rw [Nat.pow_succ, Nat.mul_assoc]
      rw [low, twice] at this
      omega
    intro q hq
    have pos : 0 < 2 ^ p := Nat.two_pow_pos p
    have value : (s - 1#64).toNat = 2 ^ p * (2 * (s.toNat / 2 ^ (p + 1))) + (2 ^ p - 1) := by
      have := s.isLt
      rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]; simp; omega
    have bit : s.getLsbD q = (2 ^ p * (2 * (s.toNat / 2 ^ (p + 1))) + 2 ^ p).testBit q := by rw [← whole]; rfl
    have again : 2 ^ p * (2 * (s.toNat / 2 ^ (p + 1))) + 2 ^ p = 2 ^ p * (2 * (s.toNat / 2 ^ (p + 1)) + 1) + 0 := by rw [Nat.mul_add]; omega
    rw [bit, again]
    simp only [BitVec.getLsbD, value]
    rw [Nat.testBit_two_pow_mul_add _ (by omega), Nat.testBit_two_pow_mul_add _ pos]
    split
    · next a => rw [Nat.testBit_two_pow_sub_one]; simp [a]
    · next a =>
      by_cases b : q = p
      · subst b; simp [Nat.testBit_zero]
      · obtain ⟨k, hk⟩ : ∃ k, q - p = k + 1 := ⟨q - p - 1, by omega⟩
        rw [hk, Nat.testBit_succ, Nat.testBit_succ]
        have : (2 * (s.toNat / 2 ^ (p + 1)) + 1) / 2 = 2 * (s.toNat / 2 ^ (p + 1)) / 2 := by omega
        simp [this, b]
  refine ⟨p, within, at_p, least, fun q => ?_, fun q => ?_⟩
  · by_cases hq : q < 64
    · rw [BitVec.getLsbD_and, less q hq]
      split
      · next a => simp [least q a]
      · cases s.getLsbD q <;> simp
    · simp [BitVec.getLsbD_of_ge _ q (by omega : 64 ≤ q)]
  · by_cases hq : q < 64
    · have : 0#64 - s = ~~~(s - 1#64) := by rw [BitVec.zero_sub, BitVec.neg_eq_not_add, BitVec.not_sub_one_eq_not_add_one]
      rw [this, BitVec.getLsbD_and, BitVec.getLsbD_not, less q hq]
      by_cases a : q < p
      · simp [a, least q a]; omega
      · by_cases b : q = p
        · subst b; simp [at_p, hq]
        · simp [a, b, hq]
    · have : q ≠ p := by omega
      simp [BitVec.getLsbD_of_ge _ q (by omega : 64 ≤ q), this]

/-- The rule after some rounds: the places below `p` are done. -/
structure Done (subset support : BitVec 64) (p : Nat) (left : BitVec 64) (ranks rank : BitVec 32) : Prop where
  within : p ≤ 64
  left_is : ∀ q, left.getLsbD q = (support.getLsbD q && decide (p ≤ q))
  rank_is : rank.toNat = below support p
  named : ∀ q, q < p → support.getLsbD q → ranks.getLsbD (below support q) = subset.getLsbD q
  no_more : ∀ j, below support p ≤ j → ranks.getLsbD j = false

theorem ranks_name_the_variables (subset support : BitVec 64) (few : below support 64 ≤ 32) :
    (ValueChecker.RanksPortable subset support).returns fun ranks =>
      (∀ p, p < 64 → support.getLsbD p → ranks.getLsbD (below support p) = subset.getLsbD p) ∧
      ∀ j, below support 64 ≤ j → ranks.getLsbD j = false := by
  unfold ValueChecker.RanksPortable
  apply loop_returns (fun s => ∃ p, Done subset support p s.1 s.2.1 s.2.2) (fun s => s.1.toNat)
  · exact ⟨0, by omega, by simp, by simp [below], by simp, by simp⟩
  · rintro ⟨left, ranks, rank⟩ ⟨p, d⟩
    simp only [ValueChecker.RanksPortable.loop1]
    split
    · next empty =>
      simp only [Outcome.value_returns]
      have none : ∀ q, p ≤ q → support.getLsbD q = false := fun q h => by
        have := d.left_is q; simp [empty, h] at this; simpa using this
      have same : ∀ q, p ≤ q → below support q = below support p := fun q h => by
        induction q with
        | zero => have : p = 0 := by omega
                  subst this; rfl
        | succ q ih => rcases Nat.lt_or_ge q p with a | a
                       · have : p = q + 1 := by omega
                         subst this; rfl
                       · rw [below_next, none q a, ih a]; simp
      refine ⟨fun q _ hq => ?_, fun j hj => d.no_more j (by rw [same 64 d.within] at hj; exact hj)⟩
      rcases Nat.lt_or_ge q p with a | a
      · exact d.named q a hq
      · rw [none q a] at hq; cases hq
    · next more =>
      obtain ⟨t, t_within, at_t, least, without, only⟩ := lowest_bit left more
      have pt : p ≤ t ∧ support.getLsbD t := by have := d.left_is t; rw [at_t] at this; simpa [and_comm] using this.symm
      have skipped : ∀ q, p ≤ q → q ≤ t → below support q = below support p := fun q h => by
        induction q with
        | zero => intro _; have : p = 0 := by omega
                  subst this; rfl
        | succ q ih => intro ht; rcases Nat.lt_or_ge q p with a | a
                       · have : p = q + 1 := by omega
                         subst this; rfl
                       · have off := d.left_is q; rw [least q (by omega)] at off
                         have : support.getLsbD q = false := by simpa [a] using off.symm
                         rw [below_next, this, ih a (by omega)]; simp
      have rank_t : below support t = below support p := skipped t pt.1 (Nat.le_refl _)
      have next_rank : below support (t + 1) = below support p + 1 := by rw [below_next, pt.2, rank_t]; rfl
      have room : below support p < 32 := by have := below_mono support (show t + 1 ≤ 64 by omega); omega
      have shift : (rank &&& 31#32).toNat = below support p := by
        rw [low32_5, d.rank_is]; omega
      have hit : ((subset &&& left) &&& (0#64 - left) = 0#64) ↔ subset.getLsbD t = false := by
        rw [BitVec.and_assoc]
        constructor
        · intro z; have : ((subset &&& (left &&& (0#64 - left))).getLsbD t) = (0#64).getLsbD t := by rw [z]
          rw [BitVec.getLsbD_and, only] at this; simpa using this
        · intro z; apply BitVec.eq_of_getLsbD_eq; intro q _
          rw [BitVec.getLsbD_and, only]; by_cases a : q = t <;> simp [a, z]
      have bit : ∀ j, (1#32 <<< (rank &&& 31#32)).getLsbD j = decide (j = below support p) := by
        intro j
        rw [BitVec.shiftLeft_eq', shift, BitVec.getLsbD_shiftLeft]
        by_cases a : j = below support p
        · subst a; simp [room]
        · by_cases b : j < below support p
          · simp [a, b]
          · have : j - below support p ≠ 0 := by omega
            simp [a, b, BitVec.getLsbD_one, this]
      simp only [Outcome.value_returns]
      refine ⟨⟨t + 1, by omega, fun q => ?_, ?_, fun q hq sq => ?_, fun j hj => ?_⟩, ?_⟩
      · rw [without, d.left_is]
        by_cases a : q < t
        · have := least q a; rw [d.left_is] at this; simp [this]; omega
        · by_cases b : q = t
          · subst b; simp
          · have : p ≤ q ∧ t + 1 ≤ q := by omega
            simp [b, this]
      · have := d.rank_is; rw [next_rank, BitVec.toNat_add, this]; simp; omega
      · have value : ∀ j, (if (subset &&& left) &&& (0#64 - left) = 0#64 then ranks else ranks ||| (1#32 <<< (rank &&& 31#32))).getLsbD j
            = (ranks.getLsbD j || (subset.getLsbD t && decide (j = below support p))) := by
          intro j; split
          · next z => simp [hit.mp z]
          · next z => have : subset.getLsbD t = true := by simpa using fun c => z (hit.mpr c)
                      rw [BitVec.getLsbD_or, bit, this]; simp
        rw [value]
        rcases Nat.lt_or_ge q t with a | a
        · have qp : q < p := by
            apply Classical.byContradiction; intro c
            have := least q a; rw [d.left_is, sq] at this; simp at this; omega
          have : below support q < below support p := by
            have := below_mono support (show q + 1 ≤ p by omega); rw [below_next, sq] at this; simp at this; omega
          have : below support q ≠ below support p := by omega
          rw [d.named q qp sq]; simp [this]
        · have : q = t := by omega
          subst this; rw [rank_t, d.no_more _ (Nat.le_refl _)]; simp
      · split
        · exact d.no_more j (by omega)
        · rw [BitVec.getLsbD_or, bit, d.no_more j (by omega)]; simp; omega
      · -- A round takes one bit away.
        have le : left &&& (left - 1#64) ≤ left := by simp [BitVec.le_def]; exact Nat.and_le_left
        rcases Nat.lt_or_ge (left &&& (left - 1#64)).toNat left.toNat with a | a
        · exact a
        · have eq : left &&& (left - 1#64) = left := BitVec.eq_of_toNat_eq (Nat.le_antisymm le a)
          have := without t; rw [eq, at_t] at this; simp at this
end Kernel

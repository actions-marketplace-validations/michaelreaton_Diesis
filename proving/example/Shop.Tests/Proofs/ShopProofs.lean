-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Compiled
import DotnetPatterns
open Compiled.Shop Dotnet

namespace Shop

/-- The middle is half the sum, rounded down. In 32 bits the sum itself would overflow. -/
theorem midpoint_is_half_the_sum (a b : BitVec 32) :
    (Bits.Midpoint a b).returns fun m => m.toInt = (a.toInt + b.toInt) / 2 := by
  unfold Bits.Midpoint
  numbers

/-- The version with the mask gives what the version with the division gives. -/
theorem alignUp_is_simple (size : BitVec 32) : Bits.AlignUp size = Bits.AlignUpSimple size := by
  unfold Bits.AlignUp Bits.AlignUpSimple
  congr 1
  numbers

/-- To rotate right undoes to rotate left, by any number of bits. -/
theorem rotation_can_be_undone (x bits : BitVec 32) : (Bits.RotateLeft x bits).bind (Bits.RotateRight · bits) = .value x := by
  simp only [Bits.RotateLeft, Bits.RotateRight, Outcome.value_bind, rotateLeft32, rotateRight32, rotateRight_rotateLeft]

/-- Both halves come back out of a packed number. -/
theorem pack_can_be_undone (high low : BitVec 16) :
    (Bits.Pack high low).bind Bits.High = .value high ∧ (Bits.Pack high low).bind Bits.Low = .value low := by
  simp only [Bits.Pack, Bits.High, Bits.Low, Outcome.value_bind]
  constructor <;> congr 1 <;> bits

/-- The result is the price, moved into the range. -/
theorem clamp_moves_into_the_range (price lowest highest : BitVec 32) (h : lowest.toInt ≤ highest.toInt) :
    (Pricing.Clamp price lowest highest).returns fun r => r.toInt = max lowest.toInt (min price.toInt highest.toInt) := by
  unfold Pricing.Clamp
  numbers

/-- A discount gives a price between zero and the old one. -/
theorem discounted_lies_between (price percent : BitVec 32) (h : 0 ≤ price.toInt) (from0 : 0 ≤ percent.toInt) (to100 : percent.toInt ≤ 100) :
    (Pricing.Discounted price percent).returns fun r => 0 ≤ r.toInt ∧ r.toInt ≤ price.toInt := by
  simp only [Pricing.Discounted, Compiled.System.ArgumentOutOfRangeException.ThrowIfNegative_of_int, Compiled.System.Int32.IsNegative,
    Compiled.System.ArgumentOutOfRangeException.ThrowNegative_of_int]
  have := Int.mul_nonneg h from0
  have := Int.mul_le_mul_of_nonneg_left to100 h
  numbers

/-- The version with one division agrees with the calendar in every year, also in negative ones. -/
theorem isLeapYear_is_simple (year : BitVec 32) : Pricing.IsLeapYear year = Pricing.IsLeapYearSimple year := by
  unfold Pricing.IsLeapYear Pricing.IsLeapYearSimple
  congr 1
  rw [Bool.eq_iff_iff]
  numbers

/-- The method of Euclid finds the greatest common divisor. -/
theorem gcd_is_the_greatest_divisor (a b : BitVec 32) : (Numbers.Gcd a b).returns fun r => r.toNat = Nat.gcd a.toNat b.toNat := by
  unfold Numbers.Gcd
  apply loop_returns (fun s => Nat.gcd s.2.toNat s.1.toNat = Nat.gcd a.toNat b.toNat) (fun s => s.1.toNat) rfl
  intro (b, a) always
  unfold Numbers.Gcd.loop1
  split
  · simp_all
  · next more =>
    have : 0 < b.toNat := Nat.pos_of_ne_zero fun z => more (BitVec.eq_of_toNat_eq z)
    simp only [Outcome.value_returns, BitVec.toNat_umod] at always ⊢
    exact ⟨by rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm, always], Nat.mod_lt _ this⟩

/-- Half the exponent of the square. -/
private theorem square_pow (x : BitVec 32) (k : Nat) : (x * x) ^ k = x ^ (2 * k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [BitVec.pow_succ, ih, Nat.mul_add, Nat.mul_one, BitVec.pow_succ, BitVec.pow_succ, BitVec.mul_assoc]

/-- Few rounds give the power as it is defined. -/
private theorem power_is_the_power (x exponent : BitVec 32) : (Numbers.Power x exponent).returns fun r => r = x ^ exponent.toNat := by
  unfold Numbers.Power
  apply loop_returns (fun s => s.2.1 * s.2.2 ^ s.1.toNat = x ^ exponent.toNat) (fun s => s.1.toNat) (BitVec.one_mul ..)
  intro (left, result, base) always
  unfold Numbers.Power.loop1
  split
  · simp_all
  · next more =>
    have half : (left >>> 1#32).toNat = left.toNat / 2 := by simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    simp only [Outcome.value_returns, half, square_pow] at always ⊢
    refine ⟨?_, by numbers⟩
    rw [← always]
    split
    · rw [show left.toNat = 2 * (left.toNat / 2) by numbers]; simp
    · rw [show left.toNat = 2 * (left.toNat / 2) + 1 by numbers, BitVec.pow_succ]; grind

/-- One round for each multiplication gives it too. -/
private theorem powerSimple_is_the_power (x exponent : BitVec 32) : (Numbers.PowerSimple x exponent).returns fun r => r = x ^ exponent.toNat := by
  unfold Numbers.PowerSimple
  apply loop_returns (fun s => s.1.toNat ≤ exponent.toNat ∧ s.2 = x ^ s.1.toNat) (fun s => exponent.toNat - s.1.toNat) ⟨Nat.zero_le _, rfl⟩
  intro (i, result) ⟨below, always⟩
  simp only [] at below always
  unfold Numbers.PowerSimple.loop1
  split
  · next more =>
    have next : (i + 1#32).toNat = i.toNat + 1 := by numbers
    simp only [Outcome.value_returns, next, BitVec.pow_succ, always]
    exact ⟨⟨by numbers, trivial⟩, by numbers⟩
  · next stop => rw [always, show i.toNat = exponent.toNat by numbers]; rfl

/-- Few rounds give what many rounds give. -/
theorem power_is_simple (x exponent : BitVec 32) : Numbers.Power x exponent = Numbers.PowerSimple x exponent := by
  obtain ⟨_, fast, rfl⟩ := (Outcome.returns_iff ..).mp (power_is_the_power x exponent)
  obtain ⟨_, slow, rfl⟩ := (Outcome.returns_iff ..).mp (powerSimple_is_the_power x exponent)
  rw [fast, slow]

/-- The square root, rounded down. -/
theorem squareRoot_is_the_root (n : BitVec 32) :
    (Numbers.SquareRoot n).returns fun r => r.toNat * r.toNat ≤ n.toNat ∧ n.toNat < (r.toNat + 1) * (r.toNat + 1) := by
  unfold Numbers.SquareRoot
  apply loop_returns (fun s => s.2.toNat < s.1.toNat ∧ s.1.toNat ≤ 65536 ∧ s.2.toNat * s.2.toNat ≤ n.toNat ∧ n.toNat < s.1.toNat * s.1.toNat)
    (fun s => s.1.toNat - s.2.toNat)
  · numbers
  intro (high, low) ⟨a, b, c, d⟩
  simp only [] at a b c d
  unfold Numbers.SquareRoot.loop1
  split
  · next more =>
    have middle : ((low + high) / 2#32).toNat = (low.toNat + high.toNat) / 2 := by numbers
    generalize (low + high) / 2#32 = m at *
    simp only [Outcome.value_returns, BitVec.ult_iff_toNat_lt, toNat_mul_wide, toNat_wide]
    split <;> numbers
  · next stop =>
    have : high.toNat = low.toNat + 1 := by numbers
    rw [this] at d
    exact ⟨c, d⟩

/-- There is never less than nothing in the shelf, and never more than fits. -/
def InTheShelf (stock : Stock) : Prop := 0 ≤ stock.Count.toInt ∧ stock.Count.toInt ≤ stock.Capacity.toInt

/-- The rule holds for a new shelf, and every call keeps it and counts right. So it holds after any number of calls. -/
theorem stock_keeps_its_rule :
    (∀ capacity, (Stock.new capacity).ifReturns fun s => InTheShelf s ∧ s.Count = 0) ∧
    (∀ s amount, InTheShelf s → (s.Put amount).returns fun r =>
      InTheShelf r.2 ∧ r.2.Count.toInt = s.Count.toInt + if r.1 then amount.toInt else 0) ∧
    (∀ s amount, InTheShelf s → (s.Take amount).ifReturns fun r =>
      InTheShelf r.2 ∧ r.2.Count.toInt = s.Count.toInt - r.1.toInt) := by
  unfold InTheShelf Stock.new Stock.Put Stock.Take Compiled.System.Math.Min_int_int
  simp only [Compiled.System.ArgumentOutOfRangeException.ThrowIfNegative_of_int, Compiled.System.Int32.IsNegative,
    Compiled.System.ArgumentOutOfRangeException.ThrowNegative_of_int]
  refine ⟨?_, ?_, ?_⟩ <;> intros <;> numbers

/-! ## Lists -/

/-- The sum of some numbers, in 64 bits. -/
def total (numbers : List (BitVec 32)) : BitVec 64 := numbers.foldl (fun sum x => sum + x.signExtend 64) 0

private theorem sum_is_the_total (numbers : Array (BitVec 32)) (small : numbers.size < 2147483648) :
    Lists.Sum numbers = .value (total numbers.toList) := by
  unfold Lists.Sum total
  apply loop_over_array numbers small 0#32 (fun sum x => sum + x.signExtend 64) id
  · intro i s h
    simp [Lists.Sum.loop1, slt_small i _ (by omega) (by rw [length_toNat _ small]; omega), length_toNat _ small, h]
  · intro i s h
    simp [Lists.Sum.loop1, slt_small i _ (by omega) (by rw [length_toNat _ small]; omega), length_toNat _ small, h]

/-- The sum is right, and in any order it is the same. -/
theorem sum_in_any_order (one two : Array (BitVec 32)) (same : one.toList.Perm two.toList) (small : one.size < 2147483648) :
    Lists.Sum one = .value (total one.toList) ∧ Lists.Sum two = Lists.Sum one := by
  have : two.size = one.size := by simpa using same.length_eq.symm
  rw [sum_is_the_total one small, sum_is_the_total two (by omega)]
  exact ⟨rfl, congrArg _ (fold_any_order _ (fun s x y => by rw [BitVec.add_assoc, BitVec.add_comm (x.signExtend 64), ← BitVec.add_assoc]) same.symm 0)⟩

/-- In a sorted list the fast search finds a number exactly if it is there. -/
theorem has_finds_what_is_there (sorted : Array (BitVec 32)) (number : BitVec 32) (small : sorted.size < 2147483648)
    (order : sorted.toList.Pairwise fun x y => x.toInt ≤ y.toInt) :
    Lists.Has sorted number = .value (decide (number ∈ sorted)) := by
  have rising : ∀ i j (hi : i < sorted.size) (hj : j < sorted.size), i < j → sorted[i].toInt ≤ sorted[j].toInt := by
    intro i j hi hj h
    exact List.pairwise_iff_getElem.mp order i j (by simpa using hi) (by simpa using hj) h
  suffices (Lists.Has sorted number).returns fun r => r = decide (number ∈ sorted) by
    obtain ⟨r, got, rfl⟩ := (Outcome.returns_iff ..).mp this
    exact got
  unfold Lists.Has
  apply loop_returns (fun s => s.1.toNat ≤ s.2.toNat ∧ s.2.toNat ≤ sorted.size ∧
      ∀ i (h : i < sorted.size), sorted[i] = number → s.1.toNat ≤ i ∧ i < s.2.toNat) (fun s => s.2.toNat - s.1.toNat)
  · simp only [length_toNat _ small]
    exact ⟨Nat.zero_le _, Nat.le_refl _, fun i h _ => ⟨Nat.zero_le _, h⟩⟩
  · rintro ⟨low, high⟩ ⟨a, b, c⟩
    simp only [] at a b c
    have go := slt_small low high (by omega) (by omega)
    simp only [Lists.Has.loop1, go, decide_eq_true_eq]
    split
    · next more =>
      have middle : (low + (high - low).sdiv 2#32).toNat = low.toNat + (high.toNat - low.toNat) / 2 := by numbers
      generalize low + (high - low).sdiv 2#32 = m at *
      have inside : m.toNat < sorted.size := by omega
      simp only [inside, ↓reduceIte, getD_eq _ _ _ inside]
      split
      · next found => simp [← found]
      · next other =>
        have next := next_toNat m (by omega)
        by_cases less : sorted[m.toNat].slt number = true
        · simp only [less, ↓reduceIte, Outcome.value_returns, next]
          rw [BitVec.slt_iff_toInt_lt] at less
          refine ⟨⟨by omega, b, fun i h e => ⟨?_, (c i h e).2⟩⟩, by omega⟩
          subst e
          rcases Nat.lt_trichotomy i m.toNat with lt | eq | gt
          · have := rising i m.toNat h inside lt; omega
          · subst eq; exact absurd rfl other
          · exact gt
        · simp only [less, Bool.false_eq_true, ↓reduceIte, Outcome.value_returns]
          rw [BitVec.slt_iff_toInt_lt] at less
          refine ⟨⟨by omega, by omega, fun i h e => ⟨(c i h e).1, ?_⟩⟩, by omega⟩
          subst e
          rcases Nat.lt_trichotomy i m.toNat with lt | eq | gt
          · exact lt
          · subst eq; exact absurd rfl other
          · have := rising m.toNat i inside h gt
            exact absurd (BitVec.eq_of_toInt_eq (by omega)) other
    · next stop =>
      simp only [Outcome.value_returns]
      symm
      rw [decide_eq_false_iff_not, Array.mem_iff_getElem]
      rintro ⟨i, h, e⟩
      have := c i h e
      omega

/-! ## An object that keeps a total up to date -/

/-- The total is that of the prices in the used part of the array. -/
def TotalIsRight (b : Basket) : Prop :=
  b._count.toNat ≤ b._prices.size ∧ b._prices.size < 2147483648 ∧ b._total = total (b._prices.toList.take b._count.toNat)

private theorem afresh_is_the_total (b : Basket) (right : TotalIsRight b) : b.TotalAfresh = .value b._total := by
  obtain ⟨within, small, sum⟩ := right
  rw [sum]
  unfold Basket.TotalAfresh total
  apply loop_over_first b._prices b._count.toNat within (by omega) 0#32 (fun sum x => sum + x.signExtend 64) id
  · intro i s h
    have := slt_small i b._count (by omega) (by omega)
    simp [Basket.TotalAfresh.loop1, this, h, show i.toNat < b._prices.size by omega]
  · intro i s h
    have := slt_small i b._count (by omega) (by omega)
    simp [Basket.TotalAfresh.loop1, this, h]

/-- One more price in the first free place. -/
private theorem total_of_one_more (prices : Array (BitVec 32)) (n : Nat) (h : n < prices.size) (price : BitVec 32) :
    total ((prices.setIfInBounds n price).toList.take (n + 1)) = total (prices.toList.take n) + price.signExtend 64 := by
  simp only [total, first_and_written prices n h, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem add_keeps_the_total (b : Basket) (price : BitVec 32) (right : TotalIsRight b) : (b.Add price).ifReturns TotalIsRight := by
  obtain ⟨within, small, sum⟩ := right
  have next := next_toNat b._count (by omega)
  -- What `Add` does after the array is large enough.
  have put : ∀ prices : Array (BitVec 32), b._count.toNat < prices.size → prices.size < 2147483648 →
      prices.toList.take b._count.toNat = b._prices.toList.take b._count.toNat →
      TotalIsRight { _prices := prices.setIfInBounds b._count.toNat price, _count := b._count + 1#32, _total := b._total + price.signExtend 64 } := by
    intro prices room few same
    refine ⟨by simp only [next, Array.size_setIfInBounds]; omega, by simpa using few, ?_⟩
    simp only [next, total_of_one_more prices _ room, same, sum]
  unfold Basket.Add
  split
  · next full =>
    dsimp only
    split
    · trivial
    · next positive =>
      have full : b._count.toNat = b._prices.size := by rw [full, length_toNat _ small]
      apply loop_ifReturns (fun s => s.1.toNat ≤ b._count.toNat ∧ s.2.size = (b._count * 2#32).toNat ∧ s.2.toList.take s.1.toNat = b._prices.toList.take s.1.toNat)
      · simp
      · rintro ⟨i, more⟩ ⟨before, size, same⟩
        simp only [] at before size same
        have := slt_small i b._count (by omega) (by omega)
        simp only [Basket.Add.loop1, this, decide_eq_true_eq]
        split
        · next go =>
          simp only [show i.toNat < b._prices.size by omega, ↓reduceIte]
          split
          · next room =>
            have after := next_toNat i (by omega)
            simp only [Outcome.value_ifReturns, after]
            refine ⟨go, by simpa using size, ?_⟩
            rw [first_and_written more _ room, first_and_next b._prices _ (by omega) 0#32, same]
          · trivial
        · next stop =>
          have last : i.toNat = b._count.toNat := by omega
          split
          · next room =>
            simp only [Outcome.value_ifReturns]
            refine put more room ?_ (last ▸ same)
            rw [size]
            have := range32 (b._count * 2#32)
            simp only [BitVec.slt_iff_toInt_lt, show (0#32).toInt = 0 from rfl] at positive
            omega
          · trivial
  · split
    · next room => exact put _ room small rfl
    · trivial

/-- After any prices, the total that is kept is the one that is calculated afresh. -/
theorem the_total_is_right (prices : List (BitVec 32)) :
    (Basket.new.bind fun b => afterCalls Basket.Add b prices).ifReturns fun b => b.TotalAfresh = b.get_Total := by
  unfold Basket.new
  exact Outcome.ifReturns_mono (rule_after_calls Basket.Add TotalIsRight add_keeps_the_total _ (by simp [TotalIsRight, total]) prices) afresh_is_the_total

/-! ## The same with prices that have cents -/

/-- One more line: first what it costs, then the sum. Each of the two can be too large for a `decimal`. -/
def addLine (total : Decimal) (line : Line) : Outcome Decimal :=
  (Decimal.mul (.ofInt64 (line.Count.signExtend 64)) line.Price).bind (Decimal.add total)

/-- The total is what one gets when the lines are added in their order. -/
def TillIsRight (t : Till) : Prop := afterCalls addLine (.of 0 0) t._lines.toList = .value t._total

private theorem till_afresh (t : Till) (small : t._lines.size < 2147483648) (right : TillIsRight t) : t.TotalAfresh = t.get_Total := by
  rw [Till.TotalAfresh, loop_over_array_that_may_throw t._lines small ⟨0#32, .of 0 0⟩ addLine id, right]
  · rfl
  · intro i s h; simp [Till.TotalAfresh.loop1, h, addLine, Outcome.bind_bind]
  · intro i s h; simp [Till.TotalAfresh.loop1, h]

private theorem add_keeps_the_till (t : Till) (line : Line) (right : TillIsRight t) : (t.Add line).ifReturns TillIsRight := by
  have : afterCalls addLine (.of 0 0) (t._lines.push line).toList = addLine t._total line := by
    rw [Array.toList_push, afterCalls_append, right]
    simp only [Outcome.value_bind, afterCalls]
    cases addLine t._total line <;> rfl
  unfold TillIsRight
  simp only [Till.Add, addLine] at this ⊢
  cases a : Decimal.mul (.ofInt64 (line.Count.signExtend 64)) line.Price with
  | value cost =>
    simp only [a, Outcome.value_bind] at this ⊢
    cases b : Decimal.add t._total cost <;> simp [b] at this ⊢
    exact this
  | throws e => trivial
  | unfinished => trivial

/-- After any lines, the total that is kept is the one that is calculated afresh. No list has more lines than the number says. -/
theorem the_till_is_right (lines : List Line) :
    (Till.new.bind fun t => afterCalls Till.Add t lines).ifReturns fun t => t._lines.size < 2147483648 → t.TotalAfresh = t.get_Total := by
  unfold Till.new
  exact Outcome.ifReturns_mono (rule_after_calls Till.Add TillIsRight add_keeps_the_till _ (by simp [TillIsRight, afterCalls]) lines) fun t right small => till_afresh t small right

end Shop

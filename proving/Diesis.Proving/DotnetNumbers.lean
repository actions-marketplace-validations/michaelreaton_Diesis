-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import DotnetBits

/-!
What the operations of .NET on numbers of a fixed width give as plain whole numbers, and the calendar: days, months and years, and what the code of `DateTime` makes of them.
-/

namespace Dotnet.Walk
/-! What each operation on numbers of `w` bits gives, as a plain number. `M` is half of `2 ^ w`. -/
section
variable {w : Nat} {M : Nat} {x y : BitVec w} {a b : Int}

theorem cond (hM : 2 ^ w = 2 * M) (x : BitVec w) : (x.toNat : Int) < 2 * M ∧ ((x.toNat : Int) < M ∧ x.toInt = x.toNat ∨ (M : Int) ≤ x.toNat ∧ x.toInt = x.toNat - 2 * M) := by
  have h := x.isLt; have := x.toInt_eq_toNat_cond; rw [hM] at h this; split at this <;> omega
theorem wrap (hM : 2 ^ w = 2 * M) (n : Int) : n.bmod (2 ^ w) = (n + M) % (2 * M) - M := by
  have p : 0 < M := by have := Nat.two_pow_pos w; omega
  have e : ((2 * M : Nat) : Int) = 2 * M := by omega
  have half : (((2 * M : Nat) : Int) + 1) / 2 = M := by omega
  have low := Int.emod_nonneg n (show (2 * M : Int) ≠ 0 by omega)
  have high := Int.emod_lt_of_pos n (show (0 : Int) < 2 * M by omega)
  have whole := Int.mul_ediv_add_emod n (2 * M)
  have shift : (n + M) % (2 * M : Int) = (n % (2 * M : Int) + M) % (2 * M : Int) := (Int.emod_add_emod n (2 * M) M).symm
  rw [hM, Int.bmod_def, half, e, shift]
  generalize n % (2 * M : Int) = r at low high
  split
  · rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
  · rw [← Int.sub_emod_right (r + M), Int.emod_eq_of_lt (by omega) (by omega)]; omega
theorem fit (hM : 2 ^ w = 2 * M) {n : Int} (l : -(M : Int) ≤ n) (h : n < M) : n.bmod (2 ^ w) = n := by
  rw [wrap hM, Int.emod_eq_of_lt (by omega) (by omega)]; omega

theorem s_range (hM : 2 ^ w = 2 * M) (x : BitVec w) : -(M : Int) ≤ x.toInt ∧ x.toInt ≤ M - 1 := by have := cond hM x; omega
theorem u_range (hM : 2 ^ w = 2 * M) (x : BitVec w) : 0 ≤ (x.toNat : Int) ∧ (x.toNat : Int) ≤ 2 * M - 1 := by have := cond hM x; omega
theorem u_of_s (hM : 2 ^ w = 2 * M) (h : x.toInt = a) (p : 0 ≤ a) : (x.toNat : Int) = a := by have := cond hM x; omega
theorem u_of_neg (hM : 2 ^ w = 2 * M) (h : x.toInt = a) (p : a < 0) : (x.toNat : Int) = a + 2 * M := by have := cond hM x; omega
theorem u_of_both (hM : 2 ^ w = 2 * M) (h : x.toInt = a) : 0 ≤ a ∧ (x.toNat : Int) = a ∨ a < 0 ∧ (x.toNat : Int) = a + 2 * M := by have := cond hM x; omega
theorem s_of_u (hM : 2 ^ w = 2 * M) (h : (x.toNat : Int) = a) (p : a < M) : x.toInt = a := by have := cond hM x; omega
theorem s_of_high (hM : 2 ^ w = 2 * M) (h : (x.toNat : Int) = a) (p : M ≤ a) : x.toInt = a - 2 * M := by have := cond hM x; omega
theorem s_of_both (hM : 2 ^ w = 2 * M) (h : (x.toNat : Int) = a) : a < M ∧ x.toInt = a ∨ M ≤ a ∧ x.toInt = a - 2 * M := by have := cond hM x; omega

theorem s_add (hM : 2 ^ w = 2 * M) (hx : x.toInt = a) (hy : y.toInt = b) (l : -(M : Int) ≤ a + b) (h : a + b < M) : (x + y).toInt = a + b := by rw [BitVec.toInt_add, hx, hy, fit hM l h]
theorem s_add' (hM : 2 ^ w = 2 * M) (hx : x.toInt = a) (hy : y.toInt = b) : (x + y).toInt = (a + b + M) % (2 * M) - M := by rw [BitVec.toInt_add, hx, hy, wrap hM]
theorem s_sub (hM : 2 ^ w = 2 * M) (hx : x.toInt = a) (hy : y.toInt = b) (l : -(M : Int) ≤ a - b) (h : a - b < M) : (x - y).toInt = a - b := by rw [BitVec.toInt_sub, hx, hy, fit hM l h]
theorem s_sub' (hM : 2 ^ w = 2 * M) (hx : x.toInt = a) (hy : y.toInt = b) : (x - y).toInt = (a - b + M) % (2 * M) - M := by rw [BitVec.toInt_sub, hx, hy, wrap hM]
theorem s_mul (hM : 2 ^ w = 2 * M) (hx : x.toInt = a) (hy : y.toInt = b) (l : -(M : Int) ≤ a * b) (h : a * b < M) : (x * y).toInt = a * b := by rw [BitVec.toInt_mul, hx, hy, fit hM l h]
theorem s_mul' (hM : 2 ^ w = 2 * M) (hx : x.toInt = a) (hy : y.toInt = b) : (x * y).toInt = (a * b + M) % (2 * M) - M := by rw [BitVec.toInt_mul, hx, hy, wrap hM]
theorem s_neg (hM : 2 ^ w = 2 * M) (hx : x.toInt = a) (l : -(M : Int) ≤ -a) (h : -a < M) : (-x).toInt = -a := by rw [BitVec.toInt_neg, hx, fit hM l h]
theorem s_neg' (hM : 2 ^ w = 2 * M) (hx : x.toInt = a) : (-x).toInt = (-a + M) % (2 * M) - M := by rw [BitVec.toInt_neg, hx, wrap hM]

theorem int_mod (hM : 2 ^ w = 2 * M) (n : Nat) : ((n % 2 ^ w : Nat) : Int) = (n : Int) % (2 * M) := by rw [hM, Int.natCast_emod, Int.natCast_mul]; rfl
theorem u_add (hM : 2 ^ w = 2 * M) (hx : (x.toNat : Int) = a) (hy : (y.toNat : Int) = b) (h : a + b < 2 * M) : ((x + y).toNat : Int) = a + b := by
  rw [BitVec.toNat_add, int_mod hM, Int.emod_eq_of_lt (by omega) (by omega)]; omega
theorem u_add' (hM : 2 ^ w = 2 * M) (hx : (x.toNat : Int) = a) (hy : (y.toNat : Int) = b) : ((x + y).toNat : Int) = (a + b) % (2 * M) := by
  rw [BitVec.toNat_add, int_mod hM, ← hx, ← hy]; rfl
theorem u_sub' (hM : 2 ^ w = 2 * M) (hx : (x.toNat : Int) = a) (hy : (y.toNat : Int) = b) : ((x - y).toNat : Int) = (a - b) % (2 * M) := by
  have := cond hM y
  rw [BitVec.toNat_sub, int_mod hM, ← hx, ← hy, hM]
  rw [show ((2 * M - y.toNat + x.toNat : Nat) : Int) = (x.toNat - y.toNat : Int) + 2 * M by omega, Int.add_emod_right]
theorem u_sub (hM : 2 ^ w = 2 * M) (hx : (x.toNat : Int) = a) (hy : (y.toNat : Int) = b) (l : 0 ≤ a - b) : ((x - y).toNat : Int) = a - b := by
  have := cond hM x; rw [u_sub' hM hx hy, Int.emod_eq_of_lt l (by omega)]
theorem u_mul' (hM : 2 ^ w = 2 * M) (hx : (x.toNat : Int) = a) (hy : (y.toNat : Int) = b) : ((x * y).toNat : Int) = (a * b) % (2 * M) := by
  rw [BitVec.toNat_mul, int_mod hM, ← hx, ← hy]; rfl
theorem u_mul (hM : 2 ^ w = 2 * M) (hx : (x.toNat : Int) = a) (hy : (y.toNat : Int) = b) (h : a * b < 2 * M) : ((x * y).toNat : Int) = a * b := by
  rw [u_mul' hM hx hy, Int.emod_eq_of_lt (by rw [← hx, ← hy]; exact Int.mul_nonneg (by omega) (by omega)) h]
theorem u_div (hx : (x.toNat : Int) = a) (hy : (y.toNat : Int) = b) : ((x / y).toNat : Int) = a / b := by
  rw [show x / y = x.udiv y from rfl, BitVec.udiv_eq, BitVec.toNat_udiv, ← hx, ← hy]; rfl
theorem u_mod (hx : (x.toNat : Int) = a) (hy : (y.toNat : Int) = b) : ((x % y).toNat : Int) = a % b := by
  rw [BitVec.toNat_umod, ← hx, ← hy]; rfl
theorem s_div (hM : 2 ^ w = 2 * M) (hx : x.toInt = a) (hy : y.toInt = b) (n : ¬(a = -(M : Int) ∧ b = -1)) : (x.sdiv y).toInt = a.tdiv b := by
  rw [BitVec.toInt_sdiv, hx, hy]
  have range := s_range hM x
  have size : (a.tdiv b).natAbs = a.natAbs / b.natAbs := Int.natAbs_tdiv a b
  have small := Nat.div_le_self a.natAbs b.natAbs
  apply fit hM
  · omega
  · by_cases one : b = -1
    · subst one; rw [Int.tdiv_neg, Int.tdiv_one]; omega
    · by_cases top : a = -(M : Int)
      · by_cases p : 0 ≤ b
        · have : a.tdiv b ≤ 0 := by
            have := Int.tdiv_nonneg (show 0 ≤ (M : Int) by omega) p
            rw [top, Int.neg_tdiv]; omega
          omega
        · have : a.natAbs / b.natAbs ≤ a.natAbs / 2 := Nat.div_le_div_left (by omega) (by decide)
          omega
      · omega
theorem s_rem (hx : x.toInt = a) (hy : y.toInt = b) : (x.srem y).toInt = a.tmod b := by rw [BitVec.toInt_srem, hx, hy]
theorem u_not (hM : 2 ^ w = 2 * M) (hx : (x.toNat : Int) = a) : ((~~~x).toNat : Int) = 2 * M - 1 - a := by
  have := cond hM x; rw [BitVec.toNat_not, hM]; omega
end
/-! A claim about sums that follows from others by adding up multiples of them. What is added up is checked by calculation. -/

/-- A sum as it is written. The numbers in it are counted from the first one of a list. -/
inductive Sum where
  | v (i : Nat) | k (n : Int) | add (x y : Sum) | sub (x y : Sum) | mul (n : Int) (x : Sum) | rmul (x : Sum) (n : Int) | neg (x : Sum)
def pick : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: r, i + 1 => pick r i
def Sum.is (c : List Int) : Sum → Int
  | .v i => pick c i
  | .k n => n
  | .add x y => x.is c + y.is c
  | .sub x y => x.is c - y.is c
  | .mul n x => n * x.is c
  | .rmul x n => x.is c * n
  | .neg x => -x.is c
/-- `n` more of the number `i`. -/
def bump : List Int → Nat → Int → List Int
  | [], 0, n => [n]
  | [], i + 1, n => 0 :: bump [] i n
  | x :: r, 0, n => (x + n) :: r
  | x :: r, i + 1, n => x :: bump r i n
def dot : List Int → List Int → Int
  | x :: c, n :: r => n * x + dot c r
  | [], _ => 0
  | _, [] => 0
/-- `m` times the sum, added to a plain number and the factors of the others. -/
def Sum.put (m : Int) : Sum → Int × List Int → Int × List Int
  | .v i, (t, l) => (t, bump l i m)
  | .k n, (t, l) => (t + m * n, l)
  | .add x y, a => y.put m (x.put m a)
  | .sub x y, a => y.put (-m) (x.put m a)
  | .mul n x, a => x.put (m * n) a
  | .rmul x n, a => x.put (m * n) a
  | .neg x, a => x.put (-m) a
theorem dot_nil (c : List Int) : dot c [] = 0 := by cases c <;> rfl
theorem dot_bump (c l : List Int) (i : Nat) (n : Int) : dot c (bump l i n) = dot c l + n * pick c i := by
  induction c generalizing l i with
  | nil => simp [dot, pick]
  | cons x c ih =>
    cases l with
    | nil =>
      cases i with
      | zero => simp [dot, bump, pick, dot_nil]
      | succ i => simp only [bump, dot, pick, ih]; simp [dot_nil]
    | cons y l =>
      cases i with
      | zero => simp only [bump, dot, pick, Int.add_mul]; omega
      | succ i => simp only [bump, dot, pick, ih]; omega
theorem put_is (c : List Int) (e : Sum) (m : Int) (a : Int × List Int) :
    (e.put m a).1 + dot c (e.put m a).2 = m * e.is c + (a.1 + dot c a.2) := by
  induction e generalizing m a with
  | v i => simp only [Sum.put, Sum.is, dot_bump]; omega
  | k n => simp only [Sum.put, Sum.is]; omega
  | add x y hx hy => simp only [Sum.put, Sum.is, hx, hy, Int.mul_add]; omega
  | sub x y hx hy => simp only [Sum.put, Sum.is, hx, hy, Int.mul_sub, Int.neg_mul]; omega
  | mul n x h => simp only [Sum.put, Sum.is, h, Int.mul_assoc]
  | rmul x n h => simp only [Sum.put, Sum.is, h]; rw [Int.mul_comm (x.is c) n, Int.mul_assoc]
  | neg x h => simp only [Sum.put, Sum.is, h, Int.neg_mul, Int.mul_neg]
/-- `m` times the equation `x = y`, or `m` times `x ≤ y`. -/
inductive Row where
  | same (m : Int) (x y : Sum) | upto (m : Nat) (x y : Sum)
def allHold (c : List Int) : List Row → Prop
  | [] => True
  | .same _ x y :: r => x.is c = y.is c ∧ allHold c r
  | .upto _ x y :: r => x.is c ≤ y.is c ∧ allHold c r
def less : List Row → Int × List Int → Int × List Int
  | [], a => a
  | .same m x y :: r, a => less r (y.put (-m) (x.put m a))
  | .upto m x y :: r, a => less r (y.put (-(m : Int)) (x.put m a))
def equations : List Row → Bool
  | [] => true
  | .same .. :: r => equations r
  | .upto .. :: _ => false
def nothing : List Int → Bool
  | [] => true
  | n :: r => (n == 0) && nothing r
theorem nothing_is (c l : List Int) (h : nothing l = true) : dot c l = 0 := by
  induction l generalizing c with
  | nil => exact dot_nil c
  | cons n l ih =>
    simp only [nothing, Bool.and_eq_true, beq_iff_eq] at h
    cases c with
    | nil => rfl
    | cons x c => simp only [dot, h.1, ih c h.2]; omega
theorem less_is (c : List Int) (rows : List Row) (h : allHold c rows) (a : Int × List Int) :
    (less rows a).1 + dot c (less rows a).2 ≤ a.1 + dot c a.2 := by
  induction rows generalizing a with
  | nil => exact Int.le_refl _
  | cons r rows ih =>
    cases r with
    | same m x y =>
      refine Int.le_trans (ih h.2 _) ?_
      rw [put_is, put_is, h.1, Int.neg_mul]; omega
    | upto m x y =>
      refine Int.le_trans (ih h.2 _) ?_
      have := Int.mul_le_mul_of_nonneg_left h.1 (show (0 : Int) ≤ m by omega)
      rw [put_is, put_is, Int.neg_mul]; omega
theorem less_same (c : List Int) (rows : List Row) (h : allHold c rows) (e : equations rows = true) (a : Int × List Int) :
    (less rows a).1 + dot c (less rows a).2 = a.1 + dot c a.2 := by
  induction rows generalizing a with
  | nil => rfl
  | cons r rows ih =>
    cases r with
    | same m x y => refine (ih h.2 e _).trans ?_; rw [put_is, put_is, h.1, Int.neg_mul]; omega
    | upto m x y => exact absurd e (by simp [equations])
def rest (rows : List Row) (x y : Sum) : Int × List Int := less rows (x.put (-1) (y.put 1 (0, [])))
theorem rest_is (c : List Int) (x y : Sum) : (x.put (-1) (y.put 1 (0, []))).1 + dot c (x.put (-1) (y.put 1 (0, []))).2 = y.is c - x.is c := by
  rw [put_is, put_is, dot_nil]; omega
theorem adds_le (c : List Int) (rows : List Row) (x y : Sum) (h : allHold c rows) (t : (nothing (rest rows x y).2 && decide (0 ≤ (rest rows x y).1)) = true) : x.is c ≤ y.is c := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at t
  have := less_is c rows h (x.put (-1) (y.put 1 (0, [])))
  have none_ := nothing_is c _ t.1; have := t.2
  simp only [rest, rest_is] at *; omega
theorem adds_eq (c : List Int) (rows : List Row) (x y : Sum) (h : allHold c rows) (t : (equations rows && (nothing (rest rows x y).2 && ((rest rows x y).1 == 0))) = true) : x.is c = y.is c := by
  simp only [Bool.and_eq_true, beq_iff_eq] at t
  have := less_same c rows h t.1 (x.put (-1) (y.put 1 (0, [])))
  have none_ := nothing_is c _ t.2.1; have := t.2.2
  simp only [rest, rest_is] at *; omega
/-- An inequality between whole numbers from the one that is `d` times as large, up to a rest. -/
theorem by_times {d x y : Int} (pos : decide (0 < d) = true) (h : d * x ≤ d * y + (d - 1)) : x ≤ y := by
  have pos := of_decide_eq_true pos
  exact Int.le_of_lt_add_one (Int.lt_of_mul_lt_mul_left (show d * x < d * (y + 1) by rw [Int.mul_add]; omega) (Int.le_of_lt pos))
/-- A number divided by itself. -/
theorem self_trunc {a b : Int} (h : a = b) (n : b ≠ 0) : 1 = a.tdiv b ∧ 0 = a.tmod b := by subst h; exact ⟨(Int.tdiv_self n).symm, Int.tmod_self.symm⟩
theorem self_floor {a b : Int} (h : a = b) (n : b ≠ 0) : 1 = a / b ∧ 0 = a % b := by subst h; exact ⟨(Int.ediv_self n).symm, Int.emod_self.symm⟩
/-- A few divisors more or less change only the quotient. -/
theorem next_floor {a n b k q r s : Int} (h : a = n + k * b) (z : b ≠ 0) (hq : q = n / b) (hr : r = n % b) (hs : s = q + k) : s = a / b ∧ r = a % b := by
  subst h hq hr hs; exact ⟨(Int.add_mul_ediv_right _ _ z).symm, (Int.add_mul_emod_self_right ..).symm⟩
theorem next_trunc {a n b k q r s : Int} (h : a = n + k * b) (z : b ≠ 0) (hq : q = n.tdiv b) (hr : r = n.tmod b) (hs : s = q + k) (l : 0 ≤ n) (m : 0 ≤ a) :
    s = a.tdiv b ∧ r = a.tmod b := by
  rw [Int.tdiv_eq_ediv_of_nonneg l] at hq; rw [Int.tmod_eq_emod_of_nonneg l] at hr
  rw [Int.tdiv_eq_ediv_of_nonneg m, Int.tmod_eq_emod_of_nonneg m]; exact next_floor h z hq hr hs
/-! ### Common divisors -/

/-- The greatest common divisor, never below zero. -/
def gcdZ (a b : Int) : Int := (Int.gcd a b : Int)
section
variable {x y z k g p q s t n r : Int}
theorem gcd_turn (h : g = gcdZ x y) : g = gcdZ y x := by rw [h, gcdZ, gcdZ, Int.gcd_comm]
theorem gcd_dvd (h : g = gcdZ x y) : g ∣ x ∧ g ∣ y := by rw [h]; exact ⟨Int.gcd_dvd_left .., Int.gcd_dvd_right ..⟩
theorem gcd_low (h : g = gcdZ x y) : 0 ≤ g := by rw [h]; exact Int.natCast_nonneg _
theorem gcd_unique (a : 0 ≤ g) (hx : g ∣ x) (hy : g ∣ y) (all : ∀ d, d ∣ x → d ∣ y → d ∣ g) : g = gcdZ x y :=
  Int.dvd_antisymm a (Int.natCast_nonneg _) (Int.dvd_coe_gcd hx hy) (all _ (Int.gcd_dvd_left ..) (Int.gcd_dvd_right ..))
/-- What is taken away as a multiple of the other number changes nothing. -/
theorem gcd_sum (hx : x = z + y * k) (h : g = gcdZ z y) : g = gcdZ x y := by
  have ⟨a, b⟩ := gcd_dvd h
  refine gcd_unique (gcd_low h) (hx ▸ Int.dvd_add a (Int.dvd_trans b (Int.dvd_mul_right ..))) b fun d dx dy => ?_
  rw [h]; refine Int.dvd_coe_gcd ?_ dy
  have : z = x - y * k := by omega
  exact this ▸ Int.dvd_sub dx (Int.dvd_trans dy (Int.dvd_mul_right ..))
theorem gcd_trunc (hr : r = n.tmod y) (h : g = gcdZ n y) : g = gcdZ r y :=
  gcd_sum (k := -(n.tdiv y)) (by rw [hr, Int.tmod_def, Int.mul_neg]; omega) h
theorem gcd_floor (hr : r = n % y) (h : g = gcdZ n y) : g = gcdZ r y :=
  gcd_sum (k := -(n / y)) (by rw [hr, Int.emod_def, Int.mul_neg]; omega) h
theorem gcd_none (h : 0 ≤ x) : x = gcdZ x 0 := gcd_unique h (Int.dvd_refl _) (Int.dvd_zero _) fun _ a _ => a
theorem gcd_none' (h : 0 ≤ x) : x = gcdZ 0 x := gcd_turn (gcd_none h)
theorem gcd_self (h : 0 ≤ x) : x = gcdZ x x := gcd_unique h (Int.dvd_refl _) (Int.dvd_refl _) fun _ a _ => a
/-- A divisor of the other number is the common one. -/
theorem gcd_part (h : g = gcdZ x y) : g = gcdZ g y ∧ g = gcdZ g x :=
  ⟨gcd_unique (gcd_low h) (Int.dvd_refl _) (gcd_dvd h).2 fun _ a _ => a, gcd_unique (gcd_low h) (Int.dvd_refl _) (gcd_dvd h).1 fun _ a _ => a⟩
theorem gcd_size (h : g = gcdZ x y) : x = 0 ∧ (0 ≤ y ∧ g = y ∨ y < 0 ∧ g = -y) ∨ 1 ≤ g ∧ (0 < x ∧ g ≤ x ∨ x < 0 ∧ g ≤ -x) := by
  have low := gcd_low h; have ⟨d, _⟩ := gcd_dvd h
  rcases Int.lt_trichotomy x 0 with c | c | c
  · have := Int.le_of_dvd (by omega) (Int.dvd_neg.mpr d)
    have : g ≠ 0 := fun e => by rw [e] at d; have := Int.zero_dvd.mp d; omega
    omega
  · subst c
    rcases Int.lt_or_le y 0 with c | c
    · have := gcd_none' (x := -y) (by omega); rw [gcdZ, Int.gcd_neg, ← gcdZ, ← h] at this; omega
    · have := gcd_none' c; rw [← h] at this; omega
  · have := Int.le_of_dvd c d
    have : g ≠ 0 := fun e => by rw [e] at d; have := Int.zero_dvd.mp d; omega
    omega
theorem gcd_facts (h : g = gcdZ x y) : 0 ≤ g ∧ (x = 0 ∧ (0 ≤ y ∧ g = y ∨ y < 0 ∧ g = -y) ∨ 1 ≤ g ∧ (0 < x ∧ g ≤ x ∨ x < 0 ∧ g ≤ -x)) ∧
    (y = 0 ∧ (0 ≤ x ∧ g = x ∨ x < 0 ∧ g = -x) ∨ 1 ≤ g ∧ (0 < y ∧ g ≤ y ∨ y < 0 ∧ g ≤ -y)) := ⟨gcd_low h, gcd_size h, gcd_size (gcd_turn h)⟩
theorem gcd_facts' (h : g = gcdZ x y) (a : 0 ≤ x) (b : 0 ≤ y) : (x = 0 ∧ g = y ∨ 1 ≤ g ∧ 1 ≤ x ∧ g ≤ x) ∧ (y = 0 ∧ g = x ∨ 1 ≤ g ∧ 1 ≤ y ∧ g ≤ y) ∧ (x < y ∨ y < x ∨ x = y ∧ g = x) := by
  have := gcd_facts h
  have : x = y → g = x := fun e => by subst e; exact h.trans (gcd_self a).symm
  omega
/-- Each of the two numbers is a multiple. -/
theorem gcd_share (h : g = gcdZ x y) (hp : p = x / g) : x = g * p := by rw [hp, Int.mul_ediv_cancel' (gcd_dvd h).1]
theorem share_size (h : g = gcdZ x y) (hp : p = x / g) (a : 0 ≤ x) : 0 ≤ p ∧ p ≤ x ∧ (x = 0 ∨ 1 ≤ p) := by
  have l := gcd_low h; have e := gcd_share h hp
  have : 0 ≤ p := hp ▸ Int.ediv_nonneg a l
  have : p ≤ x := hp ▸ Int.ediv_le_self _ a
  refine ⟨by assumption, by assumption, ?_⟩
  rcases Int.lt_or_le p 1 with c | c
  · left; have : p = 0 := by omega
    rw [e, this, Int.mul_zero]
  · right; exact c
theorem share_size' (h : g = gcdZ x y) (hp : p = x / g) : (0 ≤ x → 0 ≤ p ∧ p ≤ x ∧ (x = 0 ∨ 1 ≤ p)) ∧ (x < 0 → x ≤ p ∧ p < 0) := by
  refine ⟨share_size h hp, fun a => ?_⟩
  have := gcd_facts h; have pos : 0 < g := by omega
  refine ⟨hp ▸ ?_, hp ▸ Int.ediv_neg_of_neg_of_pos a pos⟩
  rw [Int.le_ediv_iff_mul_le pos]
  have := Int.mul_le_mul_of_nonpos_left (show x ≤ 0 by omega) (show (1 : Int) ≤ g by omega); omega
/-- The least common multiple is a multiple of both. -/
theorem share_turn (hx : x = g * p) (hy : y = g * q) (hs : s = p * y) : s = q * x := by
  rw [hs, hx, hy, Int.mul_left_comm, Int.mul_left_comm q, Int.mul_comm p]
theorem share_all (hx : x = g * p) (hs : s = p * y) (ht : t = x * y) : t = g * s := by rw [ht, hs, hx, Int.mul_assoc]
theorem share_less (ht : t = g * s) (a : 0 ≤ s) (b : 1 ≤ g) : s ≤ t := by
  have := Int.mul_le_mul_of_nonneg_right b a; omega
end

section
variable {w v : Nat} {M : Nat} {x y : BitVec w} {a b : Int}

theorem u_shr {n : BitVec v} {k K : Nat} (hx : (x.toNat : Int) = a) (hn : n.toNat = k) (hK : 2 ^ k = K) : ((x >>> n).toNat : Int) = a / K := by
  rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, hn, Nat.shiftRight_eq_div_pow, hK, ← hx]; rfl
theorem u_shr_nat {k K : Nat} (hx : (x.toNat : Int) = a) (hK : 2 ^ k = K) : ((x >>> k).toNat : Int) = a / K := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hK, ← hx]; rfl
theorem s_sar {n : BitVec v} {k K : Nat} (hx : x.toInt = a) (hn : n.toNat = k) (hK : 2 ^ k = K) : (x.sshiftRight' n).toInt = a / K := by
  rw [BitVec.sshiftRight_eq', BitVec.toInt_sshiftRight, hn, Int.shiftRight_eq_div_pow, hK, hx]
theorem u_shl' (hM : 2 ^ w = 2 * M) {n : BitVec v} {k K : Nat} (hx : (x.toNat : Int) = a) (hn : n.toNat = k) (hK : 2 ^ k = K) : ((x <<< n).toNat : Int) = a * K % (2 * M) := by
  rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, hn, Nat.shiftLeft_eq, hK, int_mod hM, ← hx]; rfl
/-- A shift by an amount that is known only to lie between two numbers. -/
theorem shl_between (hM : 2 ^ w = 2 * M) {n : BitVec v} {lo hi L H : Nat} {k s : Int} (hx : (x.toNat : Int) = a) (hn : (n.toNat : Int) = k) (hs : s = ((x <<< n).toNat : Int))
    (l : lo ≤ k) (h : k ≤ hi) (hL : 2 ^ lo = L) (hH : 2 ^ hi = H) (fits : a * H < 2 * M) : a * L ≤ s ∧ s ≤ a * H := by
  have one : L ≤ 2 ^ n.toNat := by rw [← hL]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have two : 2 ^ n.toNat ≤ H := by rw [← hH]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have low : x.toNat * L ≤ x.toNat * 2 ^ n.toNat := Nat.mul_le_mul_left _ one
  have high : x.toNat * 2 ^ n.toNat ≤ x.toNat * H := Nat.mul_le_mul_left _ two
  have small : x.toNat * H < 2 * M := by rw [← hx] at fits; exact_mod_cast fits
  rw [hs, BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hM, Nat.mod_eq_of_lt (by omega), ← hx]
  exact ⟨by exact_mod_cast low, by exact_mod_cast high⟩
theorem shr_between {n : BitVec v} {lo L : Nat} {k s : Int} (hx : (x.toNat : Int) = a) (hn : (n.toNat : Int) = k) (hs : s = ((x >>> n).toNat : Int))
    (l : lo ≤ k) (hL : 2 ^ lo = L) : 0 ≤ s ∧ s * L ≤ a := by
  have one : L ≤ 2 ^ n.toNat := by rw [← hL]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have two : x.toNat / 2 ^ n.toNat * L ≤ x.toNat := Nat.le_trans (Nat.mul_le_mul_left _ one) (Nat.div_mul_le_self _ _)
  rw [hs, BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ← hx]
  exact ⟨Int.natCast_nonneg _, by exact_mod_cast two⟩
theorem sar_between {n : BitVec v} {s : Int} (hx : x.toInt = a) (hs : s = (x.sshiftRight' n).toInt) : (0 ≤ a → 0 ≤ s ∧ s ≤ a) ∧ (a < 0 → a ≤ s ∧ s < 0) := by
  have pos : (0 : Int) < 2 ^ n.toNat := Int.pow_pos (by decide)
  rw [hs, BitVec.sshiftRight', BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, hx]
  push_cast
  generalize (2 : Int) ^ n.toNat = K at *
  refine ⟨fun h => ⟨Int.ediv_nonneg h (by omega), Int.ediv_le_self _ h⟩, fun h => ⟨?_, Int.ediv_neg_of_neg_of_pos h pos⟩⟩
  rw [Int.le_ediv_iff_mul_le pos]
  have := Int.mul_le_mul_of_nonpos_left (show a ≤ 0 by omega) (show (1 : Int) ≤ K by omega)
  omega
theorem u_shl (hM : 2 ^ w = 2 * M) {n : BitVec v} {k K : Nat} (hx : (x.toNat : Int) = a) (hn : n.toNat = k) (hK : 2 ^ k = K) (h : a * K < 2 * M) : ((x <<< n).toNat : Int) = a * K := by
  rw [u_shl' hM hx hn hK, Int.emod_eq_of_lt (by rw [← hx]; exact Int.mul_nonneg (by omega) (by omega)) h]
theorem s_shl (hM : 2 ^ w = 2 * M) {n : BitVec v} {k K : Nat} (hx : x.toInt = a) (hn : n.toNat = k) (hK : 2 ^ k = K) (l : -(M : Int) ≤ a * K) (h : a * K < M) : (x <<< n).toInt = a * K := by
  have whole := u_shl' hM (rfl : (x.toNat : Int) = x.toNat) hn hK
  have c := cond hM x; have d := cond hM (x <<< n)
  have same : (x.toNat : Int) * K % (2 * M) = a * K % (2 * M) := by
    rcases c.2 with ⟨_, e⟩ | ⟨_, e⟩
    · rw [← hx, e]
    · rw [← hx, e, Int.sub_mul, Int.sub_mul_emod_self_left]
  rw [same] at whole
  by_cases p : 0 ≤ a * K
  · rw [Int.emod_eq_of_lt p (by omega)] at whole; omega
  · rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)] at whole; omega

theorem u_wide (hx : (x.toNat : Int) = a) (h : w ≤ v) : ((x.setWidth v).toNat : Int) = a := by rw [BitVec.toNat_setWidth_of_le h, hx]
theorem u_narrow {V : Nat} (hx : (x.toNat : Int) = a) (hV : 2 ^ v = V) : ((x.setWidth v).toNat : Int) = a % V := by rw [BitVec.toNat_setWidth, hV, ← hx]; rfl
theorem s_narrow {N : Nat} (hN : 2 ^ v = 2 * N) (hx : x.toInt = a) (h : v ≤ w) (l : -(N : Int) ≤ a) (u : a < N) : (x.setWidth v).toInt = a := by rw [toInt_narrow x h, hx, fit hN l u]
theorem s_wide (hx : x.toInt = a) (h : w ≤ v) : (x.signExtend v).toInt = a := by rw [toInt_widen x h, hx]

theorem u_and (hx : (x.toNat : Int) = a) (_hy : (y.toNat : Int) = b) {j k J K : Nat} (hc : y.toNat = (2 ^ j - 1) * 2 ^ k) (hJ : 2 ^ j = J) (hK : 2 ^ k = K) : ((x &&& y).toNat : Int) = a / K % J * K := by
  have e : (x &&& y).toNat = x.toNat / 2 ^ k % 2 ^ j * 2 ^ k := by
    rw [BitVec.toNat_and, hc]
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    by_cases h : k ≤ i
    · rw [Nat.sub_add_cancel h]; cases x.toNat.testBit i <;> simp [h]
    · simp [h]
  rw [e, hJ, hK, ← hx]; rfl
theorem u_and_most (hx : (x.toNat : Int) = a) (hy : (y.toNat : Int) = b) : 0 ≤ ((x &&& y).toNat : Int) ∧ ((x &&& y).toNat : Int) ≤ a ∧ ((x &&& y).toNat : Int) ≤ b := by
  have := @Nat.and_le_left x.toNat y.toNat; have := @Nat.and_le_right x.toNat y.toNat; rw [BitVec.toNat_and]; omega
theorem u_or (hx : (x.toNat : Int) = a) (hy : (y.toNat : Int) = b) {k K : Nat} (hK : 2 ^ k = K) (h : a < K) (z : b % K = 0) : ((x ||| y).toNat : Int) = a + b := by
  have lt : x.toNat < 2 ^ k := by omega
  have z' : y.toNat % 2 ^ k = 0 := by rw [← hy, ← hK] at z; exact_mod_cast z
  have m : y.toNat = 2 ^ k * (y.toNat / 2 ^ k) := by have := Nat.div_add_mod y.toNat (2 ^ k); omega
  rw [BitVec.toNat_or, Nat.or_comm, m, ← Nat.two_pow_add_eq_or_of_lt lt, ← m]; omega
/-- The lowest bits all set. -/
theorem u_or_low (hx : (x.toNat : Int) = a) {k K : Nat} (hK : 2 ^ k = K) (hc : y.toNat = K - 1) : ((x ||| y).toNat : Int) = a / K * K + (K - 1) := by
  have pos : 0 < K := by rw [← hK]; exact Nat.two_pow_pos k
  have e : (x ||| y).toNat = 2 ^ k * (x.toNat / 2 ^ k) + (2 ^ k - 1) := by
    rw [BitVec.toNat_or, hc, ← hK, Nat.two_pow_add_eq_or_of_lt (by have := Nat.two_pow_pos k; omega)]
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_or, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_mul, Nat.testBit_div_two_pow]
    by_cases h : i < k
    · simp [h]
    · simp [h, Nat.sub_add_cancel (Nat.le_of_not_lt h), Nat.le_of_not_lt h]
  rw [e, hK, ← hx, Nat.mul_comm, Int.natCast_add, Int.natCast_mul, Int.natCast_ediv, Int.ofNat_sub pos]; rfl
theorem nat_of {b : Int} {m : Nat} (hy : (y.toNat : Int) = b) (h : b = (m : Int)) : y.toNat = m := by omega
theorem u_or_zero (hx : (x.toNat : Int) = a) (hy : (y.toNat : Int) = 0) : ((x ||| y).toNat : Int) = a := by
  rw [BitVec.toNat_or, show y.toNat = 0 by omega, Nat.or_zero, hx]
theorem u_neg_below (hM : 2 ^ w = 2 * M) (hx : x.toInt = a) (h : a < 0) : ((-x).toNat : Int) = -a := by
  have := BitVec.isLt x
  rw [← hx, BitVec.toInt_eq_toNat_cond] at *
  rw [BitVec.toNat_neg, hM] at *
  split at h
  · omega
  · rw [Nat.mod_eq_of_lt (by omega)]; split <;> omega
theorem u_or_one (hx : (x.toNat : Int) = a) (hy : (y.toNat : Int) = b) (h : a = 0 ∨ b = 0) : ((x ||| y).toNat : Int) = a + b := by
  rw [BitVec.toNat_or]
  rcases h with h | h
  · rw [show x.toNat = 0 by omega, Nat.zero_or]; omega
  · rw [show y.toNat = 0 by omega, Nat.or_zero]; omega
theorem zero_u_or (hx : (x.toNat : Int) = 0) (hy : (y.toNat : Int) = b) : ((x ||| y).toNat : Int) = b := by
  rw [BitVec.toNat_or, show x.toNat = 0 by omega, Nat.zero_or, hy]
/-- The lowest bits alone are a rest. -/
theorem u_and_low (hx : (x.toNat : Int) = a) {j J : Nat} (hJ : 2 ^ j = J) (hc : y.toNat = J - 1) : ((x &&& y).toNat : Int) = a % J := by
  rw [BitVec.toNat_and, hc, ← hJ, Nat.and_two_pow_sub_one_eq_mod, ← hx, Int.natCast_emod]
/-- All but the lowest bits are a multiple. -/
theorem u_and_high (hx : (x.toNat : Int) = a) {k K J : Nat} (hK : 2 ^ k = K) (hJ : 2 ^ w = K * J) (hc : y.toNat = 2 ^ w - K) : ((x &&& y).toNat : Int) = K * (a / K) := by
  have pos : 0 < K := by rw [← hK]; exact Nat.two_pow_pos k
  have e : (x &&& y).toNat = 2 ^ k * (x.toNat / 2 ^ k) := by
    have lt := x.isLt
    have kw : k ≤ w := by
      have : 2 ^ k ∣ 2 ^ w := by rw [hK, hJ]; exact Nat.dvd_mul_right _ _
      exact (Nat.pow_dvd_pow_iff_le_right (by decide)).mp this
    rw [BitVec.toNat_and, hc, ← hK]
    apply Nat.eq_of_testBit_eq; intro i
    have f : 2 ^ w - 2 ^ k = 2 ^ k * (2 ^ (w - k) - 1) := by rw [Nat.mul_sub, Nat.mul_one, ← Nat.pow_add, Nat.add_sub_cancel' kw]
    rw [f]
    simp only [Nat.testBit_and, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one, Nat.testBit_div_two_pow]
    by_cases h : k ≤ i
    · by_cases l : i < w
      · simp [h, Nat.sub_add_cancel h, show i - k < w - k by omega]
      · have : x.toNat.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [h, Nat.sub_add_cancel h, this]
    · simp [h]
  rw [e, hK, ← hx, Int.natCast_mul, Int.natCast_ediv]
theorem u_or_low' {q : Int} (hx : (x.toNat : Int) = a) {k K : Nat} (hK : 2 ^ k = K) (hc : y.toNat = K - 1) (hq : q = a / (K : Int)) : ((x ||| y).toNat : Int) = (K : Int) * q + ((K : Int) - 1) := by
  rw [u_or_low hx hK hc, hq, Int.mul_comm]
theorem u_and_low' {r : Int} (hx : (x.toNat : Int) = a) {j J : Nat} (hJ : 2 ^ j = J) (hc : y.toNat = J - 1) (hr : r = a % (J : Int)) : ((x &&& y).toNat : Int) = r := by
  rw [u_and_low hx hJ hc, hr]
theorem u_and_high' {q : Int} (hx : (x.toNat : Int) = a) {k K J : Nat} (hK : 2 ^ k = K) (hJ : 2 ^ w = K * J) (hc : y.toNat = 2 ^ w - K) (hq : q = a / (K : Int)) : ((x &&& y).toNat : Int) = (K : Int) * q := by
  rw [u_and_high hx hK hJ hc, hq]
theorem u_or_range (hx : (x.toNat : Int) = a) (hy : (y.toNat : Int) = b) {k K : Nat} (hK : 2 ^ k = K) (h : a < K) (h' : b < K) :
    a ≤ ((x ||| y).toNat : Int) ∧ b ≤ ((x ||| y).toNat : Int) ∧ ((x ||| y).toNat : Int) < K := by
  have := @Nat.left_le_or x.toNat y.toNat; have := @Nat.right_le_or x.toNat y.toNat
  have lx : x.toNat < 2 ^ k := by omega
  have ly : y.toNat < 2 ^ k := by omega
  have := Nat.or_lt_two_pow lx ly
  rw [BitVec.toNat_or]; omega
theorem u_xor_range (hx : (x.toNat : Int) = a) (hy : (y.toNat : Int) = b) {k K : Nat} (hK : 2 ^ k = K) (h : a < K) (h' : b < K) : 0 ≤ ((x ^^^ y).toNat : Int) ∧ ((x ^^^ y).toNat : Int) < K := by
  have lx : x.toNat < 2 ^ k := by omega
  have ly : y.toNat < 2 ^ k := by omega
  have := Nat.xor_lt_two_pow lx ly; rw [BitVec.toNat_xor]; omega

theorem is_slt (hx : x.toInt = a) (hy : y.toInt = b) : (x.slt y = true) ↔ a < b := by rw [BitVec.slt_iff_toInt_lt, hx, hy]
theorem is_sle (hx : x.toInt = a) (hy : y.toInt = b) : (x.sle y = true) ↔ a ≤ b := by rw [BitVec.sle_iff_toInt_le, hx, hy]
theorem is_ult (hx : (x.toNat : Int) = a) (hy : (y.toNat : Int) = b) : (x.ult y = true) ↔ a < b := by rw [BitVec.ult_iff_toNat_lt]; omega
theorem is_ule (hx : (x.toNat : Int) = a) (hy : (y.toNat : Int) = b) : (x.ule y = true) ↔ a ≤ b := by rw [BitVec.ule_iff_toNat_le]; omega
theorem eq_s (hx : x.toInt = a) (hy : y.toInt = b) : (x = y) ↔ a = b := by rw [← BitVec.toInt_inj, hx, hy]
theorem eq_u (hx : (x.toNat : Int) = a) (hy : (y.toNat : Int) = b) : (x = y) ↔ a = b := by rw [← BitVec.toNat_inj]; omega
theorem xor_zero : (x ^^^ y = 0#w) ↔ x = y := BitVec.xor_eq_zero_iff
theorem small_div {a d : Int} (h : 0 ≤ a) (k : a < d) : 0 = a / d := (Int.ediv_eq_zero_of_lt h k).symm
theorem small_mod {a d : Int} (h : 0 ≤ a) (k : a < d) : a = a % d := (Int.emod_eq_of_lt h k).symm
theorem trunc_floor {a d q : Int} (h : 0 ≤ a) (k : q = a / d) : q = a.tdiv d := by rw [k, Int.tdiv_eq_ediv_of_nonneg h]
theorem rest_floor {a d r : Int} (h : 0 ≤ a) (k : r = a % d) : r = a.tmod d := by rw [k, Int.tmod_eq_emod_of_nonneg h]
theorem trunc_below {a n d q q' : Int} (h : a ≤ 0) (hn : n = -a) (hq : q = n / d) (hq' : q' = -q) : q' = a.tdiv d := by
  rw [hq', hq, hn, ← Int.tdiv_eq_ediv_of_nonneg (by omega), Int.neg_tdiv, Int.neg_neg]
theorem rest_below {a n d r r' : Int} (h : a ≤ 0) (hn : n = -a) (hr : r = n % d) (hr' : r' = -r) : r' = a.tmod d := by
  rw [hr', hr, hn, ← Int.tmod_eq_emod_of_nonneg (by omega), Int.neg_tmod, Int.neg_neg]
/-- Whole multiples of the divisor come out of a quotient. -/
theorem shift_div {a d m R q n : Int} (h : a = d * m + R) (pos : 0 < d) (hq : q = R / d) (hn : n = m + q) : n = a / d := by
  rw [h, hn, hq, Int.add_comm (d * m) R, Int.add_mul_ediv_left _ _ (Int.ne_of_gt pos), Int.add_comm]
theorem shift_mod {a d m R r : Int} (h : a = d * m + R) (hr : r = R % d) : r = a % d := by
  rw [h, hr, Int.add_comm (d * m) R, Int.add_mul_emod_self_left]
theorem nest_div {a b c d e q : Int} (h : a = b / c) (pos : 0 ≤ c) (he : e = c * d) (hq : q = b / e) : q = a / d := by
  rw [h, hq, he, Int.ediv_ediv_of_nonneg pos]
theorem rest_of {a d q r : Int} (hq : q = a / d) (hr : r = a - d * q) : r = a % d := by rw [hr, hq, Int.emod_def]
theorem scale_div {a g R d d' q : Int} (h : a = g * R) (pos : 0 < g) (hd : d = g * d') (hq : q = R / d') : q = a / d := by
  rw [h, hq, hd, Int.mul_ediv_mul_of_pos _ _ pos]
theorem scale_mod {a g R d d' r r' : Int} (h : a = g * R) (pos : 0 < g) (hd : d = g * d') (hr : r' = R % d') (hr' : r = g * r') : r = a % d := by
  rw [h, hr', hr, hd, Int.mul_emod_mul_of_pos _ _ pos]
theorem same_low (x y : BitVec 64) {a b : Int} (hx : (x.toNat : Int) = a) (hy : (y.toNat : Int) = b) : (((x ^^^ y) <<< 2#32) = 0#64) ↔ a % 4611686018427387904 = b % 4611686018427387904 := by
  rw [xor_shl2_eq_zero]; omega
theorem same_low' (x y : BitVec 64) {a b c d : Int} (hx : (x.toNat : Int) = a) (hy : (y.toNat : Int) = b) (hc : c = a % 4611686018427387904) (hd : d = b % 4611686018427387904) : (((x ^^^ y) <<< 2#32) = 0#64) ↔ c = d := by
  rw [same_low x y hx hy, hc, hd]
theorem is_sdivOverflow (hM : 2 ^ w = 2 * M) (p : 0 < w) (hx : x.toInt = a) (hy : y.toInt = b) : (x.sdivOverflow y = true) ↔ a = -(M : Int) ∧ b = -1 := by
  have h : 2 ^ (w - 1) = M := by have : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← Nat.pow_succ']; congr 1; omega
                                 omega
  simp only [BitVec.sdivOverflow_eq, Bool.and_eq_true, decide_eq_true_eq, p, true_and, ← BitVec.toInt_inj, hx, hy, BitVec.toInt_intMin_of_pos p, BitVec.toInt_allOnes, ite_true]
  rw [show (-(2 : Int) ^ (w - 1)) = -(M : Int) by rw [← h]; norm_cast]
theorem is_saddOverflow (hM : 2 ^ w = 2 * M) (p : 0 < w) (hx : x.toInt = a) (hy : y.toInt = b) : (x.saddOverflow y = true) ↔ ¬(-(M : Int) ≤ a + b ∧ a + b < M) := by
  have h : (2 : Int) ^ (w - 1) = M := by have : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← Nat.pow_succ']; congr 1; omega
                                         have : 2 ^ (w - 1) = M := by omega
                                         rw [← this]; norm_cast
  simp only [BitVec.saddOverflow, hx, hy, h, Bool.or_eq_true, decide_eq_true_eq]; omega
theorem is_smulOverflow (hM : 2 ^ w = 2 * M) (p : 0 < w) (hx : x.toInt = a) (hy : y.toInt = b) : (x.smulOverflow y = true) ↔ ¬(-(M : Int) ≤ a * b ∧ a * b < M) := by
  have h : (2 : Int) ^ (w - 1) = M := by have : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← Nat.pow_succ']; congr 1; omega
                                         have : 2 ^ (w - 1) = M := by omega
                                         rw [← this]; norm_cast
  simp only [BitVec.smulOverflow, hx, hy, h, Bool.or_eq_true, decide_eq_true_eq]; omega
end

/-! What is known of a quotient `q`, its rest `r` and the product of `q` with the divisor. -/
theorem trunc {a b q r p : Int} (hq : q = a.tdiv b) (hr : r = a.tmod b) (hp : p = b * q) (n : b ≠ 0) :
    a = p + r ∧ (0 ≤ a → 0 ≤ r) ∧ (a ≤ 0 → r ≤ 0) ∧ (0 < b → -b < r ∧ r < b) ∧ (b < 0 → b < r ∧ r < -b) := by
  subst hq hr hp
  have e := Int.mul_tdiv_add_tmod a b
  have size : (a.tmod b).natAbs = a.natAbs % b.natAbs := Int.natAbs_tmod a b
  have small := Nat.mod_lt a.natAbs (show 0 < b.natAbs by omega)
  refine ⟨by omega, fun h => Int.tmod_nonneg b h, fun h => ?_, fun h => by omega, fun h => by omega⟩
  have := Int.tmod_nonneg b (show 0 ≤ -a by omega); rw [Int.neg_tmod] at this; omega
theorem back_floor {a b q r p : Int} (hp : p = b * q) (h : a = p + r) (l : 0 ≤ r) (k : r < b) : q = a / b ∧ r = a % b := by
  have hb : 0 < b := by omega
  subst hp h
  exact ⟨by rw [Int.add_comm, Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt l k, Int.zero_add],
    by rw [Int.add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt l k]⟩
theorem back_trunc {a b q r p : Int} (hp : p = b * q) (h : a = p + r) (l : 0 ≤ r) (k : r < b) (z : 0 ≤ a) : q = a.tdiv b ∧ r = a.tmod b := by
  rw [Int.tdiv_eq_ediv_of_nonneg z, Int.tmod_eq_emod_of_nonneg z]; exact back_floor hp h l k
theorem small_trunc {a b : Int} (h : -a < b ∧ a < b) : 0 = a.tdiv b ∧ a = a.tmod b := by
  have hq : a.tdiv b = 0 := by
    rcases Int.le_total 0 a with z | z
    · exact Int.tdiv_eq_zero_of_lt z h.2
    · rw [← Int.neg_neg a, Int.neg_tdiv, Int.tdiv_eq_zero_of_lt (by omega) h.1]; rfl
  have := Int.mul_tdiv_add_tmod a b; rw [hq] at this; exact ⟨hq.symm, by omega⟩
theorem small_floor {a b : Int} (h : 0 ≤ a ∧ a < b) : 0 = a / b ∧ a = a % b :=
  ⟨(Int.ediv_eq_zero_of_lt h.1 h.2).symm, (Int.emod_eq_of_lt h.1 h.2).symm⟩
theorem one_more {b p q q' : Int} (hp : p = b * q) (hq : q' = q + 1) : p + b = b * q' := by subst hp hq; rw [Int.mul_add, Int.mul_one]
theorem as_sum {a p : Int} (h : a = p) : a = p + 0 := by rw [Int.add_zero]; exact h
theorem back_exact {a b q p : Int} (hp : p = b * q) (h : a = p) (n : b ≠ 0) : q = a.tdiv b ∧ 0 = a.tmod b := by
  subst hp h; exact ⟨(Int.mul_tdiv_cancel_left q n).symm, (Int.mul_tmod_right b q).symm⟩
theorem trunc_size {a b : Int} (A : Int) (l : -A ≤ a) (h : a ≤ A) : -A ≤ a.tdiv b ∧ a.tdiv b ≤ A := by
  have size : (a.tdiv b).natAbs = a.natAbs / b.natAbs := Int.natAbs_tdiv a b
  have := Nat.div_le_self a.natAbs b.natAbs; omega
theorem trunc_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a.tdiv b := Int.tdiv_nonneg ha hb
theorem floor {a b q r p : Int} (hq : q = a / b) (hr : r = a % b) (hp : p = b * q) (n : 0 < b) : a = p + r ∧ 0 ≤ r ∧ r < b := by
  subst hq hr hp; have := Int.mul_ediv_add_emod a b; have := Int.emod_nonneg a (show b ≠ 0 by omega); have := Int.emod_lt_of_pos a n; omega
theorem floor_size {a b : Int} (ha : 0 ≤ a) : a / b ≤ a := Int.ediv_le_self b ha
theorem floor_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a / b := Int.ediv_nonneg ha hb
/-- Between which linear terms a product lies, when both numbers have limits. -/
theorem corners {a b p A A' B B' : Int} (hp : p = a * b) (l : A ≤ a) (h : a ≤ A') (l' : B ≤ b) (h' : b ≤ B') :
    A * b + B * a - A * B ≤ p ∧ A' * b + B' * a - A' * B' ≤ p ∧ p ≤ A' * b + B * a - A' * B ∧ p ≤ A * b + B' * a - A * B' := by
  subst hp
  have h1 := Int.mul_nonneg (show 0 ≤ a - A by omega) (show 0 ≤ b - B by omega); have h2 := Int.mul_nonneg (show 0 ≤ A' - a by omega) (show 0 ≤ B' - b by omega)
  have h3 := Int.mul_nonneg (show 0 ≤ A' - a by omega) (show 0 ≤ b - B by omega); have h4 := Int.mul_nonneg (show 0 ≤ a - A by omega) (show 0 ≤ B' - b by omega)
  have expand (a b c d : Int) : (a - c) * (b - d) = a * b - d * a - c * b + c * d := by rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm a d]; omega
  have e2 : (A' - a) * (B' - b) = (a - A') * (b - B') := by rw [← Int.neg_mul_neg]; congr 1 <;> omega
  have e3 : (A' - a) * (b - B) = -((a - A') * (b - B)) := by rw [← Int.neg_mul]; congr 1; omega
  have e4 : (a - A) * (B' - b) = -((a - A) * (b - B')) := by rw [← Int.mul_neg]; congr 1; omega
  rw [expand] at h1; rw [e2, expand] at h2; rw [e3, expand] at h3; rw [e4, expand] at h4; omega
theorem product_add {a b c d p q r : Int} (ha : a = c + d) (hp : p = a * b) (hq : q = c * b) (hr : r = d * b) : p = q + r := by rw [hp, ha, hq, hr, Int.add_mul]
theorem product_sub {a b c d p q r : Int} (ha : a = c - d) (hp : p = a * b) (hq : q = c * b) (hr : r = d * b) : p = q - r := by rw [hp, ha, hq, hr, Int.sub_mul]
end Dotnet.Walk

namespace Dotnet.Calendar


structure Date where
  year : Nat
  month : Nat
  day : Nat
deriving DecidableEq

/-- How long a month is. A year is a leap year if 4 divides it, but not if 100 does, unless 400 does. -/
def daysIn (year month : Nat) : Nat :=
  if month = 2 then
    if year % 4 = 0 ∧ (year % 100 ≠ 0 ∨ year % 400 = 0) then 29 else 28
  else if month = 4 ∨ month = 6 ∨ month = 9 ∨ month = 11 then 30
  else 31

/-- The day after a date. -/
def Date.next (d : Date) : Date :=
  if d.day < daysIn d.year d.month then ⟨d.year, d.month, d.day + 1⟩
  else if d.month < 12 then ⟨d.year, d.month + 1, 1⟩
  else ⟨d.year + 1, 1, 1⟩

/-- The date that many days after 1 January of the year 1. -/
def dateAfter (days : Nat) : Date := Nat.repeat Date.next days ⟨1, 1, 1⟩



/-! Years are counted from March here, so that the leap day is the last day. `c` is the century, `q` the year in it, `s` the day in the year. -/
def c (n : Nat) : Nat := (4 * n + 1227) / 146097
def w (n : Nat) : Nat := (4 * n + 1227) % 146097 / 4
def q (n : Nat) : Nat := (4 * w n + 3) / 1461
def s (n : Nat) : Nat := (4 * w n + 3) % 1461 / 4
def mon (s : Nat) : Nat := (2141 * s + 197913) / 65536
def dom (s : Nat) : Nat := (2141 * s + 197913) % 65536 / 2141 + 1

def long (c q : Nat) : Prop := (q + 1) % 4 = 0 ∧ (q ≠ 99 ∨ c % 4 = 3)

theorem w_lt (n : Nat) : w n ≤ 36524 := by unfold w; omega

theorem ranges (n : Nat) : q n ≤ 99 ∧ s n ≤ 365 := by
  have := w_lt n
  unfold q s; omega

theorem four_later (x m : Nat) (h : 4 < m) :
    (x % m + 4 < m ∧ (x + 4) % m = x % m + 4 ∧ (x + 4) / m = x / m) ∨
    (m ≤ x % m + 4 ∧ (x + 4) % m + m = x % m + 4 ∧ (x + 4) / m = x / m + 1) := by
  have a := Nat.div_add_mod x m
  have b := Nat.mod_lt x (Nat.lt_trans (by decide : 0 < 4) h)
  by_cases k : x % m + 4 < m
  · refine .inl ⟨k, ?_⟩
    have e : x + 4 = (x % m + 4) + m * (x / m) := by omega
    rw [e, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by omega), Nat.mod_eq_of_lt k, Nat.div_eq_of_lt k]
    omega
  · refine .inr ⟨by omega, ?_⟩
    have e : x + 4 = (x % m + 4 - m) + m * (x / m + 1) := by rw [Nat.mul_add]; omega
    rw [e, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by omega), Nat.mod_eq_of_lt (a := x % m + 4 - m) (by omega), Nat.div_eq_of_lt (a := x % m + 4 - m) (by omega)]
    omega

/-- The next day in a century. -/
theorem century (n : Nat) :
    (w (n + 1) = w n + 1 ∧ c (n + 1) = c n ∧ (w n < 36523 ∨ w n = 36523 ∧ c n % 4 = 3)) ∨
    (w (n + 1) = 0 ∧ c (n + 1) = c n + 1 ∧ (w n = 36524 ∧ c n % 4 = 3 ∨ w n = 36523 ∧ c n % 4 ≠ 3)) := by
  have a := four_later (4 * n + 1227) 146097 (by decide)
  have b := Nat.div_add_mod (4 * n + 1227) 146097
  have d := Nat.mod_lt (4 * n + 1227) (by decide : 146097 > 0)
  have e : 4 * (n + 1) + 1227 = 4 * n + 1227 + 4 := by omega
  unfold w c
  rw [e]
  generalize (4 * n + 1227 + 4) % 146097 = r' at *
  generalize (4 * n + 1227 + 4) / 146097 = k' at *
  generalize (4 * n + 1227) % 146097 = r at *
  generalize (4 * n + 1227) / 146097 = k at *
  have m : (k + r) % 4 = 3 := by omega
  clear b e
  rcases a with ⟨a, h, i⟩ | ⟨a, h, i⟩ <;> subst i <;> omega

/-- The next day in a century, by years that begin in March. -/
theorem year (u : Nat) :
    ((4 * (u + 1) + 3) % 1461 / 4 = (4 * u + 3) % 1461 / 4 + 1 ∧ (4 * (u + 1) + 3) / 1461 = (4 * u + 3) / 1461 ∧
      ((4 * u + 3) % 1461 / 4 < 364 ∨ (4 * u + 3) % 1461 / 4 = 364 ∧ ((4 * u + 3) / 1461 + 1) % 4 = 0)) ∨
    ((4 * (u + 1) + 3) % 1461 / 4 = 0 ∧ (4 * (u + 1) + 3) / 1461 = (4 * u + 3) / 1461 + 1 ∧
      ((4 * u + 3) % 1461 / 4 = 365 ∧ ((4 * u + 3) / 1461 + 1) % 4 = 0 ∨ (4 * u + 3) % 1461 / 4 = 364 ∧ ((4 * u + 3) / 1461 + 1) % 4 ≠ 0)) := by
  have a := four_later (4 * u + 3) 1461 (by decide)
  have b := Nat.div_add_mod (4 * u + 3) 1461
  have d := Nat.mod_lt (4 * u + 3) (by decide : 1461 > 0)
  have e : 4 * (u + 1) + 3 = 4 * u + 3 + 4 := by omega
  rw [e]
  generalize (4 * u + 3 + 4) % 1461 = r' at *
  generalize (4 * u + 3 + 4) / 1461 = k' at *
  generalize (4 * u + 3) % 1461 = r at *
  generalize (4 * u + 3) / 1461 = k at *
  have m : (k + r) % 4 = 3 := by omega
  clear b e
  rcases a with ⟨a, h, i⟩ | ⟨a, h, i⟩ <;> subst i <;> omega

/-- The next day in years that begin in March. -/
theorem step (n : Nat) :
    (s (n + 1) = s n + 1 ∧ q (n + 1) = q n ∧ c (n + 1) = c n ∧ (s n < 364 ∨ s n = 364 ∧ long (c n) (q n))) ∨
    (s (n + 1) = 0 ∧ 100 * c (n + 1) + q (n + 1) = 100 * c n + q n + 1 ∧ (s n = 365 ∧ long (c n) (q n) ∨ s n = 364 ∧ ¬ long (c n) (q n))) := by
  have b := century n
  have y := year (w n)
  have z := Nat.div_add_mod (4 * w n + 3) 1461
  unfold long s q
  rcases b with ⟨b, h, k⟩ | ⟨b, h, k⟩
  · rw [b, h]
    generalize (4 * (w n + 1) + 3) % 1461 = r' at *
    generalize (4 * (w n + 1) + 3) / 1461 = k' at *
    generalize (4 * w n + 3) % 1461 = r at *
    generalize (4 * w n + 3) / 1461 = k at *
    omega
  · rw [b, h]
    rcases k with ⟨k, l⟩ | ⟨k, l⟩ <;> rw [k] <;> omega



def bump (s : Nat) : Nat := if s < 306 then 0 else 1
def month (s : Nat) : Nat := if s < 306 then mon s else mon s - 12
def early (m : Nat) : Nat := if m = 2 then 28 else if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30 else 31

/-- The twelve months, day by day, without 29 February. -/
theorem inside : ∀ s < 364,
    (dom s < early (month s) ∧ month (s + 1) = month s ∧ dom (s + 1) = dom s + 1 ∧ bump (s + 1) = bump s) ∨
    (dom s = early (month s) ∧ month s < 12 ∧ month s ≠ 2 ∧ month (s + 1) = month s + 1 ∧ dom (s + 1) = 1 ∧ bump (s + 1) = bump s) ∨
    (dom s = 31 ∧ month s = 12 ∧ month (s + 1) = 1 ∧ dom (s + 1) = 1 ∧ bump s = 0 ∧ bump (s + 1) = 1) := by
  decide +kernel

/-- The date by the short way. -/
def quick (n : Nat) : Date := ⟨100 * c n + q n + bump (s n), month (s n), dom (s n)⟩

theorem early_le (y m : Nat) : early m ≤ daysIn y m := by
  unfold early daysIn; split <;> (try split) <;> omega

theorem early_eq (y m : Nat) (h : m ≠ 2) : daysIn y m = early m := by
  unfold early daysIn; simp [h]

instance (c q : Nat) : Decidable (long c q) := by unfold long; infer_instance

theorem february (c q : Nat) (h : q ≤ 99) : daysIn (100 * c + q + 1) 2 = if long c q then 29 else 28 := by
  unfold daysIn long
  simp only [ite_true]
  congr 1
  apply propext
  omega

theorem quick_next (n : Nat) : quick (n + 1) = (quick n).next := by
  have r := ranges n
  have f := february (c n) (q n) r.1
  have a364 : bump 364 = 1 ∧ month 364 = 2 ∧ dom 364 = 28 ∧ bump 365 = 1 ∧ month 365 = 2 ∧ dom 365 = 29 ∧
    bump 0 = 0 ∧ month 0 = 3 ∧ dom 0 = 1 := by decide
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := a364
  rcases step n with ⟨hs, hq, hc, h | ⟨h, l⟩⟩ | ⟨hs, hy, ⟨h, l⟩ | ⟨h, l⟩⟩
  · have e := early_le (100 * c n + q n + bump (s n)) (month (s n))
    unfold quick Date.next
    rw [hs, hq, hc]
    rcases inside (s n) h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6⟩
    · simp only [h2, h3, h4]
      rw [ite_eq_left (Nat.lt_of_lt_of_le h1 e)]
    · simp only [h4, h5, h6]
      rw [early_eq _ _ h3, ite_eq_right (by omega), ite_eq_left h2]
    · simp only [h1, h2, h3, h4, h5, h6]
      rfl
  · unfold quick Date.next
    simp only [hs, hq, hc, h, a1, a2, a3, a4, a5, a6, f, ite_eq_left l]
    rfl
  · unfold quick Date.next
    simp only [hs, hy, h, a4, a5, a6, a7, a8, a9, f, ite_eq_left l]
    rfl
  · unfold quick Date.next
    simp only [hs, hy, h, a1, a2, a3, a7, a8, a9, f, ite_eq_right l]
    rfl

theorem quick_right (n : Nat) : quick n = dateAfter n := by
  induction n with
  | zero => decide +kernel
  | succ n h => rw [quick_next, h]; rfl



/-- The days before the year that many years after the year 1. -/
def before (y : Nat) : Nat := 365 * y + y / 4 - y / 100 + y / 400

theorem before_step (y : Nat) : before y + 365 ≤ before (y + 1) := by unfold before; omega

theorem before_mono (a k : Nat) : before a ≤ before (a + k) := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k h => have := before_step (a + k); rw [← Nat.add_assoc]; omega

theorem before_unique (a b n : Nat) (h1 : before a ≤ n) (h2 : n < before (a + 1)) (h3 : before b ≤ n) (h4 : n < before (b + 1)) : a = b := by
  rcases Nat.lt_trichotomy a b with h | h | h
  · have := before_mono (a + 1) (b - (a + 1)); rw [show a + 1 + (b - (a + 1)) = b by omega] at this; omega
  · exact h
  · have := before_mono (b + 1) (a - (b + 1)); rw [show b + 1 + (a - (b + 1)) = a by omega] at this; omega

theorem before_split (c q : Nat) (h : q ≤ 99) : before (100 * c + q) = 36524 * c + c / 4 + 365 * q + q / 4 := by
  unfold before
  have a : (100 * c + q) / 100 = c := by omega
  have b : (100 * c + q) / 400 = c / 4 := by omega
  have d : (100 * c + q) / 4 = 25 * c + q / 4 := by omega
  rw [a, b, d]; omega

theorem century_split (m : Nat) :
    let c := (4 * m + 3) / 146097; let w := (4 * m + 3) % 146097 / 4
    m = 36524 * c + c / 4 + w ∧ (w ≤ 36523 ∨ w = 36524 ∧ c % 4 = 3) := by
  intro c w
  have b := Nat.div_add_mod (4 * m + 3) 146097
  have d := Nat.mod_lt (4 * m + 3) (by decide : 146097 > 0)
  show m = 36524 * ((4 * m + 3) / 146097) + ((4 * m + 3) / 146097) / 4 + (4 * m + 3) % 146097 / 4 ∧ ((4 * m + 3) % 146097 / 4 ≤ 36523 ∨ (4 * m + 3) % 146097 / 4 = 36524 ∧ ((4 * m + 3) / 146097) % 4 = 3)
  generalize (4 * m + 3) % 146097 = r at *
  generalize (4 * m + 3) / 146097 = k at *
  have e : (k + r) % 4 = 3 := by omega
  omega

theorem year_split (w : Nat) :
    let q := (4 * w + 3) / 1461; let s := (4 * w + 3) % 1461 / 4
    w = 365 * q + q / 4 + s ∧ (s ≤ 364 ∨ s = 365 ∧ q % 4 = 3) := by
  intro q s
  have b := Nat.div_add_mod (4 * w + 3) 1461
  have d := Nat.mod_lt (4 * w + 3) (by decide : 1461 > 0)
  show w = 365 * ((4 * w + 3) / 1461) + ((4 * w + 3) / 1461) / 4 + (4 * w + 3) % 1461 / 4 ∧ ((4 * w + 3) % 1461 / 4 ≤ 364 ∨ (4 * w + 3) % 1461 / 4 = 365 ∧ ((4 * w + 3) / 1461) % 4 = 3)
  generalize (4 * w + 3) % 1461 = r at *
  generalize (4 * w + 3) / 1461 = k at *
  have e : (k + r) % 4 = 3 := by omega
  omega

/-- Century and year of a day, both counted from 0, lie around it. -/
theorem around (m c q s w : Nat) (h1 : m = 36524 * c + c / 4 + w) (h2 : w ≤ 36523 ∨ w = 36524 ∧ c % 4 = 3)
    (h3 : w = 365 * q + q / 4 + s) (h4 : s ≤ 364 ∨ s = 365 ∧ q % 4 = 3) :
    q ≤ 99 ∧ m = before (100 * c + q) + s ∧ m < before (100 * c + q + 1) := by
  have a : q ≤ 99 := by omega
  refine ⟨a, by rw [before_split c q a]; omega, ?_⟩
  by_cases h : q = 99
  · subst h
    rw [show 100 * c + 99 + 1 = 100 * (c + 1) + 0 by omega, before_split (c + 1) 0 (by omega)]; omega
  · rw [show 100 * c + q + 1 = 100 * c + (q + 1) by omega, before_split c (q + 1) (by omega)]; omega

/-- The year by the way that begins in January is the year by the way that begins in March. -/
theorem two_ways (n : Nat) :
    100 * ((4 * n + 3) / 146097) + (4 * ((4 * n + 3) % 146097 / 4) + 3) / 1461 + 1 = 100 * c n + q n + (if s n < 306 then 0 else 1) := by
  have a := century_split n
  have b := year_split ((4 * n + 3) % 146097 / 4)
  have d := century_split (n + 306)
  have e := year_split (w n)
  rw [show 4 * (n + 306) + 3 = 4 * n + 1227 by omega] at d
  obtain ⟨_, f1, f2⟩ := around _ _ _ _ _ a.1 a.2 b.1 b.2
  obtain ⟨_, g1, g2⟩ := around _ _ _ _ _ d.1 d.2 e.1 e.2
  change n + 306 = before (100 * c n + q n) + s n at g1
  change n + 306 < before (100 * c n + q n + 1) at g2
  generalize 100 * ((4 * n + 3) / 146097) + (4 * ((4 * n + 3) % 146097 / 4) + 3) / 1461 = B at *
  generalize 100 * c n + q n = A at *
  have r := (ranges n).2
  split
  · cases A with
    | zero => unfold before at g1; omega
    | succ A =>
      have h := before_step A
      have := before_unique B A n (by omega) (by omega) (by omega) (by omega)
      omega
  · have h := before_step A
    have := before_unique B A n (by omega) (by omega) (by omega) (by omega)
    omega




def cum (leap : Bool) (i : Nat) : Nat := (if leap then [0, 31, 60, 91, 121, 152, 182, 213, 244, 274, 305, 335, 366] else [0, 31, 59, 90, 120, 151, 181, 212, 243, 273, 304, 334, 365]).getD i 0
def leaps (y : Nat) : Bool := decide (y % 4 = 0 ∧ (y % 16 = 0 ∨ y % 25 ≠ 0))
theorem before_leap (y : Nat) : before (y + 1) = before y + 365 + if leaps (y + 1) then 1 else 0 := by
  have small : ∀ r < 400, before (r + 1) = before r + 365 + if leaps (r + 1) then 1 else 0 := by decide +kernel
  have h := small (y % 400) (Nat.mod_lt _ (by decide))
  have same : leaps (y + 1) = leaps (y % 400 + 1) := by
    unfold leaps
    rw [show (y + 1) % 4 = (y % 400 + 1) % 4 by omega, show (y + 1) % 16 = (y % 400 + 1) % 16 by omega, show (y + 1) % 25 = (y % 400 + 1) % 25 by omega]
  rw [same]
  have one : before y = 146097 * (y / 400) + before (y % 400) := by unfold before; omega
  have two : before (y + 1) = 146097 * (y / 400) + before (y % 400 + 1) := by unfold before; omega
  rw [one, two, h]; omega
theorem table_spring : ∀ s < 306, ∀ l : Bool, 1 ≤ month s ∧ month s ≤ 12 ∧ 1 ≤ dom s ∧ dom s ≤ 31 ∧ cum l (month s - 1) + dom s = 60 + (if l then 1 else 0) + s ∧ cum l (month s - 1) + dom s ≤ cum l (month s) := by decide +kernel
theorem table_winter : ∀ t < 60, ∀ l : Bool, t = 59 ∧ l = false ∨ 1 ≤ month (306 + t) ∧ month (306 + t) ≤ 12 ∧ 1 ≤ dom (306 + t) ∧ dom (306 + t) ≤ 31 ∧ cum l (month (306 + t) - 1) + dom (306 + t) = t + 1 ∧ cum l (month (306 + t) - 1) + dom (306 + t) ≤ cum l (month (306 + t)) := by decide +kernel
/-- The number of a day, put together again from its date. -/
theorem quick_day (n : Nat) : let d := quick n
    1 ≤ d.year ∧ 1 ≤ d.month ∧ d.month ≤ 12 ∧ 1 ≤ d.day ∧ d.day ≤ 31 ∧ before (d.year - 1) + cum (leaps d.year) (d.month - 1) + d.day = n + 1 ∧
    cum (leaps d.year) (d.month - 1) + d.day ≤ cum (leaps d.year) d.month := by
  have h1 := century_split (n + 306)
  rw [show 4 * (n + 306) + 3 = 4 * n + 1227 by omega] at h1
  have h2 := year_split (w n)
  obtain ⟨a1, a2⟩ := h1; obtain ⟨b1, b2⟩ := h2
  obtain ⟨_, e, f⟩ := around (n + 306) (c n) (q n) (s n) (w n) a1 a2 b1 b2
  have r := (ranges n).2
  have g := before_leap (100 * c n + q n)
  intro d
  show 1 ≤ 100 * c n + q n + bump (s n) ∧ 1 ≤ month (s n) ∧ month (s n) ≤ 12 ∧ 1 ≤ dom (s n) ∧ dom (s n) ≤ 31 ∧
    before (100 * c n + q n + bump (s n) - 1) + cum (leaps (100 * c n + q n + bump (s n))) (month (s n) - 1) + dom (s n) = n + 1 ∧
    cum (leaps (100 * c n + q n + bump (s n))) (month (s n) - 1) + dom (s n) ≤ cum (leaps (100 * c n + q n + bump (s n))) (month (s n))
  generalize 100 * c n + q n = y at *
  generalize s n = t at *
  by_cases h : t < 306
  · rw [show bump t = 0 from ite_eq_left h, Nat.add_zero]
    have z : 1 ≤ y := by
      rcases Nat.eq_zero_or_pos y with k | k
      · subst k; have : before 0 = 0 := rfl; omega
      · exact k
    obtain ⟨u1, u2, u3, u4, u5, u6⟩ := table_spring t h (leaps y)
    have g' := before_leap (y - 1)
    rw [show y - 1 + 1 = y by omega] at g'
    refine ⟨z, u1, u2, u3, u4, ?_, u6⟩
    cases h' : leaps y <;> rw [h'] at g' u5 <;> simp only [Bool.false_eq_true, ite_false, ite_true] at g' u5 <;> omega
  · rw [show bump t = 1 from ite_eq_right h, Nat.add_sub_cancel]
    have l : t ≠ 365 ∨ leaps (y + 1) = true := by
      cases k' : leaps (y + 1) with
      | true => exact .inr rfl
      | false => rw [k'] at g; simp only [Bool.false_eq_true, ite_false] at g; exact .inl (by omega)
    have k := table_winter (t - 306) (by omega) (leaps (y + 1))
    rw [show 306 + (t - 306) = t by omega] at k
    rcases k with ⟨k, k'⟩ | ⟨u1, u2, u3, u4, u5, u6⟩
    · rcases l with l | l
      · omega
      · rw [l] at k'; cases k'
    · exact ⟨by omega, u1, u2, u3, u4, by omega, u6⟩
theorem cum_mono : ∀ l : Bool, ∀ i < 12, ∀ j < 13, i < j → cum l (i + 1) ≤ cum l j := by decide +kernel
theorem cum_end (l : Bool) : cum l 12 = 365 + if l then 1 else 0 := by cases l <;> rfl
theorem cum_year (l : Bool) (i : Nat) (h : i ≤ 12) : cum l i ≤ 365 + if l then 1 else 0 := by
  have : ∀ l : Bool, ∀ i < 13, cum l i ≤ 365 + if l then 1 else 0 := by decide +kernel
  exact this l i (by omega)
/-- Two ways to write a day are the same date. -/
theorem same_date {y m d y' m' d' : Nat} (hy : 1 ≤ y) (hy' : 1 ≤ y') (hm : 1 ≤ m) (hm' : 1 ≤ m') (gm : m ≤ 12) (gm' : m' ≤ 12) (hd : 1 ≤ d) (hd' : 1 ≤ d')
    (l : cum (leaps y) (m - 1) + d ≤ cum (leaps y) m) (l' : cum (leaps y') (m' - 1) + d' ≤ cum (leaps y') m')
    (e : before (y - 1) + cum (leaps y) (m - 1) + d = before (y' - 1) + cum (leaps y') (m' - 1) + d') : y = y' ∧ m = m' ∧ d = d' := by
  have g := before_leap (y - 1); have g' := before_leap (y' - 1)
  rw [show y - 1 + 1 = y by omega] at g; rw [show y' - 1 + 1 = y' by omega] at g'
  have t := cum_year (leaps y) m gm; have t' := cum_year (leaps y') m' gm'
  have u : y - 1 = y' - 1 := by
    apply before_unique (y - 1) (y' - 1) (before (y - 1) + cum (leaps y) (m - 1) + d - 1) (by omega) _ (by omega) _
    · rw [show y - 1 + 1 = y by omega]; omega
    · rw [show y' - 1 + 1 = y' by omega]; omega
  have v : y = y' := by omega
  subst v
  have w : m = m' := by
    rcases Nat.lt_trichotomy m m' with h | h | h
    · have := cum_mono (leaps y) (m - 1) (by omega) (m' - 1) (by omega) (by omega); rw [show m - 1 + 1 = m by omega] at this; omega
    · exact h
    · have := cum_mono (leaps y) (m' - 1) (by omega) (m - 1) (by omega) (by omega); rw [show m' - 1 + 1 = m' by omega] at this; omega
  subst w
  exact ⟨rfl, rfl, by omega⟩
theorem quick_of {n y m d : Nat} (hy : 1 ≤ y) (hm : 1 ≤ m) (gm : m ≤ 12) (hd : 1 ≤ d) (l : cum (leaps y) (m - 1) + d ≤ cum (leaps y) m)
    (e : before (y - 1) + cum (leaps y) (m - 1) + d = n + 1) : quick n = ⟨y, m, d⟩ := by
  obtain ⟨a1, a2, a3, a4, _, a6, a7⟩ := quick_day n
  obtain ⟨b1, b2, b3⟩ := same_date a1 hy a2 hm a3 gm a4 hd a7 l (a6.trans e.symm)
  rw [← b1, ← b2, ← b3]
/-- Days and dates have the same order. -/
theorem quick_order (n k : Nat) (h : n < k) : (quick n).year < (quick k).year ∨ (quick n).year = (quick k).year ∧ ((quick n).month < (quick k).month ∨ (quick n).month = (quick k).month ∧ (quick n).day < (quick k).day) := by
  obtain ⟨a1, a2, a3, a4, _, a6, a7⟩ := quick_day n
  obtain ⟨b1, b2, b3, b4, _, b6, b7⟩ := quick_day k
  generalize quick n = x at *; generalize quick k = z at *
  rcases Nat.lt_trichotomy x.year z.year with h1 | h1 | h1
  · exact .inl h1
  · refine .inr ⟨h1, ?_⟩
    rw [h1] at a6 a7
    rcases Nat.lt_trichotomy x.month z.month with h2 | h2 | h2
    · exact .inl h2
    · rw [h2] at a6; exact .inr ⟨h2, by omega⟩
    · have := cum_mono (leaps z.year) (z.month - 1) (by omega) (x.month - 1) (by omega) (by omega); rw [show z.month - 1 + 1 = z.month by omega] at this; omega
  · have g := before_leap (z.year - 1); rw [show z.year - 1 + 1 = z.year by omega] at g
    have t := cum_year (leaps z.year) z.month b3
    have m := before_mono z.year (x.year - 1 - z.year); rw [show z.year + (x.year - 1 - z.year) = x.year - 1 by omega] at m
    omega

theorem or_three (x : BitVec 32) : (x ||| 3#32).toNat = 4 * (x.toNat / 4) + 3 := by
  rw [BitVec.toNat_or]
  have a := Nat.two_pow_add_eq_or_of_lt (i := 2) (b := x.toNat % 4) (Nat.mod_lt _ (by decide)) (x.toNat / 4)
  have b := Nat.two_pow_add_eq_or_of_lt (i := 2) (b := 3) (by decide) (x.toNat / 4)
  have d : x.toNat = 2 ^ 2 * (x.toNat / 4) ||| x.toNat % 4 := by rw [← a]; omega
  have e : ∀ r < 4, r ||| 3 = 3 := by decide
  rw [show (3#32).toNat = 3 from rfl]
  conv => lhs; rw [d]
  rw [Nat.or_assoc, e _ (Nat.mod_lt _ (by decide)), ← b]
theorem mask (x : BitVec 64) : (x &&& 4611686018427387903#64).toNat = x.toNat % 2 ^ 62 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod _ 62
theorem quarters (x : BitVec 64) (h : x.toNat % 2 ^ 62 < 5337600 * 864000000000) :
    (((x &&& 4611686018427387903#64) / 216000000000#64).setWidth 32 ||| 3#32).toNat = 4 * (x.toNat % 2 ^ 62 / 864000000000) + 3 := by
  rw [or_three, BitVec.toNat_setWidth, BitVec.toNat_udiv, mask]
  rw [show (216000000000#64).toNat = 216000000000 from rfl]
  generalize x.toNat % 2 ^ 62 = t at *
  omega
theorem trick (w : Nat) (h : w ≤ 36524) :
    2939745 * (4 * w + 3) % 4294967296 / 11758980 = (4 * w + 3) % 1461 / 4 := by
  have a := Nat.div_add_mod (4 * w + 3) 1461
  have b := Nat.mod_lt (4 * w + 3) (by decide : 1461 > 0)
  generalize (4 * w + 3) % 1461 = r at *
  generalize (4 * w + 3) / 1461 = q at *
  rw [← a]
  have d : 2939745 * (1461 * q + r) = 149 * q + 2939745 * r + 4294967296 * q := by omega
  rw [d, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  omega
theorem in_year (x : BitVec 32) (n : Nat) (h : x.toNat = 4 * n + 3) (b : n < 5337600) :
    ((((2939745#32).setWidth 64 * (((x + 1224#32) % 146097#32) ||| 3#32).setWidth 64).setWidth 32 / 11758980#32).setWidth 16).setWidth 32 = BitVec.ofNat 32 (s n) := by
  have l := w_lt n
  have k := (ranges n).2
  have e : (((x + 1224#32) % 146097#32) ||| 3#32).toNat = 4 * w n + 3 := by
    rw [or_three, BitVec.toNat_umod, BitVec.toNat_add, h]
    unfold w
    rw [show (1224#32).toNat = 1224 from rfl, show (146097#32).toNat = 146097 from rfl, Nat.mod_eq_of_lt (a := 4 * n + 3 + 1224) (by omega)]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_udiv, BitVec.toNat_mul, e, BitVec.toNat_ofNat]
  have t := trick (w n) l
  change _ = s n at t
  rw [show 2939745 % 2 ^ 32 % 2 ^ 64 = 2939745 from rfl, show 11758980 % 2 ^ 32 = 11758980 from rfl,
    Nat.mod_eq_of_lt (a := 4 * w n + 3) (by omega), Nat.mod_eq_of_lt (a := 2939745 * (4 * w n + 3)) (by omega)]
  rw [show (2 : Nat) ^ 32 = 4294967296 from rfl, t]
  have i : ∀ s < 366, s % 2 ^ 16 % 4294967296 = s % 4294967296 := by decide +kernel
  exact i _ (by omega)
theorem table_month : ∀ s < 366, ((((2141#32 * BitVec.ofNat 32 s) + 197913#32).sshiftRight' 16#32).setWidth 16).setWidth 32 -
    (if (BitVec.ofNat 32 s).slt 306#32 then 0#32 else 12#32) = BitVec.ofNat 32 (month s) := by decide +kernel
theorem table_day : ∀ s < 366, ((((2141#32 * BitVec.ofNat 32 s) + 197913#32).setWidth 16).setWidth 32).sdiv 2141#32 + 1#32 = BitVec.ofNat 32 (dom s) := by decide +kernel

/-- What `DateTime.Year` calculates from the 64 bits of the date. -/
def yearCode (d : BitVec 64) : BitVec 32 :=
  let x : BitVec 32 := ((d &&& 4611686018427387903#64) / 216000000000#64).setWidth 32 ||| 3#32
  1#32 + ((100#32 * (x / 146097#32)) + (((x - ((x / 146097#32) * 146097#32)) ||| 3#32) / 1461#32))
/-- The day in the year that begins in March. -/
def marchCode (d : BitVec 64) : BitVec 32 :=
  ((((2939745#32).setWidth 64 * (((((((d &&& 4611686018427387903#64) / 216000000000#64).setWidth 32 ||| 3#32) + 1224#32) % 146097#32) ||| 3#32)).setWidth 64).setWidth 32 / 11758980#32).setWidth 16).setWidth 32
def monthCode (d : BitVec 64) : BitVec 32 :=
  (((2141#32 * marchCode d) + 197913#32).sshiftRight' 16#32).setWidth 16 |>.setWidth 32 |> (· - (if (marchCode d).slt 306#32 then 0#32 else 12#32))
def dayCode (d : BitVec 64) : BitVec 32 :=
  ((((2141#32 * marchCode d) + 197913#32).setWidth 16).setWidth 32).sdiv 2141#32 + 1#32
/-- What `DateTime.GetDate` calculates: year, month and day at once. -/
def partCode (d : BitVec 64) : BitVec 64 :=
  let x : BitVec 32 := (((d &&& 4611686018427387903#64) / 216000000000#64).setWidth 32 ||| 3#32) + 1224#32
  (2939745#32).setWidth 64 * ((x - ((x / 146097#32) * 146097#32)) ||| 3#32).setWidth 64
def dayInYear (d : BitVec 64) : BitVec 32 := (partCode d).setWidth 32 / 11758980#32
def yearPart (d : BitVec 64) : BitVec 32 :=
  let y : BitVec 32 := (100#32 * (((((d &&& 4611686018427387903#64) / 216000000000#64).setWidth 32 ||| 3#32) + 1224#32) / 146097#32)) + (partCode d >>> 32#32).setWidth 32
  if (dayInYear d).ult 306#32 then y else y + 1#32
def monthPart (d : BitVec 64) : BitVec 32 :=
  let m : BitVec 32 := ((2141#32 * dayInYear d) + 197913#32) >>> 16#32
  if (dayInYear d).ult 306#32 then m else m - 12#32
def dayPart (d : BitVec 64) : BitVec 32 := ((((2141#32 * dayInYear d) + 197913#32).setWidth 16).setWidth 32).sdiv 2141#32 + 1#32

/-- What `DateTime.DayOfYear` calculates. -/
def yearDayCode (d : BitVec 64) : BitVec 32 :=
  1#32 + (((((((((d &&& 4611686018427387903#64) / 216000000000#64).setWidth 32 ||| 3#32) % 146097#32) ||| 3#32) * 2939745#32) / 11758980#32)))

def yearZ (n : Int) : Int := ((quick n.toNat).year : Int)
def monthZ (n : Int) : Int := ((quick n.toNat).month : Int)
def dayZ (n : Int) : Int := ((quick n.toNat).day : Int)
def cumZ (l : Bool) (i : Int) : Int := (cum l i.toNat : Int)

section
variable {x : BitVec 64} {t n : Int}
theorem days_of (hx : ((x &&& 4611686018427387903#64).toNat : Int) = t) (le : t < 4611686400000000000) (hn : n = t / 864000000000) :
    x.toNat % 2 ^ 62 < 5337600 * 864000000000 ∧ x.toNat % 2 ^ 62 / 864000000000 = n.toNat ∧ n.toNat < 5337600 := by
  rw [mask] at hx; generalize x.toNat % 2 ^ 62 = u at *; omega
theorem march_is (hx : ((x &&& 4611686018427387903#64).toNat : Int) = t) (le : t < 4611686400000000000) (hn : n = t / 864000000000) : marchCode x = BitVec.ofNat 32 (s n.toNat) := by
  obtain ⟨a, b, d⟩ := days_of hx le hn
  have h := quarters x a; rw [b] at h
  exact in_year _ n.toNat h d
theorem is_month (hx : ((x &&& 4611686018427387903#64).toNat : Int) = t) (le : t < 4611686400000000000) (hn : n = t / 864000000000) : ((monthCode x).toNat : Int) = monthZ n := by
  have k := (ranges n.toNat).2
  unfold monthCode; rw [march_is hx le hn]
  show (((((2141#32 * BitVec.ofNat 32 (s n.toNat)) + 197913#32).sshiftRight' 16#32).setWidth 16).setWidth 32 - (if (BitVec.ofNat 32 (s n.toNat)).slt 306#32 then 0#32 else 12#32)).toNat = ((month (s n.toNat) : Nat) : Int)
  rw [table_month _ (by omega)]
  exact congrArg Nat.cast ((by decide +kernel : ∀ s < 366, (BitVec.ofNat 32 (month s)).toNat = month s) _ (by omega))
theorem is_day (hx : ((x &&& 4611686018427387903#64).toNat : Int) = t) (le : t < 4611686400000000000) (hn : n = t / 864000000000) : ((dayCode x).toNat : Int) = dayZ n := by
  have k := (ranges n.toNat).2
  unfold dayCode; rw [march_is hx le hn, table_day _ (by omega)]
  exact congrArg Nat.cast ((by decide +kernel : ∀ s < 366, (BitVec.ofNat 32 (dom s)).toNat = dom s) _ (by omega))
theorem rest_is (x : BitVec 32) : x - x / 146097#32 * 146097#32 = x % 146097#32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_umod, BitVec.toNat_udiv, show (146097#32).toNat = 146097 from rfl]
  have := x.isLt
  omega
theorem is_year (hx : ((x &&& 4611686018427387903#64).toNat : Int) = t) (le : t < 4611686400000000000) (hn : n = t / 864000000000) : ((yearCode x).toNat : Int) = yearZ n := by
  obtain ⟨a, b, d⟩ := days_of hx le hn
  have h := quarters x a; rw [b] at h
  have y := two_ways n.toNat
  have r := ranges n.toNat
  have g : c n.toNat ≤ 150 := by unfold c; omega
  show ((yearCode x).toNat : Int) = ((100 * c n.toNat + q n.toNat + bump (s n.toNat) : Nat) : Int)
  clear hn
  generalize n.toNat = m at *
  unfold yearCode
  generalize (((x &&& 4611686018427387903#64) / 216000000000#64).setWidth 32 ||| 3#32) = v at *
  have e : (v - v / 146097#32 * 146097#32).toNat = (4 * m + 3) % 146097 := by rw [rest_is, BitVec.toNat_umod, h]; rfl
  refine congrArg Nat.cast (?_ : _ = 100 * c m + q m + bump (s m))
  show (1#32 + (100#32 * (v / 146097#32) + (((v - v / 146097#32 * 146097#32) ||| 3#32) / 1461#32))).toNat = _
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_udiv, BitVec.toNat_udiv, or_three, e, h,
    show (146097#32).toNat = 146097 from rfl, show (1461#32).toNat = 1461 from rfl, show (100#32).toNat = 100 from rfl, show (1#32).toNat = 1 from rfl]
  change _ = 100 * c m + q m + bump (s m) at y
  have u : bump (s m) ≤ 1 := by unfold bump; split <;> omega
  generalize bump (s m) = B at *
  generalize (4 * m + 3) / 146097 = C at *
  generalize (4 * ((4 * m + 3) % 146097 / 4) + 3) / 1461 = Q at *
  omega
theorem part_is {m : Nat} (h : x.toNat % 2 ^ 62 < 5337600 * 864000000000) (b : x.toNat % 2 ^ 62 / 864000000000 = m) :
    (partCode x).toNat = 2939745 * (4 * w m + 3) ∧ ((((x &&& 4611686018427387903#64) / 216000000000#64).setWidth 32 ||| 3#32) + 1224#32).toNat = 4 * m + 1227 := by
  have k := quarters x h; rw [b] at k
  have l := w_lt m
  have d : m < 5337600 := by omega
  have e : ((((x &&& 4611686018427387903#64) / 216000000000#64).setWidth 32 ||| 3#32) + 1224#32).toNat = 4 * m + 1227 := by
    rw [BitVec.toNat_add, k, show (1224#32).toNat = 1224 from rfl]; omega
  refine ⟨?_, e⟩
  show ((2939745#32).setWidth 64 * (((((x &&& 4611686018427387903#64) / 216000000000#64).setWidth 32 ||| 3#32) + 1224#32) - ((((((x &&& 4611686018427387903#64) / 216000000000#64).setWidth 32 ||| 3#32) + 1224#32) / 146097#32) * 146097#32) ||| 3#32).setWidth 64).toNat = _
  rw [rest_is, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth, or_three, BitVec.toNat_umod, e]
  rw [show (146097#32).toNat = 146097 from rfl, show (2939745#32).toNat = 2939745 from rfl, show (4 * m + 1227) % 146097 / 4 = w m from rfl]
  omega
theorem dayInYear_is {m : Nat} (h : x.toNat % 2 ^ 62 < 5337600 * 864000000000) (b : x.toNat % 2 ^ 62 / 864000000000 = m) : dayInYear x = BitVec.ofNat 32 (s m) := by
  have k := (part_is h b).1; have l := w_lt m; have r := (ranges m).2
  apply BitVec.eq_of_toNat_eq
  rw [dayInYear, BitVec.toNat_udiv, BitVec.toNat_setWidth, k, show (11758980#32).toNat = 11758980 from rfl, show (2 : Nat) ^ 32 = 4294967296 from rfl, trick (w m) l, BitVec.toNat_ofNat]
  show s m = s m % 2 ^ 32
  omega
theorem yearHigh (u : Nat) (h : u ≤ 36524) : 2939745 * (4 * u + 3) / 4294967296 = (4 * u + 3) / 1461 := by
  have a := Nat.div_add_mod (4 * u + 3) 1461
  have b := Nat.mod_lt (4 * u + 3) (by decide : 1461 > 0)
  generalize (4 * u + 3) % 1461 = r at *
  generalize (4 * u + 3) / 1461 = q at *
  rw [← a]
  have d : 2939745 * (1461 * q + r) = 149 * q + 2939745 * r + 4294967296 * q := by omega
  rw [d, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (by omega), Nat.zero_add]
theorem is_yearPart (hx : ((x &&& 4611686018427387903#64).toNat : Int) = t) (le : t < 4611686400000000000) (hn : n = t / 864000000000) : ((yearPart x).toNat : Int) = yearZ n := by
  obtain ⟨a, b, d⟩ := days_of hx le hn
  show ((yearPart x).toNat : Int) = ((100 * c n.toNat + q n.toNat + bump (s n.toNat) : Nat) : Int)
  clear hn
  generalize n.toNat = m at *
  obtain ⟨p, e⟩ := part_is a b
  have l := w_lt m; have r := ranges m
  have g : c m ≤ 150 := by unfold c; omega
  have hi : ((partCode x >>> 32#32).setWidth 32).toNat = q m := by
    rw [BitVec.toNat_setWidth, BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, p, show (32#32).toNat = 32 from rfl, Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 32 = 4294967296 from rfl, yearHigh (w m) l]
    show q m % 4294967296 = q m; omega
  have y : ((100#32 * (((((x &&& 4611686018427387903#64) / 216000000000#64).setWidth 32 ||| 3#32) + 1224#32) / 146097#32)) + (partCode x >>> 32#32).setWidth 32).toNat = 100 * c m + q m := by
    rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_udiv, e, hi, show (146097#32).toNat = 146097 from rfl, show (100#32).toNat = 100 from rfl, show (4 * m + 1227) / 146097 = c m from rfl]; omega
  refine congrArg Nat.cast (?_ : _ = 100 * c m + q m + bump (s m))
  unfold yearPart
  rw [dayInYear_is a b]
  have z : (BitVec.ofNat 32 (s m)).ult 306#32 = decide (s m < 306) := by
    rw [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rfl
  simp only [z, decide_eq_true_eq]
  by_cases h : s m < 306
  · rw [ite_eq_left h, y, show bump (s m) = 0 from ite_eq_left h]; rfl
  · rw [ite_eq_right h, BitVec.toNat_add, y, show bump (s m) = 1 from ite_eq_right h, show (1#32).toNat = 1 from rfl]; omega
theorem table_monthPart : ∀ s < 366, ((if (BitVec.ofNat 32 s).ult 306#32 then ((2141#32 * BitVec.ofNat 32 s) + 197913#32) >>> 16#32 else (((2141#32 * BitVec.ofNat 32 s) + 197913#32) >>> 16#32) - 12#32) : BitVec 32).toNat = month s := by decide +kernel
theorem is_monthPart (hx : ((x &&& 4611686018427387903#64).toNat : Int) = t) (le : t < 4611686400000000000) (hn : n = t / 864000000000) : ((monthPart x).toNat : Int) = monthZ n := by
  obtain ⟨a, b, d⟩ := days_of hx le hn
  have k := (ranges n.toNat).2
  unfold monthPart; rw [dayInYear_is a b]
  exact congrArg Nat.cast (table_monthPart _ (by omega))
theorem is_dayPart (hx : ((x &&& 4611686018427387903#64).toNat : Int) = t) (le : t < 4611686400000000000) (hn : n = t / 864000000000) : ((dayPart x).toNat : Int) = dayZ n := by
  obtain ⟨a, b, d⟩ := days_of hx le hn
  have k := (ranges n.toNat).2
  unfold dayPart; rw [dayInYear_is a b, table_day _ (by omega)]
  exact congrArg Nat.cast ((by decide +kernel : ∀ s < 366, (BitVec.ofNat 32 (dom s)).toNat = dom s) _ (by omega))
end

/-! What the walk is told of a day and its date. All numbers have names there, so the equations come as arguments. -/
section
variable {n Y M D y i a p b e r4 r16 r25 k5 k5' k6 k6' : Int}
theorem date_limits (h : 0 ≤ n) (le : n < 5337600) (hY : Y = yearZ n) (hM : M = monthZ n) (hD : D = dayZ n) : (1 ≤ Y ∧ Y ≤ 14614) ∧ (1 ≤ M ∧ M ≤ 12) ∧ (1 ≤ D ∧ D ≤ 31) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := quick_day n.toNat
  subst hY hM hD; unfold yearZ monthZ dayZ
  generalize quick n.toNat = d at *
  have last : before 14614 = 5337653 := by rfl
  have : d.year ≤ 14614 := by
    rcases Nat.lt_or_ge 14614 d.year with h' | h'
    · have := before_mono 14614 (d.year - 1 - 14614); rw [show 14614 + (d.year - 1 - 14614) = d.year - 1 by omega] at this; omega
    · exact h'
  omega
theorem year_between {lo hi : Int} (h : 0 ≤ lo) (h1 : lo ≤ n) (h2 : n ≤ hi) (hY : Y = yearZ n) : yearZ lo ≤ Y ∧ Y ≤ yearZ hi := by
  have f := quick_order lo.toNat n.toNat; have g := quick_order n.toNat hi.toNat
  subst hY; unfold yearZ
  constructor
  · rcases Int.lt_or_eq_of_le h1 with l | l
    · have := f (by omega); omega
    · subst l; exact Int.le_refl _
  · rcases Int.lt_or_eq_of_le h2 with l | l
    · have := g (by omega); omega
    · subst l; exact Int.le_refl _
/-- That a day has this date: its number put together from year, month and day, and the day lies in the month. -/
def Belongs (n D a b e r4 r16 r25 k5 k5' k6 k6' : Int) : Prop :=
  ((r4 = 0 ∧ (r16 = 0 ∨ ¬r25 = 0)) ∧ b - a + e + k6 + D = n + 1 ∧ k6 + D ≤ k6') ∨ (¬(r4 = 0 ∧ (r16 = 0 ∨ ¬r25 = 0)) ∧ b - a + e + k5 + D = n + 1 ∧ k5 + D ≤ k5')
/-- Where the days before the month are the same in both kinds of years and the day is in the month in both, the kind of the year does not matter. -/
theorem belongs_both (h6 : b - a + e + k6 + D = n + 1) (l6 : k6 + D ≤ k6') (h5 : b - a + e + k5 + D = n + 1) (l5 : k5 + D ≤ k5') : Belongs n D a b e r4 r16 r25 k5 k5' k6 k6' := by
  unfold Belongs
  rcases Decidable.em (r4 = 0 ∧ (r16 = 0 ∨ ¬r25 = 0)) with h | h
  · exact .inl ⟨h, h6, l6⟩
  · exact .inr ⟨h, h5, l5⟩
theorem leaps_iff {Y : Nat} : leaps Y = true ↔ ((Y : Int) % 4 = 0 ∧ ((Y : Int) % 16 = 0 ∨ ¬(Y : Int) % 25 = 0)) := by
  unfold leaps; rw [decide_eq_true_eq]; omega
theorem belongs_iff {n Y M D : Nat} (pos : 1 ≤ Y) (hy : y = (Y : Int) - 1) (hi : i = (M : Int) - 1) (ha : a = y / 100) (hp : p = 1461 * y) (hb : b = p / 4) (he : e = a / 4)
    (h4 : r4 = (Y : Int) % 4) (h16 : r16 = (Y : Int) % 16) (h25 : r25 = (Y : Int) % 25)
    (hk5 : k5 = cumZ false i) (hk5' : k5' = cumZ false (M : Int)) (hk6 : k6 = cumZ true i) (hk6' : k6' = cumZ true (M : Int)) :
    Belongs (n : Int) (D : Int) a b e r4 r16 r25 k5 k5' k6 k6' ↔
      before (Y - 1) + cum (leaps Y) (M - 1) + D = n + 1 ∧ cum (leaps Y) (M - 1) + D ≤ cum (leaps Y) M := by
  have j : i.toNat = M - 1 := by omega
  have f : b - a + e = (before (Y - 1) : Nat) := by
    unfold before; omega
  unfold Belongs cumZ at *
  rw [j] at hk5 hk6; rw [Int.toNat_natCast] at hk5' hk6'
  rw [h4, h16, h25, ← leaps_iff, f]
  cases h : leaps Y <;> simp <;> omega
theorem date_belongs (h : 0 ≤ n) (hY : Y = yearZ n) (hM : M = monthZ n) (hD : D = dayZ n) (hy : y = Y - 1) (hi : i = M - 1) (ha : a = y / 100) (hp : p = 1461 * y) (hb : b = p / 4) (he : e = a / 4)
    (h4 : r4 = Y % 4) (h16 : r16 = Y % 16) (h25 : r25 = Y % 25)
    (hk5 : k5 = cumZ false i) (hk5' : k5' = cumZ false M) (hk6 : k6 = cumZ true i) (hk6' : k6' = cumZ true M) : Belongs n D a b e r4 r16 r25 k5 k5' k6 k6' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := quick_day n.toNat
  subst hY hM hD
  have := (belongs_iff (n := n.toNat) (D := (quick n.toNat).day) a1 hy hi ha hp hb he h4 h16 h25 hk5 hk5' hk6 hk6').mpr ⟨a6, a7⟩
  rwa [Int.toNat_of_nonneg h] at this
/-- The other way: a day that was put together from a date has that date. -/
theorem date_of (h : 0 ≤ n) (hY : 1 ≤ Y) (hM : 1 ≤ M) (hM' : M ≤ 12) (hD : 1 ≤ D) (hy : y = Y - 1) (hi : i = M - 1) (ha : a = y / 100) (hp : p = 1461 * y) (hb : b = p / 4) (he : e = a / 4)
    (h4 : r4 = Y % 4) (h16 : r16 = Y % 16) (h25 : r25 = Y % 25)
    (hk5 : k5 = cumZ false i) (hk5' : k5' = cumZ false M) (hk6 : k6 = cumZ true i) (hk6' : k6' = cumZ true M) (all : Belongs n D a b e r4 r16 r25 k5 k5' k6 k6') : Y = yearZ n ∧ M = monthZ n ∧ D = dayZ n := by
  obtain ⟨Y', rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ Y by omega)
  obtain ⟨M', rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ M by omega)
  obtain ⟨D', rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ D by omega)
  obtain ⟨n', rfl⟩ := Int.eq_ofNat_of_zero_le h
  obtain ⟨u, v⟩ := (belongs_iff (by omega) hy hi ha hp hb he h4 h16 h25 hk5 hk5' hk6 hk6').mp all
  have := quick_of (by omega) (by omega) (by omega) (by omega) v u
  unfold yearZ monthZ dayZ; rw [Int.toNat_natCast, this]; exact ⟨rfl, rfl, rfl⟩
theorem date_order {n k Y M D Y' M' D' : Int} (h : 0 ≤ n) (h' : 0 ≤ k) (hY : Y = yearZ n) (hM : M = monthZ n) (hD : D = dayZ n) (hY' : Y' = yearZ k) (hM' : M' = monthZ k) (hD' : D' = dayZ k) :
    (n < k ∧ (Y < Y' ∨ Y = Y' ∧ (M < M' ∨ M = M' ∧ D < D'))) ∨ (n = k ∧ Y = Y' ∧ M = M' ∧ D = D') ∨ (k < n ∧ (Y' < Y ∨ Y' = Y ∧ (M' < M ∨ M' = M ∧ D' < D))) := by
  have f := quick_order n.toNat k.toNat; have g := quick_order k.toNat n.toNat
  subst hY hM hD hY' hM' hD'; unfold yearZ monthZ dayZ
  rcases Int.lt_trichotomy n k with l | l | l
  · have := f (by omega); omega
  · subst l; omega
  · have := g (by omega); omega
theorem month_length (l : Bool) (h : 0 ≤ i) (h' : i ≤ 11) (hm : M = i + 1) : 28 ≤ cumZ l M - cumZ l i ∧ cumZ l M - cumZ l i ≤ 31 ∧ 28 * i ≤ cumZ l i ∧ cumZ l i ≤ 31 * i := by
  have all : ∀ l : Bool, ∀ j < 12, 28 ≤ (cum l (j + 1) : Int) - cum l j ∧ (cum l (j + 1) : Int) - cum l j ≤ 31 ∧ 28 * (j : Int) ≤ cum l j ∧ (cum l j : Int) ≤ 31 * j := by decide +kernel
  have := all l i.toNat (by omega)
  rw [show ((i.toNat : Nat) : Int) = i by omega] at this
  unfold cumZ; rw [show M.toNat = i.toNat + 1 by omega]; exact this
theorem month_pair (l : Bool) (h : 0 ≤ i) (h' : i ≤ 12) (k : 0 ≤ j) (k' : j ≤ 12) {p q : Int} (hc : p = cumZ l i) (hd : q = cumZ l j) :
    i = j ∧ p = q ∨ i < j ∧ p + 28 ≤ q ∨ j < i ∧ q + 28 ≤ p := by
  have all : ∀ l : Bool, ∀ i < 13, ∀ j < 13, i < j → cum l i + 28 ≤ cum l j := by decide +kernel
  have one := all l i.toNat (by omega) j.toNat (by omega); have two := all l j.toNat (by omega) i.toNat (by omega)
  rcases Int.lt_trichotomy i j with g | g | g
  · have := one (by omega); unfold cumZ at hc hd; omega
  · subst g; omega
  · have := two (by omega); unfold cumZ at hc hd; omega
theorem cum_range (l : Bool) (i : Int) : 0 ≤ cumZ l i ∧ cumZ l i ≤ 366 := by
  have all : ∀ l : Bool, ∀ j < 13, cum l j ≤ 366 := by decide +kernel
  unfold cumZ
  rcases Nat.lt_or_ge i.toNat 13 with h | h
  · have := all l _ h; omega
  · have : cum l i.toNat = 0 := by unfold cum; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by cases l <;> exact h)]; rfl
    omega
/-- The days before a month in a leap year and in another one: one more after February. From March on they follow a line, rounded. -/
theorem month_leap (h : 0 ≤ i) (h' : i ≤ 12) {p q : Int} (hc : p = cumZ false i) (hd : q = cumZ true i) :
    i = 0 ∧ p = 0 ∧ q = 0 ∨ i = 1 ∧ p = 31 ∧ q = 31 ∨ i = 2 ∧ p = 59 ∧ q = 60 ∨ 3 ≤ i ∧ (12 * p + 19 ≤ 367 * i ∧ 367 * i ≤ 12 * p + 30) ∧ q = p + 1 := by
  have all : ∀ i < 13, i = 0 ∧ cum false i = 0 ∧ cum true i = 0 ∨ i = 1 ∧ cum false i = 31 ∧ cum true i = 31 ∨ i = 2 ∧ cum false i = 59 ∧ cum true i = 60 ∨ 3 ≤ i ∧ (12 * cum false i + 19 ≤ 367 * i ∧ 367 * i ≤ 12 * cum false i + 30) ∧ cum true i = cum false i + 1 := by decide +kernel
  have := all i.toNat (by omega); unfold cumZ at hc hd; omega
/-- The same without cases. -/
theorem month_leap_near (h : 0 ≤ i) (h' : i ≤ 12) {p q : Int} (hc : p = cumZ false i) (hd : q = cumZ true i) : p ≤ q ∧ q ≤ p + 1 ∧ p ≤ 365 := by
  have := month_leap h h' hc hd; have := (cum_range true i).2; omega
theorem days_before (h : 0 ≤ y) (ha : a = y / 100) (hp : p = 1461 * y) (hb : b = p / 4) (he : e = a / 4) : b - a + e = (before y.toNat : Int) := by
  unfold before; omega
/-- The day in the year that begins in January, by the calculation. -/
theorem day_way (n : Nat) : n = before ((quick n).year - 1) + (4 * ((4 * n + 3) % 146097 / 4) + 3) % 1461 / 4 := by
  have one := century_split n
  have two := year_split ((4 * n + 3) % 146097 / 4)
  obtain ⟨_, f, _⟩ := around _ _ _ _ _ one.1 one.2 two.1 two.2
  have q : (quick n).year = 100 * ((4 * n + 3) / 146097) + (4 * ((4 * n + 3) % 146097 / 4) + 3) / 1461 + 1 := (two_ways n).symm
  rw [q, Nat.add_sub_cancel]; exact f
theorem yearDay_code {x : BitVec 64} {m : Nat} (g : x.toNat % 2 ^ 62 < 5337600 * 864000000000) (k : x.toNat % 2 ^ 62 / 864000000000 = m) :
    (yearDayCode x).toNat = 1 + (4 * ((4 * m + 3) % 146097 / 4) + 3) % 1461 / 4 := by
  have h := quarters x g; rw [k] at h
  have small : (4 * m + 3) % 146097 / 4 ≤ 36524 := by omega
  have tr := trick _ small
  unfold yearDayCode
  rw [BitVec.toNat_add, BitVec.toNat_udiv, BitVec.toNat_mul, or_three, BitVec.toNat_umod, h, show (146097#32).toNat = 146097 from rfl, show (2939745#32).toNat = 2939745 from rfl,
    show (11758980#32).toNat = 11758980 from rfl, show (1#32).toNat = 1 from rfl, Nat.mul_comm, show (2 : Nat) ^ 32 = 4294967296 from rfl, tr]
  clear h k g tr
  generalize (4 * ((4 * m + 3) % 146097 / 4) + 3) = z
  omega
theorem is_yearDay {x : BitVec 64} {t v : Int} (hx : ((x &&& 4611686018427387903#64).toNat : Int) = t) (le : t < 4611686400000000000) (hn : n = t / 864000000000)
    (hY : Y = yearZ n) (hy : y = Y - 1) (ha : a = y / 100) (hp : p = 1461 * y) (hb : b = p / 4) (he : e = a / 4) (hv : v = n + 1 - b + a - e) :
    ((yearDayCode x).toNat : Int) = v ∧ 1 ≤ v ∧ v ≤ 366 := by
  obtain ⟨g, k, d⟩ := days_of hx le hn
  have z : n = (n.toNat : Int) := by omega
  have w := day_way n.toNat
  have pos : 1 ≤ (quick n.toNat).year := (quick_day n.toNat).1
  unfold yearZ at hY
  have B := days_before (by omega) ha hp hb he
  rw [show y.toNat = (quick n.toNat).year - 1 by omega] at B
  rw [yearDay_code g k]
  clear hY hy ha hp hb he hx hn g k
  generalize (4 * ((4 * n.toNat + 3) % 146097 / 4) + 3) = z' at *
  omega
theorem before_far (k d : Nat) : before k + 365 * d ≤ before (k + d) ∧ before (k + d) ≤ before k + 366 * d := by
  induction d with
  | zero => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | succ d ih =>
    have := before_leap (k + d)
    rw [show k + (d + 1) = k + d + 1 by omega, this]
    split <;> omega
/-- From one year to the next. -/
theorem year_next (h : 1 ≤ Y) (hy : y = Y - 1) (ha : a = y / 100) (hp : p = 1461 * y) (hb : b = p / 4) (he : e = a / 4)
    (h4 : r4 = Y % 4) (h16 : r16 = Y % 16) (h25 : r25 = Y % 25)
    (hy' : y' = Y' - 1) (ha' : a' = y' / 100) (hp' : p' = 1461 * y') (hb' : b' = p' / 4) (he' : e' = a' / 4) (one : Y' = Y + 1) :
    (r4 = 0 ∧ (r16 = 0 ∨ ¬r25 = 0)) ∧ b' - a' + e' = b - a + e + 366 ∨ ¬(r4 = 0 ∧ (r16 = 0 ∨ ¬r25 = 0)) ∧ b' - a' + e' = b - a + e + 365 := by
  have one_ := days_before (by omega) ha hp hb he; have two := days_before (by omega) ha' hp' hb' he'
  have next := before_leap y.toNat
  rw [show y'.toNat = y.toNat + 1 by omega, next] at two
  have l : leaps (y.toNat + 1) = true ↔ (r4 = 0 ∧ (r16 = 0 ∨ ¬r25 = 0)) := by
    rw [leaps_iff, h4, h16, h25, show ((y.toNat + 1 : Nat) : Int) = Y by omega]
  by_cases c : leaps (y.toNat + 1) = true
  · rw [ite_eq_left c] at two; exact .inl ⟨l.mp c, by omega⟩
  · rw [ite_eq_right c] at two; exact .inr ⟨mt l.mpr c, by omega⟩
/-- Two years: how many days lie between their beginnings. -/
theorem year_pair (h : 1 ≤ Y) (hy : y = Y - 1) (ha : a = y / 100) (hp : p = 1461 * y) (hb : b = p / 4) (he : e = a / 4)
    (h' : 1 ≤ Y') (hy' : y' = Y' - 1) (ha' : a' = y' / 100) (hp' : p' = 1461 * y') (hb' : b' = p' / 4) (he' : e' = a' / 4) :
    Y ≤ Y' ∧ 365 * (Y' - Y) ≤ b' - a' + e' - (b - a + e) ∧ b' - a' + e' - (b - a + e) ≤ 366 * (Y' - Y) ∨
    Y' ≤ Y ∧ 365 * (Y - Y') ≤ b - a + e - (b' - a' + e') ∧ b - a + e - (b' - a' + e') ≤ 366 * (Y - Y') := by
  rw [days_before (by omega) ha hp hb he, days_before (by omega) ha' hp' hb' he']
  rcases Int.le_total Y Y' with l | l
  · have := before_far y.toNat (Y' - Y).toNat
    rw [show y.toNat + (Y' - Y).toNat = y'.toNat by omega] at this; exact .inl ⟨l, by omega⟩
  · have := before_far y'.toNat (Y - Y').toNat
    rw [show y'.toNat + (Y - Y').toNat = y.toNat by omega] at this; exact .inr ⟨l, by omega⟩
theorem looks_up (l : Bool) {T : Array (BitVec 32)} (hT : T = if l then #[0#32, 31#32, 60#32, 91#32, 121#32, 152#32, 182#32, 213#32, 244#32, 274#32, 305#32, 335#32, 366#32] else #[0#32, 31#32, 59#32, 90#32, 120#32, 151#32, 181#32, 212#32, 243#32, 273#32, 304#32, 334#32, 365#32])
    {j : Nat} (h : (j : Int) = i) (h' : i ≤ 12) : ((T.getD j 0#32).toNat : Int) = cumZ l i := by
  have all : ∀ l : Bool, ∀ j < 13, ((if l then #[0#32, 31#32, 60#32, 91#32, 121#32, 152#32, 182#32, 213#32, 244#32, 274#32, 305#32, 335#32, 366#32] else #[0#32, 31#32, 59#32, 90#32, 120#32, 151#32, 181#32, 212#32, 243#32, 273#32, 304#32, 334#32, 365#32] : Array (BitVec 32)).getD j 0#32).toNat = cum l j := by decide +kernel
  subst hT h; unfold cumZ; rw [Int.toNat_natCast]
  exact congrArg Nat.cast (all l j (by omega))
theorem length_up (l : Bool) {T : Array (BitVec 8)} (hT : T = if l then #[31#8, 29#8, 31#8, 30#8, 31#8, 30#8, 31#8, 31#8, 30#8, 31#8, 30#8, 31#8] else #[31#8, 28#8, 31#8, 30#8, 31#8, 30#8, 31#8, 31#8, 30#8, 31#8, 30#8, 31#8])
    {j : Nat} (h : (j : Int) = i) (h' : i ≤ 11) (hm : M = i + 1) : ((T.getD j 0#8).toNat : Int) = cumZ l M - cumZ l i := by
  have all : ∀ l : Bool, ∀ j < 12, ((if l then #[31#8, 29#8, 31#8, 30#8, 31#8, 30#8, 31#8, 31#8, 30#8, 31#8, 30#8, 31#8] else #[31#8, 28#8, 31#8, 30#8, 31#8, 30#8, 31#8, 31#8, 30#8, 31#8, 30#8, 31#8] : Array (BitVec 8)).getD j 0#8).toNat = (cum l (j + 1) : Int) - cum l j := by decide +kernel
  subst hT h hm; unfold cumZ; rw [Int.toNat_natCast, show ((j : Int) + 1).toNat = j + 1 by omega]
  exact all l j (by omega)
end
end Dotnet.Calendar

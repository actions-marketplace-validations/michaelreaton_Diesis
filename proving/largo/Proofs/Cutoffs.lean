-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Trees
import ConLeche.Verify.AbstractRange
/-!
# Where a walk through a term can stop

Substitution leaves a term as it is that has none of the variables, and con-leche proves that. It keeps bounds for the variables of a term beside the term to know it at once.
The machine does the same with the second cell of a tree. Here is that this cell says what con-leche's bounds say, up to its limits, and an equation for each function that uses it.
-/
namespace Machine
open ConLeche Loop

/-! ### The bits of the cell -/

theorem or_and (a b m : BitVec 32) : (a ||| b) &&& m = (a &&& m) ||| (b &&& m) := by
  ext i hi; simp only [BitVec.getElem_and, BitVec.getElem_or]; cases a[i] <;> cases b[i] <;> cases m[i] <;> rfl

/-- The three parts of a cell: a number of 16 bits, one of 13, and single bits. -/
abbrev low (k : BitVec 32) : Nat := (k &&& 65535#32).toNat
abbrev middle (k : BitVec 32) : Nat := ((k >>> 16#32) &&& 8191#32).toNat
abbrev bit (k : BitVec 32) (i : Nat) : Bool := k.getLsbD i

theorem low_is (k : BitVec 32) : low k = k.toNat % 65536 := by
  show (k &&& 65535#32).toNat = _
  rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod k.toNat 16
theorem middle_is (k : BitVec 32) : middle k = k.toNat / 65536 % 8192 := by
  show ((k >>> 16#32) &&& 8191#32).toNat = _
  rw [BitVec.toNat_and]
  have : (k >>> 16#32).toNat = k.toNat / 65536 := by
    show (k >>> (16#32).toNat).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
  rw [this]; exact Nat.and_two_pow_sub_one_eq_mod _ 13
theorem middle_masked (k : BitVec 32) : (k &&& 536805376#32).toNat = middle k * 65536 := by
  have : k &&& 536805376#32 = ((k >>> 16#32) &&& 8191#32) <<< 16 := by
    rw [show 536805376#32 = (8191#32) <<< 16 from rfl]
    show _ = ((k >>> (16#32).toNat) &&& 8191#32) <<< 16
    ext i hi
    simp only [BitVec.getElem_and, BitVec.getElem_shiftLeft, show (16#32).toNat = 16 from rfl]
    by_cases h : i < 16
    · simp [h]
    · simp [h, BitVec.getLsbD_eq_getElem hi, show 16 + (i - 16) = i by omega]
  rw [this, BitVec.toNat_shiftLeft]
  have : middle k < 8192 := by rw [middle_is]; omega
  show middle k <<< 16 % 2 ^ 32 = _
  rw [Nat.shiftLeft_eq]; omega
theorem larger_is (a b : BitVec 32) : (larger a b).toNat = max a.toNat b.toNat := by
  unfold larger
  split <;> rename_i h <;> simp only [BitVec.ult, decide_eq_true_eq] at h <;> omega
theorem larger_or (a b : BitVec 32) : larger a b = a ∨ larger a b = b := by unfold larger; split <;> simp
theorem larger_masked {a b m n : BitVec 32} (h : m &&& n = m) : larger (a &&& m) (b &&& m) &&& n = larger (a &&& m) (b &&& m) := by
  rcases larger_or (a &&& m) (b &&& m) with e | e <;> rw [e, BitVec.and_assoc, h]
theorem larger_none {a b m n : BitVec 32} (h : m &&& n = 0#32) : larger (a &&& m) (b &&& m) &&& n = 0#32 := by
  rcases larger_or (a &&& m) (b &&& m) with e | e <;> rw [e, BitVec.and_assoc, h, BitVec.and_zero]

theorem low_both (a b : BitVec 32) : low (both a b &&& 3758096383#32) = max (low a) (low b) := by
  have : (both a b &&& 3758096383#32) &&& 65535#32 = larger (a &&& 65535#32) (b &&& 65535#32) := by
    rw [BitVec.and_assoc]
    show both a b &&& 65535#32 = _
    unfold both
    rw [or_and, or_and, larger_masked (by decide), larger_none (by decide), BitVec.and_assoc]
    show _ ||| 0#32 ||| (_ &&& 0#32) = _
    simp
  show ((both a b &&& 3758096383#32) &&& 65535#32).toNat = _
  rw [this, larger_is]
theorem middle_both (a b : BitVec 32) : middle (both a b &&& 3758096383#32) = max (middle a) (middle b) := by
  have : (both a b &&& 3758096383#32) &&& 536805376#32 = larger (a &&& 536805376#32) (b &&& 536805376#32) := by
    rw [BitVec.and_assoc]
    show both a b &&& 536805376#32 = _
    unfold both
    rw [or_and, or_and, larger_none (by decide), larger_masked (by decide), BitVec.and_assoc]
    show 0#32 ||| _ ||| (_ &&& 0#32) = _
    simp
  have e := congrArg BitVec.toNat this
  rw [middle_masked, larger_is, middle_masked, middle_masked] at e
  omega
theorem bit_larger {a b m : BitVec 32} {i : Nat} (h : bit m i = false) : bit (larger (a &&& m) (b &&& m)) i = false := by
  rcases larger_or (a &&& m) (b &&& m) with e | e <;> rw [e] <;> simp [bit, BitVec.getLsbD_and] at h ⊢ <;> simp [h]
theorem last_both (a b : BitVec 32) : bit (both a b &&& 3758096383#32) 31 = (bit a 31 || bit b 31) := by
  have one : bit (larger (a &&& 65535#32) (b &&& 65535#32)) 31 = false := bit_larger rfl
  have two : bit (larger (a &&& 536805376#32) (b &&& 536805376#32)) 31 = false := bit_larger rfl
  simp only [bit] at one two ⊢
  unfold both
  rw [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_or, one, two, BitVec.getLsbD_and, BitVec.getLsbD_or, show (3758096383#32).getLsbD 31 = true from rfl, show (2684354560#32).getLsbD 31 = true from rfl]
  simp

theorem under_is (a : BitVec 32) : Loop.under a = if low a = 0 ∨ low a = 65535 then a else a - 1#32 := by
  have (n : Nat) (h : n < 2 ^ 32) : (a &&& 65535#32 = BitVec.ofNat 32 n) ↔ low a = n :=
    ⟨fun e => by show (a &&& 65535#32).toNat = n; rw [e]; exact Nat.mod_eq_of_lt h, fun e => BitVec.eq_of_toNat_eq (e.trans (Nat.mod_eq_of_lt h).symm)⟩
  unfold Loop.under
  simp only [this 0 (by decide), this 65535 (by decide), Bool.or_eq_true, decide_eq_true_eq]
theorem low_under (a : BitVec 32) : low (Loop.under a) = if low a = 65535 then 65535 else low a - 1 := by
  rw [under_is]
  have := low_is a
  split <;> rename_i h
  · rcases h with h | h <;> simp [h]
  · rw [ite_eq_right (fun e => h (.inr e)), low_is, BitVec.toNat_sub]
    show (2 ^ 32 - 1 + a.toNat) % 2 ^ 32 % 65536 = _
    omega
theorem middle_under (a : BitVec 32) : middle (Loop.under a) = middle a := by
  rw [under_is]
  have := low_is a
  split <;> rename_i h
  · rfl
  · rw [middle_is, middle_is, BitVec.toNat_sub]
    show (2 ^ 32 - 1 + a.toNat) % 2 ^ 32 / 65536 % 8192 = _
    omega
theorem bit_top (a : BitVec 32) : bit a 31 = decide (2 ^ 31 ≤ a.toNat) := by
  show a.getLsbD 31 = _
  exact (BitVec.msb_eq_getLsbD_last a).symm.trans (BitVec.msb_eq_decide a)
theorem last_under (a : BitVec 32) : bit (Loop.under a) 31 = bit a 31 := by
  rw [under_is]
  have := low_is a
  split <;> rename_i h
  · rfl
  · rw [bit_top, bit_top, BitVec.toNat_sub, decide_eq_decide]
    show 2 ^ 31 ≤ (2 ^ 32 - 1 + a.toNat) % 2 ^ 32 ↔ _
    omega
theorem param_is (v : Val) : v.param = if bit (known v) 31 then 1 else 0 := by
  unfold Val.param
  congr 1
  rw [bit_top, BitVec.slt_zero_eq_msb, BitVec.msb_eq_decide]
theorem masked_zero {k : BitVec 32} {i : Nat} (m : BitVec 32) (h : m = BitVec.twoPow 32 i) (small : i < 32) : (k &&& m = 0#32) ↔ bit k i = false := by
  subst h
  rw [BitVec.and_twoPow]
  cases e : k.getLsbD i
  · simp [bit, e]
  · simp only [bit, e, ite_true, Bool.true_eq_false, iff_false]
    intro z
    have := congrArg (·.getLsbD i) z
    simp [small] at this

/-! ### The cells of trees -/

theorem known_one (t : Nat) (a : Val) : known (.con t [a]) = known1 (BitVec.ofNat 32 t) a (known a) := by rw [known]
theorem known_two (t : Nat) (a b : Val) : known (.con t [a, b]) = known2 (BitVec.ofNat 32 t) a (known a) (known b) := by rw [known]
theorem known_three (t : Nat) (a b c : Val) : known (.con t [a, b, c]) = known3 (BitVec.ofNat 32 t) (known a) (known b) (known c) := by rw [known]
theorem known2_pair (a : Val) (k l : BitVec 32) : known2 2#32 a k l = (k ||| l) &&& 536870912#32 := rfl
theorem known2_const (a : Val) (k l : BitVec 32) : known2 3#32 a k l = ((k ||| l) &&& 536870912#32) ||| (if decide (l &&& 1073741824#32 = 0#32) then 0#32 else 2147483648#32) := rfl
theorem known2_list (a : Val) (k l : BitVec 32) : known2 1#32 a k l = ((next 8191 a <<< 16#32) ||| (l &&& 2147483648#32)) ||| (if decide (k &&& 536870912#32 = 0#32) && decide (l &&& 1073741824#32 = 0#32) then 0#32 else 1073741824#32) := rfl
theorem known2_app (a : Val) (k l : BitVec 32) : known2 4#32 a k l = both k l &&& 3758096383#32 := rfl
theorem known2_lam (a : Val) (k l : BitVec 32) : known2 5#32 a k l = both k (Loop.under l) &&& 3758096383#32 := rfl
theorem known2_forall (a : Val) (k l : BitVec 32) : known2 6#32 a k l = both k (Loop.under l) &&& 3758096383#32 := rfl
theorem known3_let (k l m : BitVec 32) : known3 7#32 k l m = both (both k l) (Loop.under m) &&& 3758096383#32 := rfl
theorem known3_proj (k l m : BitVec 32) : known3 9#32 k l m = m &&& 2684354559#32 := rfl
theorem next_is (limit n : Nat) (small : limit < 2 ^ 31) : (next limit (.num n)).toNat = min (n + 1) limit := by
  show (if n < limit then BitVec.ofNat 32 (n + 1) else BitVec.ofNat 32 limit).toNat = _
  split <;> rw [BitVec.toNat_ofNat] <;> omega

/-! ### Levels -/

theorem bit_and (a b : BitVec 32) (i : Nat) : bit (a &&& b) i = (bit a i && bit b i) := BitVec.getLsbD_and
theorem bit_or (a b : BitVec 32) (i : Nat) : bit (a ||| b) i = (bit a i || bit b i) := BitVec.getLsbD_or

theorem known_level (u : Level) : bit (known (enc u)) 29 = u.hasParam := by
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [show enc (Level.succ u) = .con 1 [enc u] from rfl, known_one]
    show bit (known (enc u) &&& 536870912#32) 29 = _
    rw [bit_and, ih]; exact Bool.and_true _
  | max u v ih ih' =>
    rw [show enc (Level.max u v) = .con 2 [enc u, enc v] from rfl, known_two, known2_pair, bit_and, bit_or, ih, ih']; exact Bool.and_true _
  | imax u v ih ih' =>
    rw [show enc (Level.imax u v) = .con 3 [enc u, enc v] from rfl, known_two, known2_const, bit_or, bit_and, bit_or, ih, ih']
    have : bit (if decide (known (enc v) &&& 1073741824#32 = 0#32) then 0#32 else 2147483648#32) 29 = false := by split <;> rfl
    rw [this, Bool.or_false]; exact Bool.and_true _
  | param n => rw [show enc (Level.param n) = .con 4 [enc n] from rfl, known_one, show known1 (BitVec.ofNat 32 4) (enc n) (known (enc n)) = 536870912#32 from rfl, Level.hasParam]; rfl
theorem known_levels (us : List Level) : bit (known (enc us)) 30 = us.any Level.hasParam := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    rw [show enc (u :: us) = .con 1 [enc u, enc us] from rfl, known_two, known2_list, bit_or, bit_or, bit_and]
    have first : bit (next 8191 (enc u) <<< 16#32) 30 = false := by
      have : (next 8191 (enc u)).toNat ≤ 8191 := by
        cases h : enc u with
        | num n => rw [next_is _ _ (by decide)]; omega
        | con t vs => exact Nat.le_refl 8191
      show (next 8191 (enc u) <<< (16#32).toNat).getLsbD 30 = false
      rw [BitVec.getLsbD_shiftLeft]
      have : (next 8191 (enc u)).getLsbD 14 = false := Nat.testBit_lt_two_pow (by omega)
      simpa using this
    rw [first, show bit 2147483648#32 30 = false from rfl]
    simp only [masked_zero (i := 29) 536870912#32 rfl (by decide), masked_zero (i := 30) 1073741824#32 rfl (by decide), known_level, ih, List.any_cons]
    cases u.hasParam <;> cases us.any Level.hasParam <;> simp <;> rfl

/-! ### Terms -/

/-- What the cell of a term says: con-leche's bounds, up to the limits. -/
structure Known (e : ConLeche.Expr) : Prop where
  loose : low (known (enc e)) < 65535 → low (known (enc e)) = e.bvarBound
  free : middle (known (enc e)) = min e.fvarRange 8191
  param : bit (known (enc e)) 31 = e.hasLevelParam

theorem Known.two {a b : ConLeche.Expr} {k : BitVec 32} (h : Known a) (h' : Known b) (is : k = both (known (enc a)) (known (enc b)) &&& 3758096383#32) :
    (low k < 65535 → low k = max a.bvarBound b.bvarBound) ∧ middle k = min (max a.fvarRange b.fvarRange) 8191 ∧ bit k 31 = (a.hasLevelParam || b.hasLevelParam) := by
  subst is
  rw [low_both, middle_both, last_both, h.free, h'.free, h.param, h'.param]
  have := h.loose; have := h'.loose
  exact ⟨by omega, by omega, rfl⟩
theorem Known.binder {a b : ConLeche.Expr} {k : BitVec 32} (h : Known a) (h' : Known b) (is : k = both (known (enc a)) (Loop.under (known (enc b))) &&& 3758096383#32) :
    (low k < 65535 → low k = max a.bvarBound (b.bvarBound - 1)) ∧ middle k = min (max a.fvarRange b.fvarRange) 8191 ∧ bit k 31 = (a.hasLevelParam || b.hasLevelParam) := by
  subst is
  rw [low_both, middle_both, last_both, middle_under, last_under, low_under, h.free, h'.free, h.param, h'.param]
  have := h.loose; have := h'.loose
  refine ⟨?_, by omega, rfl⟩
  split <;> omega

theorem known_term (e : ConLeche.Expr) : Known e := by
  induction e with
  | bvar i =>
    have is : known (enc (ConLeche.Expr.bvar i)) = next 65535 (.num i) := rfl
    have n := next_is 65535 i (by decide)
    refine ⟨?_, ?_, ?_⟩ <;> rw [is]
    · rw [low_is, n]; show _ → _ = i + 1; omega
    · rw [middle_is, n]; show _ = min 0 8191; omega
    · rw [bit_top, n]; show decide _ = false; rw [decide_eq_false_iff_not]; omega
  | fvar i ty ih =>
    have is : known (enc (ConLeche.Expr.fvar i ty)) = _ := (known_two 1 (.num i) (enc ty)).trans (known2_list _ _ _)
    have n := next_is 8191 i (by decide)
    have small : (next 8191 (.num i) <<< 16#32).toNat = min (i + 1) 8191 * 65536 := by
      show (next 8191 (.num i) <<< (16#32).toNat).toNat = _
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, n]
      show min (i + 1) 8191 * 65536 % 2 ^ 32 = _; omega
    have nobit : bit (next 8191 (.num i) <<< 16#32) 31 = false := by rw [bit_top, small, decide_eq_false_iff_not]; omega
    have rest (c : Bool) (m : BitVec 32) (h : 2147483648#32 &&& m = 0#32) (h' : 1073741824#32 &&& m = 0#32) :
        ((next 8191 (.num i) <<< 16#32 ||| known (enc ty) &&& 2147483648#32) ||| (if c then 0#32 else 1073741824#32)) &&& m = (next 8191 (.num i) <<< 16#32) &&& m := by
      rw [or_and, or_and, BitVec.and_assoc, h, BitVec.and_zero, BitVec.or_zero]
      cases c <;> simp [h']
    refine ⟨fun _ => ?_, ?_, ?_⟩ <;> rw [is]
    · refine (congrArg BitVec.toNat (rest _ 65535#32 rfl rfl)).trans ?_
      show low _ = 0
      rw [low_is, small]; omega
    · have := congrArg BitVec.toNat (rest (decide (known (.num i) &&& 536870912#32 = 0#32) && decide (known (enc ty) &&& 1073741824#32 = 0#32)) 536805376#32 rfl rfl)
      rw [middle_masked, middle_masked, middle_is (_ <<< _), small] at this
      show _ = min (i + 1) 8191
      omega
    · rw [bit_or, bit_or, bit_and, nobit, ih.param, show bit 2147483648#32 31 = true from rfl, Bool.and_true, Bool.false_or]
      have : bit (if (decide (known (.num i) &&& 536870912#32 = 0#32) && decide (known (enc ty) &&& 1073741824#32 = 0#32)) then 0#32 else 1073741824#32) 31 = false := by split <;> rfl
      rw [this]; exact Bool.or_false _
  | sort u =>
    have is : known (enc (ConLeche.Expr.sort u)) = if known (enc u) &&& 536870912#32 = 0#32 then 0#32 else 2147483648#32 := rfl
    simp only [masked_zero (i := 29) 536870912#32 rfl (by decide), known_level] at is
    refine ⟨?_, ?_, ?_⟩ <;> rw [is] <;> cases h : u.hasParam <;> simp [ConLeche.Expr.bvarBound, ConLeche.Expr.fvarRange, ConLeche.Expr.hasLevelParam, h] <;> rfl
  | const n us =>
    have is : known (enc (ConLeche.Expr.const n us)) = _ := (known_two 3 (enc n) (enc us)).trans (known2_const _ _ _)
    simp only [masked_zero (i := 30) 1073741824#32 rfl (by decide), known_levels] at is
    have zero (k : BitVec 32) (m : BitVec 32) (h : 536870912#32 &&& m = 0#32) (h' : 2147483648#32 &&& m = 0#32) :
        ((k &&& 536870912#32) ||| (if decide (us.any Level.hasParam = false) then 0#32 else 2147483648#32)) &&& m = 0#32 := by
      rw [or_and, BitVec.and_assoc, h, BitVec.and_zero]
      split <;> simp [h']
    refine ⟨fun _ => ?_, ?_, ?_⟩ <;> rw [is]
    · exact congrArg BitVec.toNat (zero _ 65535#32 (by decide) (by decide))
    · have := congrArg BitVec.toNat (zero (known (enc n) ||| known (enc us)) 536805376#32 (by decide) (by decide))
      rw [middle_masked] at this
      show _ = min 0 8191
      have e : (0#32).toNat = 0 := rfl
      omega
    · rw [bit_or, bit_and, show bit 536870912#32 31 = false from rfl, Bool.and_false, Bool.false_or]
      show _ = us.any Level.hasParam
      cases us.any Level.hasParam <;> rfl
  | app f a ih ih' => 
    obtain ⟨a, b, c⟩ := Known.two ih ih' (show known (enc (ConLeche.Expr.app f a)) = _ from known_two 4 (enc f) (enc a))
    exact ⟨a, b, c⟩
  | lam t b ih ih' =>
    obtain ⟨a, b, c⟩ := Known.binder ih ih' (show known (enc (ConLeche.Expr.lam t b)) = _ from known_two 5 (enc t) (enc b))
    exact ⟨a, b, c⟩
  | forallE t b ih ih' =>
    obtain ⟨a, b, c⟩ := Known.binder ih ih' (show known (enc (ConLeche.Expr.forallE t b)) = _ from known_two 6 (enc t) (enc b))
    exact ⟨a, b, c⟩
  | letE t v b ih ih' ih'' =>
    have is : known (enc (ConLeche.Expr.letE t v b)) = _ := (known_three 7 (enc t) (enc v) (enc b)).trans (known3_let _ _ _)
    have both_masked (a b : BitVec 32) : both (a &&& 3758096383#32) b &&& 3758096383#32 = both a b &&& 3758096383#32 := by
      unfold both
      rw [BitVec.and_assoc, BitVec.and_assoc, show 3758096383#32 &&& 65535#32 = 65535#32 from rfl, show 3758096383#32 &&& 536805376#32 = 536805376#32 from rfl, or_and _ (_ &&& 2684354560#32),
        or_and _ ((a ||| b) &&& 2684354560#32), or_and a b, or_and (a &&& _) b, or_and (_ &&& 2684354560#32) _, or_and (a &&& 2684354560#32) _]
      simp only [BitVec.and_assoc]
      rfl
    rw [← both_masked] at is
    have := ih.loose; have := ih'.loose; have := ih''.loose
    refine ⟨?_, ?_, ?_⟩ <;> rw [is]
    · rw [low_both, low_both, low_under]
      show _ → _ = max (max t.bvarBound v.bvarBound) (b.bvarBound - 1)
      split <;> omega
    · rw [middle_both, middle_both, middle_under, ih.free, ih'.free, ih''.free]
      show _ = min (max (max t.fvarRange v.fvarRange) b.fvarRange) 8191
      omega
    · rw [last_both, last_both, last_under, ih.param, ih'.param, ih''.param]; rfl
  | lit l =>
    have is : known (enc (ConLeche.Expr.lit l)) = 0#32 := by rw [show enc (ConLeche.Expr.lit l) = .con 8 [enc l] from rfl, known_one]; rfl
    refine ⟨?_, ?_, ?_⟩ <;> rw [is] <;> first | rfl | exact fun _ => rfl
  | proj s i e ih =>
    have is : known (enc (ConLeche.Expr.proj s i e)) = _ := (known_three 9 (enc s) (.num i) (enc e)).trans (known3_proj _ _ _)
    have one : low (known (enc e) &&& 2684354559#32) = low (known (enc e)) := by show ((_ &&& _) &&& 65535#32).toNat = _; rw [BitVec.and_assoc]; rfl
    have two : middle (known (enc e) &&& 2684354559#32) = middle (known (enc e)) := by
      have := middle_masked (known (enc e) &&& 2684354559#32)
      rw [BitVec.and_assoc, show 2684354559#32 &&& 536805376#32 = 536805376#32 from rfl, middle_masked] at this
      omega
    refine ⟨?_, ?_, ?_⟩ <;> rw [is]
    · rw [one]; exact ih.loose
    · rw [two]; exact ih.free
    · rw [bit_and, ih.param]; exact Bool.and_true _

/-! ### The equations -/

theorem loose_ok {e : ConLeche.Expr} (h : looseOf e < 65535) : looseOf e = e.bvarBound := (known_term e).loose h
theorem free_ok (e : ConLeche.Expr) : freeOf e = min e.fvarRange 8191 := (known_term e).free
theorem param_ok (e : ConLeche.Expr) : paramOf e = if e.hasLevelParam then 1 else 0 := by rw [← (known_term e).param]; exact param_is _

theorem bvarBound_cutoff (e : ConLeche.Expr) (r : Nat) (h : e.bvarBound = r) : e.bvarBound = let k := looseOf e; if k < 65535 then k else r := by
  show _ = if _ then _ else _
  split
  · exact (loose_ok ‹_›).symm
  · exact h
theorem fvarRange_cutoff (e : ConLeche.Expr) (r : Nat) (h : e.fvarRange = r) : e.fvarRange = let k := freeOf e; if k < 8191 then k else r := by
  show _ = if _ then _ else _
  have := free_ok e
  split
  · omega
  · exact h
theorem looseBVarsBounded_cutoff (d : Nat) (e : ConLeche.Expr) (r : Bool) (h : ConLeche.Expr.looseBVarsBounded d e = r) :
    ConLeche.Expr.looseBVarsBounded d e = let k := looseOf e; if d < k then (if k < 65535 then false else r) else if k < 65535 then true else r := by
  show _ = if _ then (if _ then _ else _) else if _ then _ else _
  have bound := @ConLeche.Expr.looseBVarsBounded_iff e d
  split <;> split <;> first | exact h | skip
  · have := loose_ok (e := e) ‹_›; rw [Bool.eq_false_iff]; intro y; have := bound.mp y; omega
  · have := loose_ok (e := e) ‹_›; exact bound.mpr (by omega)
theorem hasFvar_cutoff (e : ConLeche.Expr) (r : Bool) (_ : e.hasFvar = r) : e.hasFvar = if freeOf e = 0 then false else true := by
  have := free_ok e
  split
  · exact ConLeche.Expr.hasFvar_eq_false_iff.mpr (by omega)
  · rw [← Bool.not_eq_false, ConLeche.Expr.hasFvar_eq_false_iff]; omega
theorem hasLevelParam_cutoff (e : ConLeche.Expr) (r : Bool) (_ : e.hasLevelParam = r) : e.hasLevelParam = if paramOf e = 0 then false else true := by
  rw [param_ok]; cases e.hasLevelParam <;> rfl
theorem instantiate1_cutoff (e v : ConLeche.Expr) (d : Nat) (r : ConLeche.Expr) (h : e.instantiate1 v d = r) :
    e.instantiate1 v d = let k := looseOf e; if d < k then r else if k < 65535 then e else r := by
  show _ = if _ then _ else if _ then _ else _
  split <;> first | exact h | skip
  split <;> first | exact h | skip
  have := loose_ok (e := e) ‹_›
  exact ConLeche.Expr.instantiate1_eq_self (ConLeche.Expr.looseBVarsBounded_iff.mpr (by omega))
theorem instantiateList_cutoff (e : ConLeche.Expr) (vs : List ConLeche.Expr) (d : Nat) (r : ConLeche.Expr) (h : e.instantiateList vs d = r) :
    e.instantiateList vs d = let k := looseOf e; if d < k then r else if k < 65535 then e else r := by
  show _ = if _ then _ else if _ then _ else _
  split <;> first | exact h | skip
  split <;> first | exact h | skip
  have := loose_ok (e := e) ‹_›
  exact ConLeche.Expr.instantiateList_eq_self (ConLeche.Expr.looseBVarsBounded_iff.mpr (by omega))
theorem abstract1_cutoff (e : ConLeche.Expr) (d k : Nat) (r : ConLeche.Expr) (h : e.abstract1 d k = r) :
    e.abstract1 d k = let b := freeOf e; if d < b then r else if b < 8191 then e else r := by
  show _ = if _ then _ else if _ then _ else _
  split <;> first | exact h | skip
  split <;> first | exact h | skip
  have := free_ok e
  have below : ∀ {e : ConLeche.Expr} {d : Nat}, e.fvarRange ≤ d → e.fvarsBelow d := by
    intro e d; induction e <;> simp_all [ConLeche.Expr.fvarRange, ConLeche.Expr.fvarsBelow, Nat.max_le] <;> omega
  exact ConLeche.abstract1_eq_self (below (by omega))
theorem instantiateLevelParams_cutoff (ks : List Name) (us : List Level) (e : ConLeche.Expr) (r : ConLeche.Expr) (h : e.instantiateLevelParams ks us = r) :
    e.instantiateLevelParams ks us = if paramOf e = 0 then e else r := by
  split
  · exact ConLeche.Expr.instantiateLevelParams_eq_self (by have := param_ok e; cases x : e.hasLevelParam <;> simp_all)
  · exact h

/-! ### The projection that is missing -/

/-- con-leche's error for a projection that the environment has no entry for. The translation gives this function no program. The first value is always 0 and tells this question from others. -/
def missedProjection (_question _index : Nat) (_structure : Name) (_type : Expr) (_env : ConLeche.Env) : ConLeche.CheckError := .notImplemented "projection without a native entry"
end Machine

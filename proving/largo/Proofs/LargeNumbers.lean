-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import AnyTree
open Dotnet
open Compiled.Diesis.Largo (TreeTable)

/-! Large numbers, and what a value is made of. -/
namespace Loop
open Machine (Val)

set_option allowUnsafeReducibility true in
attribute [local irreducible] Array.getD

/-! ### The parts of a value -/

theorem cell_of {V : Nat → Option (BitVec 32)} {L : Nat → Option BigInteger} : ∀ {vs : List Val} {p : Nat}, Cells V L vs p → ∀ j (h : j < vs.length), ∃ c, V (p + j) = some c ∧ At V L vs[j] c
  | _ :: _, _, ⟨a, _⟩, 0, _ => a
  | _ :: _, p, ⟨_, b⟩, j + 1, h => by
    obtain ⟨c, e, a⟩ := cell_of b j (by simpa using h)
    exact ⟨c, by rw [← e]; congr 1; omega, a⟩

theorem head_toNat {tag n : Nat} (ht : tag < 2 ^ 22) (hn : n < 256) : (BitVec.ofNat 32 (tag * 256 + n)).toNat = tag * 256 + n := toNat_ofNat (by omega)
theorem not_toNat {k : Nat} (h : k < 2 ^ 31) : (~~~(BitVec.ofNat 32 k)).toNat = 2 ^ 32 - 1 - k := by rw [BitVec.toNat_not, toNat_ofNat (by omega)]
theorem not_not_toNat {k : Nat} (h : k < 2 ^ 31) : (~~~(~~~(BitVec.ofNat 32 k))).toNat = k := by rw [BitVec.not_not, toNat_ofNat (by omega)]

/-- The three things that a value can be. -/
inductive Kind (t : TreeTable) (i : BitVec 32) : Val → Prop
  | small (n : Nat) (few : n < 2 ^ 30) (is : i = ~~~(BitVec.ofNat 32 n)) : Kind t i (.num n)
  | large (n k : Nat) (x : BigInteger) (many : 2 ^ 30 ≤ n) (place : i.toNat < 2 ^ 31) (few : k < 2 ^ 31) (head : t._cells[i.toNat]? = some (~~~(BitVec.ofNat 32 k))) (is : t._large[k]? = some x) (value : x.value = n) : Kind t i (.num n)
  | tree (tag : Nat) (vs : List Val) (place : i.toNat < 2 ^ 31) (ht : tag < 2 ^ 22) (hn : vs.length < 256) (head : t._cells[i.toNat]? = some (BitVec.ofNat 32 (tag * 256 + vs.length))) (parts : Listed t t._cells (i.toNat + 2) vs) : Kind t i (.con tag vs)

theorem kind {t : TreeTable} {v : Val} {i : BitVec 32} (h : Is t v i) : Kind t i v := by
  cases v with
  | num n =>
    simp only [Is, At] at h
    rcases h with ⟨a, b⟩ | ⟨a, b, _, k, x, c, d, e, f⟩
    · exact .small n a b
    · exact .large n k x a b c (view_some d) e f
  | con tag vs =>
    simp only [Is, At] at h
    obtain ⟨a, b, c, d, _, e⟩ := h
    exact .tree tag vs a b c (view_some d) fun j l => (cell_of e j l).imp fun _ ⟨a, b⟩ => ⟨view_some a, b⟩

theorem lt_of_some {a : Array (BitVec 32)} {p : Nat} {c : BitVec 32} (h : a[p]? = some c) : p < a.size := (Array.getElem?_eq_some_iff.mp h).1
theorem head_slt {tag n : Nat} (ht : tag < 2 ^ 22) (hn : n < 256) : (BitVec.ofNat 32 (tag * 256 + n)).slt 0#32 = false := by rw [slt_zero, head_toNat ht hn]; simp; omega
theorem not_slt {k : Nat} (h : k < 2 ^ 31) : (~~~(BitVec.ofNat 32 k)).slt 0#32 = true := by rw [slt_zero, not_toNat h]; simp; omega
theorem place_slt {i : BitVec 32} (h : i.toNat < 2 ^ 31) : i.slt 0#32 = false := by rw [slt_zero]; simp; omega
theorem head_count {tag n : Nat} (ht : tag < 2 ^ 22) (hn : n < 256) : BitVec.ofNat 32 (tag * 256 + n) &&& 255#32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, head_toNat ht hn, toNat_ofNat (by omega)]
  simp only [BitVec.toNat_ofNat, Nat.reducePow]
  rw [Nat.and_two_pow_sub_one_eq_mod _ 8]; omega
theorem head_tag {tag n : Nat} (ht : tag < 2 ^ 22) (hn : n < 256) : (BitVec.ofNat 32 (tag * 256 + n)).sshiftRight' 8#32 = BitVec.ofNat 32 tag := by
  have small := head_toNat ht hn
  generalize BitVec.ofNat 32 (tag * 256 + n) = h at small
  have e : h.sshiftRight' 8#32 = h >>> 8#32 := shift_small (by omega)
  rw [e]
  apply BitVec.eq_of_toNat_eq
  show (h >>> (8#32).toNat).toNat = _
  rw [BitVec.toNat_ushiftRight, small, toNat_ofNat (by omega), Nat.shiftRight_eq_div_pow]; simp; omega

theorem getNumber_ok {t : TreeTable} {v : Val} {i : BitVec 32} (h : Is t v i) : (t.GetNumber i).ifReturns fun r => ∃ n : Nat, v = .num n ∧ r.value = n := by
  simp only [TreeTable.GetNumber]
  cases kind h with
  | small n few is =>
    subst is
    rw [not_slt (by omega), ite_eq_left rfl, BitVec.not_not, Outcome.value_ifReturns]
    refine ⟨n, rfl, ?_⟩
    rw [BigInteger.value_ofInt64, BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_eq_toNat_of_lt (by rw [toNat_ofNat (by omega)]; omega), toNat_ofNat (by omega)]
  | large n k x many place few head is value =>
    rw [place_slt place, ite_eq_right (by decide), ite_eq_left (lt_of_some head), getD_of head, not_slt few, ite_eq_left rfl, not_not_toNat few]
    split
    · exact ⟨n, rfl, by rw [← value]; congr 1; simp [Array.getD_eq_getD_getElem?, is]⟩
    · trivial
  | tree tag vs place ht hn head parts =>
    rw [place_slt place, ite_eq_right (by decide), ite_eq_left (lt_of_some head), getD_of head, head_slt ht hn, ite_eq_right (by decide)]
    trivial

/-! ### New numbers -/

theorem toInt32_is {n : BigInteger} {a : Nat} (h : n.value = a) : (BigInteger.toInt32 n).ifReturns fun r => r.toNat = a ∧ a < 2 ^ 31 := by
  simp only [BigInteger.toInt32, BigInteger.toSigned, h]
  split
  case isFalse => trivial
  rename_i fits
  have small : a < 2 ^ 31 := by have := fits.2; simp at this; omega
  refine ⟨?_, small⟩
  rw [BitVec.toNat_ofInt]; omega

theorem findLarge_ok {t : TreeTable} (good : Good t) (hash : BitVec 32) {x : BigInteger} {n : Nat} (hx : x.value = n) (many : 2 ^ 30 ≤ n) :
    (t.FindLarge hash x).ifReturns fun r => r ≠ 0#32 → Is t (.num n) r := by
  simp only [TreeTable.FindLarge]
  refine loop_ifReturns (fun _ => True) trivial ?_
  rintro ⟨tries, slot⟩ -
  simp only [TreeTable.FindLarge.loop1]
  split; · exact fun h => absurd rfl h
  split
  case isFalse => trivial
  rename_i inside
  split; · exact fun h => absurd rfl h
  rename_i ne
  split
  case isFalse => trivial
  rename_i i1
  split
  case isFalse => trivial
  rename_i neg
  split
  case isFalse => trivial
  rename_i i2
  split
  case isFalse => trivial
  rename_i same
  intro _
  obtain ⟨v, is⟩ := good.slots _ _ (getElem?_of_getD inside _) ne
  simp only [low] at is
  have := good.size
  cases kind is with
  | small n few e => rw [e, not_toNat (by omega)] at i1; omega
  | tree tag vs place ht hn head parts => rw [getD_of head, head_slt ht hn] at neg; cases neg
  | large m k y many place few head e value =>
    rw [getD_of head, not_not_toNat few] at same
    have : t._large.getD k (BigInteger.of 0) = y := by simp [Array.getD_eq_getD_getElem?, e]
    rw [this] at same
    simp only [BigInteger.eq, decide_eq_true_eq] at same
    have : m = n := by omega
    subst this; exact is

theorem number_ok {t : TreeTable} (good : Good t) (x : BigInteger) : (t.Number x).ifReturns fun r => ∃ n : Nat, x.value = n ∧ Made t (.num n) r := by
  simp only [TreeTable.Number]
  split; · trivial
  rename_i pos
  have pos : 0 ≤ x.value := by
    simp only [BigInteger.sign] at pos
    split at pos
    · exact absurd (by decide) pos
    · omega
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le pos
  split
  · rename_i lt
    simp only [Outcome.bind_ifReturns]
    refine Outcome.ifReturns_mono (toInt32_is hn) fun r ⟨e, l⟩ => ?_
    have : n < 2 ^ 30 := by
      have : (BigInteger.of 1073741824).value = 1073741824 := by decide
      simp only [BigInteger.lt, decide_eq_true_eq, this, hn] at lt; omega
    refine ⟨n, hn, good, .refl t, ?_⟩
    simp only [Is, At]
    exact .inl ⟨this, by congr 1; apply BitVec.eq_of_toNat_eq; rw [toNat_ofNat (by omega)]; exact e⟩
  rename_i ge
  have many : 2 ^ 30 ≤ n := by
    have : (BigInteger.of 1073741824).value = 1073741824 := by decide
    simp only [BigInteger.lt, decide_eq_true_eq, this, hn] at ge; omega
  simp only [Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (any_ifReturns _) fun _ _ => Outcome.ifReturns_mono (any_ifReturns _) fun _ _ => Outcome.ifReturns_mono (any_ifReturns _) fun hash _ => Outcome.ifReturns_mono (findLarge_ok good hash hn many) fun r found => ?_
  split
  case isFalse ne => exact ⟨n, hn, good, .refl t, found ne⟩
  simp only [Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (reserve_ok good 0#32 (by decide)) ?_
  rintro ⟨m, u⟩ ⟨e1, room, ends, slots, larges, size, keeps⟩
  dsimp only at e1 ends slots larges size keeps ⊢
  subst e1
  rw [add_small t._end 1 (by omega) (by decide)]
  split
  case isFalse => trivial
  rename_i i0
  split
  case isFalse => trivial
  rename_i i1
  have few := good.larges
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero] at ends
  simp only [Outcome.bind_ifReturns]
  generalize hc : (u._cells.setIfInBounds t._end.toNat (~~~(BitVec.ofNat 32 u._large.size))).setIfInBounds (t._end.toNat + 1) 0#32 = cells
  have old (p : Nat) (h : p < t._end.toNat) : cells[p]? = u._cells[p]? := by rw [← hc, Array.getElem?_setIfInBounds_ne (by omega), Array.getElem?_setIfInBounds_ne (by omega)]
  have c0 : cells[t._end.toNat]? = some (~~~(BitVec.ofNat 32 t._large.size)) := by rw [← hc, Array.getElem?_setIfInBounds_ne (by omega), larges]; simp [i0]
  have c1 : cells[t._end.toNat + 1]? = some 0#32 := by rw [← hc]; simp [i1]
  have sz : cells.size < 2 ^ 31 := by rw [← hc]; simpa using size
  generalize hw : ({ _cells := cells, _end := u._end, _slots := u._slots, _count := u._count, _large := u._large.push x } : TreeTable) = w
  have w1 : w._cells = cells := by rw [← hw]
  have w2 : w._end = u._end := by rw [← hw]
  have w3 : w._large = t._large.push x := by rw [← hw, ← larges]
  have w4 : w._slots = t._slots := by rw [← hw, ← slots]
  have here (p : Nat) (h : p < w._end.toNat) : view w p = cells[p]? := by simp only [view]; rw [ite_eq_left h, w1]
  have grows : Grows t w := by
    refine ⟨fun p c e => ?_, fun k b e => ?_⟩
    · simp only [view] at e
      split at e
      · rename_i h; rw [here p (by rw [w2]; omega), old p h]; exact keeps p h c e
      · cases e
    · simp only [large] at *
      rw [w3, Array.getElem?_push]
      have := (Array.getElem?_eq_some_iff.mp e).1
      rw [ite_eq_right (by omega)]; exact e
  have is : Is w (.num n) t._end := by
    simp only [Is, At]
    exact .inr ⟨many, by omega, by rw [here _ (by rw [w2]; omega)]; exact c1, t._large.size, x, by omega, by rw [here _ (by rw [w2]; omega)]; exact c0, by simp [large, w3], hn⟩
  exact Outcome.ifReturns_mono (remember_made grows is (fun k h e ne => by rw [w4] at e; exact (good.slots k h e ne).imp fun _ a => grows.is a) (by rw [w3, w2]; simp; omega) (by rw [w2]; omega) (by rw [w1]; exact sz) hash) fun _ m => ⟨n, hn, m⟩
end Loop

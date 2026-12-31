-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import StepsInFrame
open Dotnet
open Compiled.Diesis.Largo (TreeTable AnswerTable Runner)

/-! What the operations give. -/
namespace Loop
open Machine (Val Prim primAt FindIn)

set_option allowUnsafeReducibility true in
attribute [local irreducible] Array.getD

variable {K : List Val} {D : Giving} {r : Runner}

/-! ### Small numbers -/

theorem small_is (t : TreeTable) {x : BitVec 32} {n : Nat} (h : x.toNat = n) (few : n < 2 ^ 30) : Is t (.num n) (~~~x) := by
  simp only [Is, At]
  exact .inl ⟨few, by congr 1; apply BitVec.eq_of_toNat_eq; rw [toNat_ofNat (by omega)]; exact h⟩

theorem neg_small {t : TreeTable} {v : Val} {i : BitVec 32} (h : Is t v i) (neg : i.slt 0#32 = true) : ∃ n, n < 2 ^ 30 ∧ v = .num n ∧ i = ~~~(BitVec.ofNat 32 n) := by
  cases kind h with
  | small n few is => exact ⟨n, few, rfl, is⟩
  | large n k x _ place => rw [place_slt place] at neg; cases neg
  | tree tag vs place => rw [place_slt place] at neg; cases neg

theorem small_slt {n m : Nat} (hn : n < 2 ^ 30) (hm : m < 2 ^ 30) : (~~~(BitVec.ofNat 32 n)).slt (~~~(BitVec.ofNat 32 m)) = decide (m < n) := by
  rw [not_slt_not (by rw [toNat_ofNat (by omega)]; omega) (by rw [toNat_ofNat (by omega)]; omega), toNat_ofNat (by omega), toNat_ofNat (by omega)]

/-- What an operation leaves behind: only the tables have changed, and there is a value. -/
def Result (T0 : TreeTable) (K : List Val) (D : Giving) (r : Runner) (x : BitVec 32 × Runner) (claim : Val → Prop) : Prop :=
  ∃ t a w, x.2 = { r with _trees := t, _answers := a } ∧ Tables T0 K D x.2 ∧ Grows r._trees t ∧ Is t w x.1 ∧ claim w

variable {T0 : TreeTable}

theorem Tables.with_trees (h : Tables T0 K D r) {t : TreeTable} (good : Good t) (grows : Grows r._trees t) : Tables T0 K D { r with _trees := t } :=
  ⟨fun k c e => by obtain ⟨v, a, b⟩ := h.constants k c e; exact ⟨v, a, grows.is b⟩, good, h.old.trans grows, h.answers.more grows, h.stack, h.index.more grows⟩

theorem result_same (tables : Tables T0 K D r) {w : Val} {c : BitVec 32} (is : Is r._trees w c) {claim : Val → Prop} (h : claim w) : Result T0 K D r (c, r) claim := ⟨r._trees, r._answers, w, rfl, tables, .refl _, is, h⟩

theorem truth_ok (tables : Tables T0 K D r) (b : Bool) {claim : Val → Prop} (h : claim (.bool b)) : (r.Truth b).ifReturns fun x => Result T0 K D r x claim := by
  simp only [Runner.Truth, Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (tree_ok tables.trees (vs := []) (fun j k => by simp at k) rfl (by decide)) ?_
  rintro ⟨c, t⟩ ⟨_, _, made⟩
  refine ⟨t, r._answers, _, rfl, tables.with_trees made.good made.grows, made.grows, made.is, ?_⟩
  cases b <;> exact h

theorem isLess_ok {t : TreeTable} (e : r._trees = t) {v u : Val} {i j : BitVec 32} (h : Is t v i) (g : Is t u j) : (r.IsLess i j).ifReturns fun x => ∃ n m, v = .num n ∧ u = .num m ∧ x = decide (n < m) := by
  subst e
  simp only [Runner.IsLess]
  split
  · rename_i both
    simp only [Bool.and_eq_true] at both
    obtain ⟨n, hn, rfl, rfl⟩ := neg_small h both.1
    obtain ⟨m, hm, rfl, rfl⟩ := neg_small g both.2
    exact ⟨n, m, rfl, rfl, small_slt hm hn⟩
  · simp only [Outcome.bind_ifReturns]
    refine Outcome.ifReturns_mono (getNumber_ok h) ?_
    rintro x ⟨n, rfl, hn⟩
    refine Outcome.ifReturns_mono (getNumber_ok g) ?_
    rintro y ⟨m, rfl, hm⟩
    refine ⟨n, m, rfl, rfl, ?_⟩
    simp only [BigInteger.lt, hn, hm]
    by_cases l : n < m
    · rw [decide_eq_true l, decide_eq_true (by omega)]
    · rw [decide_eq_false l, decide_eq_false (by omega)]

theorem before_ok (tables : Tables T0 K D r) {v : Val} {i : BitVec 32} (h : Is r._trees v i) : (r.BeforeNumber i).ifReturns fun x => ∃ m, v = .num (m + 1) ∧ Result T0 K D r x fun w => w = .num m := by
  simp only [Runner.BeforeNumber]
  split; · trivial
  rename_i ne
  split
  · rename_i neg
    obtain ⟨n, hn, rfl, rfl⟩ := neg_small h neg
    cases n with
    | zero => exact absurd (by decide) ne
    | succ m =>
      refine ⟨m, rfl, ?_⟩
      have : ~~~(BitVec.ofNat 32 (m + 1)) + 1#32 = ~~~(BitVec.ofNat 32 m) := by
        have : BitVec.ofNat 32 (m + 1) = BitVec.ofNat 32 m + 1#32 := by apply BitVec.eq_of_toNat_eq; simp
        rw [this, not_inc]
      rw [this]
      exact result_same tables (small_is _ (toNat_ofNat (by omega)) (by omega)) rfl
  · rename_i pos
    simp only [Outcome.bind_ifReturns]
    refine Outcome.ifReturns_mono (getNumber_ok h) ?_
    rintro x ⟨n, rfl, hn⟩
    refine BigInteger.checked_ifReturns fun y e => ?_
    refine Outcome.ifReturns_mono (number_ok tables.trees y) ?_
    rintro ⟨c, t⟩ ⟨m, hm, made⟩
    have one : (BigInteger.of 1).value = 1 := by decide
    rw [hn, hm, one] at e
    exact ⟨m, by congr 1; omega, t, r._answers, _, rfl, tables.with_trees made.good made.grows, made.grows, made.is, rfl⟩

/-! ### Operations on one value -/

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

theorem and_small (x : BitVec 32) {y : BitVec 32} (h : y.toNat < 2 ^ 30) : (x &&& y).toNat < 2 ^ 30 := by
  rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right h

theorem calculateOne_ok {v : Val} {i : BitVec 32} (h : Is r._trees v i) (op : BitVec 32) :
    (r.Calculate_int_int op i).ifReturns fun c => ∃ w, Is r._trees w c ∧ ∃ p, primAt op.toNat = some p ∧ p.Gives [v] w := by
  have keeps : ∀ p c, view r._trees p = some c → r._trees._cells[p]? = some c := fun _ _ => view_some
  simp only [Runner.Calculate_int_int]
  split
  · rename_i e; subst e
    simp only [Outcome.bind_ifReturns, TreeTable.IsNumber, TreeTable.Tag]
    cases kind h with
    | small n few is =>
      subst is
      rw [not_slt (by omega), ite_eq_left rfl]
      exact ⟨.num 0, small_is _ (x := 0#32) rfl (by decide), ⟨.tag, rfl, .tag _⟩⟩
    | large n k x many place few head =>
      rw [place_slt place, ite_eq_right (by decide), ite_eq_left (lt_of_some head), getD_of head, not_slt few]
      exact ⟨.num 0, small_is _ (x := 0#32) rfl (by decide), ⟨.tag, rfl, .tag _⟩⟩
    | tree tag vs place ht hn head =>
      rw [place_slt place, ite_eq_right (by decide), ite_eq_left (lt_of_some head), getD_of head, head_slt ht hn]
      simp only [Outcome.value_ifReturns, Bool.false_eq_true, ite_false, Outcome.bind_ifReturns]
      rw [ite_eq_left (lt_of_some head), head_tag ht hn]
      have tn : (BitVec.ofNat 32 tag).toNat = tag := toNat_ofNat (by omega)
      exact ⟨.num (tag + 1), small_is _ (by rw [add_small _ 1 (by omega) (by decide), tn]) (by omega), ⟨.tag, rfl, .tag (.con tag vs)⟩⟩
  split
  · rename_i e; subst e
    simp only [Outcome.bind_ifReturns, TreeTable.LooseBound]
    refine Outcome.ifReturns_mono (known_ok keeps h) fun k e => ?_
    subst e
    exact ⟨_, small_is _ rfl (and_small _ (by decide)), ⟨.loose, rfl, .loose _⟩⟩
  split
  · rename_i e; subst e
    simp only [Outcome.bind_ifReturns, TreeTable.FreeBound]
    refine Outcome.ifReturns_mono (known_ok keeps h) fun k e => ?_
    subst e
    exact ⟨_, small_is _ rfl (and_small _ (by decide)), ⟨.free, rfl, .free _⟩⟩
  split
  · rename_i e; subst e
    simp only [Outcome.bind_ifReturns, TreeTable.HasParameter]
    refine Outcome.ifReturns_mono (known_ok keeps h) fun k e => ?_
    subst e
    refine ⟨.num (if (known v).slt 0#32 then 1 else 0), ?_, ⟨.param, rfl, .param _⟩⟩
    split
    · exact small_is _ (x := 1#32) rfl (by decide)
    · exact small_is _ (x := 0#32) rfl (by decide)
  simp only [Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (getNumber_ok h) ?_
  rintro x ⟨n, rfl, hn⟩
  split
  · rename_i e; subst e
    exact ⟨_, h, ⟨.asNumber, rfl, .asNumber n⟩⟩
  split
  case isFalse => trivial
  rename_i e
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.not_eq_eq_eq_not] at e
  obtain ⟨rfl, len⟩ := e
  obtain ⟨l, _⟩ := length_is hn
  have zero : (BigInteger.of 0).value = 0 := by decide
  rw [slt64 (by decide) (by rw [l]; split <;> omega)] at len
  simp only [Bool.not_true, decide_eq_false_iff_not, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.not_lt] at len
  split
  · rename_i z
    simp only [BigInteger.eq, decide_eq_true_eq, zero, hn] at z
    have : n = 0 := by omega
    subst this
    exact ⟨.num 0, small_is _ (x := 0#32) rfl (by decide), ⟨.log, rfl, .log 0⟩⟩
  · rename_i z
    simp only [BigInteger.eq, decide_eq_true_eq, zero, hn] at z
    rw [ite_eq_right (by omega)] at l
    refine ⟨.num n.log2, small_is _ ?_ (by omega), ⟨.log, rfl, .log n⟩⟩
    have : (BigInteger.getBitLength x - 1#64).toNat = n.log2 := by rw [BitVec.toNat_sub, l]; simp; omega
    rw [BitVec.toNat_setWidth, this]; omega
end Loop

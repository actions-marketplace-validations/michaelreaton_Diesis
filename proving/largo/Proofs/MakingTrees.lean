-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import TreeTables
open Dotnet
open Compiled.Diesis.Largo (TreeTable)

/-! The methods that make trees. -/
namespace Loop
open Machine (Val)

set_option allowUnsafeReducibility true in
attribute [local irreducible] Array.getD

/-! ### What is known of a value -/

theorem view_some {t : TreeTable} {p : Nat} {c : BitVec 32} (h : view t p = some c) : t._cells[p]? = some c := by
  simp only [view] at h; split at h
  · exact h
  · cases h
theorem getD_of {a : Array (BitVec 32)} {p : Nat} {c d : BitVec 32} (h : a[p]? = some c) : a.getD p d = c := by simp [Array.getD_eq_getD_getElem?, h]

theorem known_ok {t u : TreeTable} (keeps : ∀ p c, view t p = some c → u._cells[p]? = some c) {v : Val} {i : BitVec 32} (h : Is t v i) :
    (TreeTable.Known u i).ifReturns fun r => r = known v := by
  simp only [TreeTable.Known]
  cases v with
  | num n =>
    simp only [Is, At] at h
    split
    · simp [known]
    · rename_i pos
      rcases h with ⟨a, rfl⟩ | ⟨_, b, c, _⟩
      · rw [slt_zero, BitVec.toNat_not, toNat_ofNat (by omega)] at pos; simp at pos; omega
      · split
        · have : (i + 1#32).toNat = i.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
          rw [Outcome.value_ifReturns, this, getD_of (keeps _ _ c)]; simp [known]
        · trivial
  | con s vs =>
    simp only [Is, At] at h
    obtain ⟨b, _, _, _, c, _⟩ := h
    split
    · rename_i neg; rw [slt_zero] at neg; simp at neg; omega
    · split
      · have : (i + 1#32).toNat = i.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
        rw [Outcome.value_ifReturns, this, getD_of (keeps _ _ c)]
      · trivial

theorem next_ok {t : TreeTable} {v : Val} {i : BitVec 32} (h : Is t v i) (limit : Nat) (few : limit < 2 ^ 30) :
    (if i.slt 0#32 && (~~~i).slt (BitVec.ofNat 32 limit) then ~~~i + 1#32 else BitVec.ofNat 32 limit) = next limit v := by
  cases v with
  | num n =>
    simp only [Is, At] at h
    rcases h with ⟨a, rfl⟩ | ⟨a, b, _⟩
    · rw [BitVec.not_not, slt_zero, BitVec.toNat_not, slt_of (by rw [toNat_ofNat (by omega)]; omega) (by rw [toNat_ofNat (by omega)]; omega), toNat_ofNat (by omega), toNat_ofNat (by omega)]
      simp only [next, Bool.and_eq_true, decide_eq_true_eq]
      by_cases h : n < limit
      · rw [ite_eq_left h, ite_eq_left ⟨by omega, h⟩]; apply BitVec.eq_of_toNat_eq; simp
      · rw [ite_eq_right h, ite_eq_right (by omega)]
    · rw [slt_zero, decide_eq_false (by omega)]; simp only [next, Bool.false_and, Bool.false_eq_true, ite_false]
      rw [ite_eq_right (by omega)]
  | con s vs =>
    simp only [Is, At] at h
    rw [slt_zero, decide_eq_false (by omega)]; simp [next]

theorem of1_ok {t u : TreeTable} (keeps : ∀ p c, view t p = some c → u._cells[p]? = some c) {v : Val} {i : BitVec 32} (h : Is t v i) (tag : BitVec 32) :
    (TreeTable.Of1 u tag i).ifReturns fun r => r = known1 tag v (known v) := by
  simp only [TreeTable.Of1, TreeTable.Of0]
  split
  · rename_i e; rw [Outcome.value_ifReturns, known1, ite_eq_left e, ← next_ok h 65535 (by decide)]
  · rename_i e
    simp only [Outcome.bind_ifReturns]
    refine Outcome.ifReturns_mono (known_ok keeps h) fun r is => ?_
    subst is
    rw [Outcome.value_ifReturns, known1, ite_eq_right e]

theorem both_is (a b : BitVec 32) : TreeTable.Both a b = .value (both a b) := rfl
theorem under_is (a : BitVec 32) : TreeTable.Under a = .value (under a) := rfl

theorem of2_ok {t u : TreeTable} (keeps : ∀ p c, view t p = some c → u._cells[p]? = some c) {v w : Val} {i j : BitVec 32} (h : Is t v i) (g : Is t w j) (tag : BitVec 32) :
    (TreeTable.Of2 u tag i j).ifReturns fun r => r = known2 tag v (known v) (known w) := by
  simp only [TreeTable.Of2, both_is, under_is, Outcome.value_bind, Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (known_ok keeps h) fun r is => ?_
  subst is
  refine Outcome.ifReturns_mono (known_ok keeps g) fun r is => ?_
  subst is
  simp only [known2, ← next_ok h 8191 (by decide)]
  split
  · rfl
  split
  · rfl
  · rfl

theorem of3_ok {t u : TreeTable} (keeps : ∀ p c, view t p = some c → u._cells[p]? = some c) {v w x : Val} {i j k : BitVec 32} (h : Is t v i) (g : Is t w j) (f : Is t x k) (tag : BitVec 32) :
    (TreeTable.Of3 u tag i j k).ifReturns fun r => r = known3 tag (known v) (known w) (known x) := by
  simp only [TreeTable.Of3, both_is, under_is, Outcome.value_bind, known3]
  split
  · simp only [Outcome.bind_ifReturns]
    refine Outcome.ifReturns_mono (known_ok keeps h) fun r is => ?_
    subst is
    refine Outcome.ifReturns_mono (known_ok keeps g) fun r is => ?_
    subst is
    refine Outcome.ifReturns_mono (known_ok keeps f) fun r is => ?_
    subst is; rfl
  split
  · simp only [Outcome.bind_ifReturns]
    refine Outcome.ifReturns_mono (known_ok keeps f) fun r is => ?_
    subst is; rfl
  · rfl

theorem any_ifReturns {α : Type} (x : Outcome α) : x.ifReturns fun _ => True := by cases x <;> trivial

/-! ### Trees that are there already -/

theorem head_is {tag count : BitVec 32} (h : tag.toNat < 2 ^ 22) (g : count.toNat < 256) : (tag <<< 8#32) ||| count = BitVec.ofNat 32 (tag.toNat * 256 + count.toNat) := by
  have : (tag <<< 8#32) ||| count = (tag <<< 8#32) + count := shifted_or g
  rw [this]
  apply BitVec.eq_of_toNat_eq
  rw [toNat_ofNat (by omega), BitVec.toNat_add]
  have : (tag <<< 8#32).toNat = tag.toNat * 256 := by
    show (tag <<< (8#32).toNat).toNat = _
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; simp; omega
  rw [this]; omega

theorem cells_are {V : Nat → Option (BitVec 32)} {L : Nat → Option BigInteger} : ∀ {ws vs : List Val} {p : Nat}, ws.length = vs.length → Cells V L ws p → (∀ j (h : j < vs.length) c, V (p + j) = some c → At V L vs[j] c) → ws = vs
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, e, _, _ | _ :: _, [], _, e, _, _ => by simp at e
  | w :: ws, v :: vs, p, e, ⟨⟨c, a, b⟩, d⟩, h => by
    have : v = w := (h 0 (by simp) c a).same b
    rw [this, cells_are (by simpa using e) d fun j l c f => h (j + 1) (by simp; omega) c (by rw [← f]; congr 1; omega)]

/-- A value with this head is a tree, and its branches are these if they stand in its cells. -/
theorem tree_of_head {t : TreeTable} (good : Good t) {v : Val} {i : BitVec 32} (h : Is t v i) {tag : Nat} {vs : List Val} (ht : tag < 2 ^ 22) (hn : vs.length < 256)
    (e : t._cells[i.toNat]? = some (BitVec.ofNat 32 (tag * 256 + vs.length))) (parts : ∀ j (h : j < vs.length) c, t._cells[i.toNat + 2 + j]? = some c → Is t vs[j] c) : Is t (.con tag vs) i := by
  cases v with
  | num n =>
    simp only [Is, At] at h
    rcases h with ⟨a, rfl⟩ | ⟨a, b, c, k, x, d, f, _⟩
    · have := good.size
      have := (Array.getElem?_eq_some_iff.mp e).1
      rw [BitVec.toNat_not, toNat_ofNat (by omega)] at this; omega
    · rw [view_some f] at e; exact (not_head ht hn d (Option.some.inj e).symm).elim
  | con s ws =>
    have h' := h
    simp only [Is, At] at h
    obtain ⟨_, b, c, d, _, f⟩ := h
    rw [view_some d] at e
    obtain ⟨rfl, l⟩ := head_eq b ht c hn (Option.some.inj e)
    rw [← cells_are l f fun j h c e => parts j h c (view_some e)]; exact h'

theorem add_small (i : BitVec 32) (k : Nat) (h : i.toNat < 2 ^ 31) (g : k < 2 ^ 31) : (i + BitVec.ofNat 32 k).toNat = i.toNat + k := by
  rw [BitVec.toNat_add, toNat_ofNat (by omega)]; omega

theorem find1_ok {t : TreeTable} (good : Good t) {v : Val} {i : BitVec 32} (h : Is t v i) {tag : Nat} (ht : tag < 2 ^ 22) (hash : BitVec 32) :
    (t.Find1 (BitVec.ofNat 32 (tag * 256 + 1)) hash i).ifReturns fun r => r ≠ 0#32 → Is t (.con tag [v]) r := by
  simp only [TreeTable.Find1]
  refine loop_ifReturns (fun _ => True) trivial ?_
  rintro ⟨tries, slot⟩ -
  simp only [TreeTable.Find1.loop1]
  repeat' split
  all_goals first | trivial | exact fun h => absurd rfl h | skip
  rename_i _ inside ne _ i1 e1 i2 e2
  intro _
  obtain ⟨_, is⟩ := good.slots _ _ (getElem?_of_getD inside _) ne
  simp only [low] at is
  have size := good.size
  refine tree_of_head good is ht (vs := [v]) (by simp) (by rw [getElem?_of_getD i1 0#32, e1]; rfl) ?_
  intro j l c e
  have : j = 0 := by simpa using l
  subst this
  rw [add_small _ 2 (by omega) (by decide)] at i2 e2
  simp only [Nat.add_zero] at e
  rw [getElem?_of_getD i2 0#32, e2] at e; cases e
  exact h

theorem find2_ok {t : TreeTable} (good : Good t) {v w : Val} {i j : BitVec 32} (h : Is t v i) (g : Is t w j) {tag : Nat} (ht : tag < 2 ^ 22) (hash : BitVec 32) :
    (t.Find2 (BitVec.ofNat 32 (tag * 256 + 2)) hash i j).ifReturns fun r => r ≠ 0#32 → Is t (.con tag [v, w]) r := by
  simp only [TreeTable.Find2]
  refine loop_ifReturns (fun _ => True) trivial ?_
  rintro ⟨tries, slot⟩ -
  simp only [TreeTable.Find2.loop1]
  repeat' split
  all_goals first | trivial | exact fun h => absurd rfl h | skip
  rename_i _ inside ne _ i1 e1 i2 e2 i3 e3
  intro _
  obtain ⟨_, is⟩ := good.slots _ _ (getElem?_of_getD inside _) ne
  simp only [low] at is
  have size := good.size
  refine tree_of_head good is ht (by simp) (by rw [getElem?_of_getD i1 0#32, e1]; rfl) ?_
  intro k l c e
  rw [add_small _ 2 (by omega) (by decide)] at i2 e2
  rw [add_small _ 3 (by omega) (by decide)] at i3 e3
  simp only [Nat.add_assoc] at e
  match k, l with
  | 0, _ => rw [getElem?_of_getD i2 0#32, e2] at e; cases e; exact h
  | 1, _ => rw [getElem?_of_getD i3 0#32, e3] at e; cases e; exact g

end Loop

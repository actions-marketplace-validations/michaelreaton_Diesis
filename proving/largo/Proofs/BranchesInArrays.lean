-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import OneBranch
import TwoBranches
open Dotnet
open Compiled.Diesis.Largo (TreeTable)

/-! Trees whose branches stand in an array. -/
namespace Loop
open Machine (Val)

set_option allowUnsafeReducibility true in
attribute [local irreducible] Array.getD

/-- From this place on the array has the numbers of these values. -/
def Listed (t : TreeTable) (a : Array (BitVec 32)) (s : Nat) (vs : List Val) : Prop := ∀ j (h : j < vs.length), ∃ c, a[s + j]? = some c ∧ Is t vs[j] c

theorem slt_step {x n : BitVec 32} (h : x.slt n = true) (hn : n.toNat < 2 ^ 31) (hx : x.toNat < 2 ^ 31) : x.toNat < n.toNat ∧ (x + 1#32).toNat = x.toNat + 1 := by
  rw [slt_of hx hn, decide_eq_true_eq] at h
  exact ⟨h, add_small _ 1 hx (by decide)⟩

theorem same_ok (t : TreeTable) (place : BitVec 32) (a : Array (BitVec 32)) (start count : BitVec 32) (hp : place.toNat < 2 ^ 31 + 2) (hc : count.toNat < 2 ^ 30) (hs : start.toNat + count.toNat < 2 ^ 32) :
    (t.Same place a start count).ifReturns fun r => r = true → ∀ j, j < count.toNat → ∃ c, t._cells[place.toNat + j]? = some c ∧ a[start.toNat + j]? = some c := by
  simp only [TreeTable.Same]
  refine loop_ifReturns (fun (x : BitVec 32) => x.toNat ≤ count.toNat ∧ ∀ j, j < x.toNat → ∃ c, t._cells[place.toNat + j]? = some c ∧ a[start.toNat + j]? = some c) ⟨by simp, by simp⟩ ?_
  rintro x ⟨le, all⟩
  simp only [TreeTable.Same.loop1]
  split
  · rename_i lt
    obtain ⟨lt, one⟩ := slt_step lt (by omega) (by omega)
    have p1 : (place + x).toNat = place.toNat + x.toNat := by rw [BitVec.toNat_add]; omega
    have s1 : (start + x).toNat = start.toNat + x.toNat := by rw [BitVec.toNat_add]; omega
    rw [p1, s1]
    split
    case isFalse => trivial
    rename_i i1
    split
    case isFalse => trivial
    rename_i i2
    split
    · rename_i e
      refine ⟨by omega, fun j l => ?_⟩
      by_cases h : j < x.toNat
      · exact all j h
      · have : j = x.toNat := by omega
        subst this
        exact ⟨_, getElem?_of_getD i1 0#32, by rw [e]; exact getElem?_of_getD i2 0#32⟩
    · intro h; cases h
  · rename_i ge
    rw [slt_of (by omega) (by omega), decide_eq_true_eq] at ge
    intro _ j l
    exact all j (by omega)

theorem find_ok {t : TreeTable} (good : Good t) {a : Array (BitVec 32)} {start count : BitVec 32} {vs : List Val} (l : Listed t a start.toNat vs) (hc : count.toNat = vs.length) (hn : vs.length < 256) (hs : start.toNat + count.toNat < 2 ^ 32) {tag : Nat} (ht : tag < 2 ^ 22) (hash : BitVec 32) :
    (t.Find (BitVec.ofNat 32 (tag * 256 + vs.length)) hash a start count).ifReturns fun r => r ≠ 0#32 → Is t (.con tag vs) r := by
  simp only [TreeTable.Find]
  refine loop_ifReturns (fun _ => True) trivial ?_
  rintro ⟨tries, slot⟩ -
  simp only [TreeTable.Find.loop1]
  split; · exact fun h => absurd rfl h
  split
  case isFalse => trivial
  rename_i inside
  split; · exact fun h => absurd rfl h
  rename_i ne
  split
  case isFalse => trivial
  split
  case isFalse => trivial
  rename_i i1
  split
  case isFalse => trivial
  rename_i e1
  have size := good.size
  obtain ⟨_, is⟩ := good.slots _ _ (getElem?_of_getD inside _) ne
  simp only [low] at is
  have p2 := add_small (BitVec.setWidth 32 (t._slots.getD slot.toNat 0#64 &&& 4294967295#64)) 2 (by omega) (by decide)
  simp only [Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (same_ok t _ a start count (by rw [p2]; omega) (by omega) hs) fun r same => ?_
  split
  case isFalse => trivial
  rename_i yes
  intro _
  refine tree_of_head good is ht hn (by rw [getElem?_of_getD i1 0#32, e1]) fun j h c e => ?_
  obtain ⟨d, d1, d2⟩ := same yes j (by omega)
  obtain ⟨x, x1, x2⟩ := l j h
  rw [p2, e] at d1; cases d1
  rw [d2] at x1; cases x1
  exact x2

theorem cells_of {V : Nat → Option (BitVec 32)} {L : Nat → Option BigInteger} : ∀ {vs : List Val} {p : Nat}, (∀ j (h : j < vs.length), ∃ c, V (p + j) = some c ∧ At V L vs[j] c) → Cells V L vs p
  | [], _, _ => trivial
  | v :: vs, p, h => ⟨h 0 (by simp), cells_of fun j l => by
      obtain ⟨c, a, b⟩ := h (j + 1) (by simp; omega)
      exact ⟨c, by rw [← a]; congr 1; omega, b⟩⟩

/-- The last part of making a tree: the branches are copied and the hint is written. -/
theorem tree_loop {t u : TreeTable} (good : Good t) (room : t._end.toNat ≤ 2 ^ 30) {tag : Nat} (ht : tag < 2 ^ 22) {vs : List Val} (hn : vs.length < 256)
    {a : Array (BitVec 32)} {start count : BitVec 32} (l : Listed t a start.toNat vs) (hc : count.toNat = vs.length) (hs : start.toNat + count.toNat < 2 ^ 32)
    (ends : u._end.toNat = t._end.toNat + count.toNat + 2) (larges : u._large = t._large) (slots : u._slots = t._slots)
    (keeps : ∀ p, p < t._end.toNat → ∀ c, t._cells[p]? = some c → u._cells[p]? = some c)
    {cells : Array (BitVec 32)} (size : cells.size < 2 ^ 31) (old : ∀ p, p < t._end.toNat → cells[p]? = u._cells[p]?) (c0 : cells[t._end.toNat]? = some (BitVec.ofNat 32 (tag * 256 + vs.length))) (c1 : cells[t._end.toNat + 1]? = some (known (.con tag vs))) (hash : BitVec 32) :
    (loop (fun (s : BitVec 32 × Array (BitVec 32)) => TreeTable.Tree.loop1 count start a t._end u._end u._slots u._count u._large hash s.1 s.2) (0#32, cells)).ifReturns fun r => Made t (.con tag vs) r := by
  refine loop_ifReturns (fun (s : BitVec 32 × Array (BitVec 32)) => s.1.toNat ≤ count.toNat ∧ s.2.size < 2 ^ 31 ∧ (∀ p, p < t._end.toNat + 2 → s.2[p]? = cells[p]?) ∧ ∀ j, j < s.1.toNat → s.2[t._end.toNat + 2 + j]? = a[start.toNat + j]? ∧ t._end.toNat + 2 + j < s.2.size) ⟨by simp, size, fun _ _ => rfl, by simp⟩ ?_
  rintro ⟨x, now⟩ ⟨le, size', same, all⟩
  dsimp only at le size' same all ⊢
  simp only [TreeTable.Tree.loop1]
  split
  · rename_i lt
    obtain ⟨lt, one⟩ := slt_step lt (by omega) (by omega)
    have s1 : (start + x).toNat = start.toNat + x.toNat := by rw [BitVec.toNat_add]; omega
    have p1 : (t._end + 2#32 + x).toNat = t._end.toNat + 2 + x.toNat := by rw [BitVec.toNat_add, add_small _ 2 (by omega) (by decide)]; omega
    rw [s1, p1]
    split
    case isFalse => trivial
    rename_i i1
    split
    case isFalse => trivial
    rename_i i2
    refine ⟨by dsimp only; omega, by simpa using size', fun p h => ?_, fun j h => ?_⟩
    · simp only; rw [Array.getElem?_setIfInBounds_ne (by omega)]; exact same p h
    · simp only [Array.size_setIfInBounds]
      dsimp only at h
      by_cases e : j = x.toNat
      · subst e
        refine ⟨?_, i2⟩
        rw [getElem?_of_getD i1 0#32]; simp [i2]
      · rw [Array.getElem?_setIfInBounds_ne (by omega)]; exact all j (by omega)
  · rename_i ge
    rw [slt_of (by omega) (by omega), decide_eq_true_eq] at ge
    simp only [Outcome.bind_ifReturns]
    have := new_tree (u := { u with _cells := now }) good room ht hn (by rw [← hc]; exact ends) size' larges slots
      (fun p h c e => by simp only; rw [same p (by omega), old p h]; exact keeps p h c e) (by simp only; rw [same _ (by omega)]; exact c0) (by simp only; rw [same _ (by omega)]; exact c1)
      (fun V sub here => cells_of fun j h => by
        obtain ⟨c, c1, c2⟩ := l j h
        exact ⟨c, by rw [here j h]; simp only; rw [(all j (by omega)).1]; exact c1, At.more sub (fun _ _ h => h) c2⟩)
    obtain ⟨grows, is, hints, l, few⟩ := this
    exact Outcome.ifReturns_mono (remember_made grows is hints l few size' hash) fun _ made => made

end Loop

-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import BranchesInArrays
open Dotnet
open Compiled.Diesis.Largo (TreeTable)

/-! The call that makes a tree from an array. -/
namespace Loop
open Machine (Val)

set_option allowUnsafeReducibility true in
attribute [local irreducible] Array.getD

theorem known_zero {tag : Nat} {vs : List Val} (h1 : vs.length ≠ 1) (h2 : vs.length ≠ 2) (h3 : vs.length ≠ 3) : known (.con tag vs) = 0#32 := by
  match vs, h1, h2, h3 with
  | [], _, _, _ => simp [known]
  | [_], h, _, _ => exact absurd rfl h
  | [_, _], _, h, _ => exact absurd rfl h
  | [_, _, _], _, _, h => exact absurd rfl h
  | _ :: _ :: _ :: _ :: _, _, _, _ => simp [known]

theorem tree_ok {t : TreeTable} (good : Good t) {tag : BitVec 32} {a : Array (BitVec 32)} {start count : BitVec 32} {vs : List Val} (l : Listed t a start.toNat vs) (hc : count.toNat = vs.length) (hs : start.toNat + count.toNat < 2 ^ 32) :
    (t.Tree tag a start count).ifReturns fun r => tag.toNat < 2 ^ 22 ∧ vs.length < 256 ∧ Made t (.con tag.toNat vs) r := by
  unfold TreeTable.Tree
  split
  case isFalse => trivial
  dsimp only
  rename_i small
  have ht : tag.toNat < 2 ^ 22 := by simp [BitVec.ult] at small; exact small.1
  have hn : vs.length < 256 := by simp [BitVec.ult] at small; omega
  split
  · rename_i e
    split
    case isFalse => trivial
    match vs, l, hc with
    | [v], l, _ =>
      obtain ⟨c, c1, c2⟩ := l 0 (by simp)
      rw [Nat.add_zero] at c1
      rw [getD_of c1]
      exact Outcome.ifReturns_mono (tree1_ok good c2) fun _ ⟨h, m⟩ => ⟨h, by simp, m⟩
    | [], _, hc => subst e; simp at hc
    | _ :: _ :: _, _, hc => subst e; simp at hc
  rename_i n1
  split
  · rename_i e
    split
    case isFalse => trivial
    split
    case isFalse => trivial
    match vs, l, hc with
    | [v, w], l, hc =>
      obtain ⟨c, c1, c2⟩ := l 0 (by simp)
      rw [Nat.add_zero] at c1
      obtain ⟨d, d1, d2⟩ := l 1 (by simp)
      have : (start + 1#32).toNat = start.toNat + 1 := by rw [BitVec.toNat_add]; simp at hc ⊢; omega
      rw [getD_of c1, this, getD_of d1]
      exact Outcome.ifReturns_mono (tree2_ok good c2 d2) fun _ ⟨h, m⟩ => ⟨h, by simp, m⟩
    | [], _, hc | [_], _, hc => subst e; simp at hc
    | _ :: _ :: _ :: _, _, hc => subst e; simp at hc
  rename_i n2
  rw [head_is ht (by omega), hc]
  simp only [Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (any_ifReturns _) fun hash _ => Outcome.ifReturns_mono (find_ok good l hc hn hs ht hash) fun r found => ?_
  split
  case isFalse ne => exact ⟨ht, hn, good, .refl t, found ne⟩
  simp only [Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (reserve_ok good count (by omega)) ?_
  rintro ⟨m, u⟩ ⟨e1, room, ends, slots, larges, size, keeps⟩
  dsimp only at e1 ends slots larges size keeps ⊢
  subst e1
  rw [add_small t._end 1 (by omega) (by decide)]
  split
  case isFalse => trivial
  rename_i i0
  have rest (k : BitVec 32) (hk : k = known (.con tag.toNat vs)) : (if t._end.toNat + 1 < u._cells.size then
      loop (fun (s : BitVec 32 × Array (BitVec 32)) => TreeTable.Tree.loop1 count start a t._end u._end u._slots u._count u._large hash s.1 s.2) (0#32, (u._cells.setIfInBounds t._end.toNat (BitVec.ofNat 32 (tag.toNat * 256 + vs.length))).setIfInBounds (t._end.toNat + 1) k)
      else .throws .indexOutOfRange).ifReturns fun r => tag.toNat < 2 ^ 22 ∧ vs.length < 256 ∧ Made t (.con tag.toNat vs) r := by
    split
    case isFalse => trivial
    rename_i i1
    refine Outcome.ifReturns_mono (tree_loop (u := u) good room ht hn l hc hs ends larges slots keeps (by simpa using size) ?_ ?_ ?_ hash) fun _ m => ⟨ht, hn, m⟩
    · intro p h; rw [Array.getElem?_setIfInBounds_ne (by omega), Array.getElem?_setIfInBounds_ne (by omega)]
    · rw [Array.getElem?_setIfInBounds_ne (by omega)]; simp [i0]
    · rw [← hk]; simp [i1]
  split
  · rename_i e
    split
    case isFalse => trivial
    split
    case isFalse => trivial
    split
    case isFalse => trivial
    match vs, l, hc, rest with
    | [v, w, x], l, hc, rest =>
      obtain ⟨c, c1, c2⟩ := l 0 (by simp)
      rw [Nat.add_zero] at c1
      obtain ⟨d, d1, d2⟩ := l 1 (by simp)
      obtain ⟨f, f1, f2⟩ := l 2 (by simp)
      have s1 : (start + 1#32).toNat = start.toNat + 1 := by rw [BitVec.toNat_add]; simp at hc ⊢; omega
      have s2 : (start + 2#32).toNat = start.toNat + 2 := by rw [BitVec.toNat_add]; simp at hc ⊢; omega
      rw [getD_of c1, s1, getD_of d1, s2, getD_of f1]
      simp only [Outcome.bind_ifReturns]
      refine Outcome.ifReturns_mono (of3_ok (t := t) ?_ c2 d2 f2 tag) fun k is => ?_
      · intro p c e
        simp only [view] at e; split at e
        · rename_i l; rw [Array.getElem?_setIfInBounds_ne (by omega)]; exact keeps p l c e
        · cases e
      · exact rest k (by rw [is]; simp [known])
    | [], _, hc, _ | [_], _, hc, _ | [_, _], _, hc, _ => subst e; simp at hc
    | _ :: _ :: _ :: _ :: _, _, hc, _ => subst e; simp at hc
  · rename_i n3
    have h (n : Nat) (hn : n < 256) (ne : count ≠ BitVec.ofNat 32 n) : vs.length ≠ n := fun e => ne (by apply BitVec.eq_of_toNat_eq; rw [toNat_ofNat (by omega)]; omega)
    exact rest _ (known_zero (h 1 (by decide) n1) (h 2 (by decide) n2) (h 3 (by decide) n3)).symm
end Loop

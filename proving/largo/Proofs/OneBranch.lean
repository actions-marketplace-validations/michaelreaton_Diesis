-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import MakingTrees
open Dotnet
open Compiled.Diesis.Largo (TreeTable)

/-! New trees. -/
namespace Loop
open Machine (Val)

set_option allowUnsafeReducibility true in
attribute [local irreducible] Array.getD

theorem tree1_ok {t : TreeTable} (good : Good t) {tag : BitVec 32} {v : Val} {i : BitVec 32} (h : Is t v i) :
    (t.Tree1 tag i).ifReturns fun r => tag.toNat < 2 ^ 22 ∧ Made t (.con tag.toNat [v]) r := by
  simp only [TreeTable.Tree1]
  split
  case isFalse => trivial
  rename_i small
  have ht : tag.toNat < 2 ^ 22 := by simpa [BitVec.ult] using small
  rw [head_is ht (by decide)]
  simp only [Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (any_ifReturns _) fun _ _ => Outcome.ifReturns_mono (any_ifReturns _) fun hash _ => Outcome.ifReturns_mono (find1_ok good h ht hash) fun r found => ?_
  split
  case isFalse ne => exact ⟨ht, good, .refl t, found ne⟩
  simp only [Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (reserve_ok good 1#32 (by decide)) ?_
  rintro ⟨m, u⟩ ⟨e1, room, ends, slots, larges, size, keeps⟩
  dsimp only at e1 ends slots larges size keeps ⊢
  subst e1
  have few : t._end.toNat < 2 ^ 31 := by omega
  rw [add_small _ 1 few (by decide), add_small _ 2 few (by decide)]
  split
  case isFalse => trivial
  rename_i i0
  simp only [Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (of1_ok (t := t) ?_ h tag) ?_
  · intro p c e
    simp only [view] at e; split at e
    · rename_i l; rw [Array.getElem?_setIfInBounds_ne (by omega)]; exact keeps p l c e
    · cases e
  intro k is
  split
  case isFalse => trivial
  rename_i i1
  split
  case isFalse => trivial
  rename_i i2
  simp only [Outcome.bind_ifReturns]
  have := new_tree (u := { u with _cells := ((u._cells.setIfInBounds t._end.toNat (BitVec.ofNat 32 (tag.toNat * 256 + 1))).setIfInBounds (t._end.toNat + 1) k).setIfInBounds (t._end.toNat + 2) i }) good room ht (vs := [v]) (by simp)
    ends (by simp; exact size) larges slots ?_ ?_ ?_ ?_
  · obtain ⟨grows, is, hints, l, few⟩ := this
    exact Outcome.ifReturns_mono (remember_made grows is hints l few (by simp; exact size) hash) fun _ made => ⟨ht, made⟩
  · intro p l c e
    simp only; rw [Array.getElem?_setIfInBounds_ne (by omega), Array.getElem?_setIfInBounds_ne (by omega), Array.getElem?_setIfInBounds_ne (by omega)]
    exact keeps p l c e
  · simp only; rw [Array.getElem?_setIfInBounds_ne (by omega), Array.getElem?_setIfInBounds_ne (by omega)]; simp [i0]
  · simp only; rw [Array.getElem?_setIfInBounds_ne (by omega)]; simp [i1, is, known]
  · intro V sub same
    refine ⟨⟨i, ?_, At.more sub (fun _ _ h => h) h⟩, trivial⟩
    have := same 0 (by simp)
    simp only [Nat.add_zero] at this
    rw [this]; simp [i2]
end Loop

-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Answers
open Dotnet
open Compiled.Diesis.Largo (TreeTable AnswerTable)

/-! What is remembered of the functions. -/
namespace Loop
open Machine (Val Prim)

set_option allowUnsafeReducibility true in
attribute [local irreducible] Array.getD

/-! ### Remembering -/

theorem Records.set {t : TreeTable} {D : Giving} {cells : Array (BitVec 32)} {last : Nat} {slots : Array (BitVec 64)} (s : Records t D cells last slots) {k : Nat} {x : BitVec 64} (h : x = 0#64 ∨ Record t D cells last (low x).toNat) : Records t D cells last (slots.setIfInBounds k x) := by
  intro j y e ne
  simp only [Array.getElem?_setIfInBounds] at e
  split at e
  · split at e
    · cases e; exact h.resolve_left ne
    · cases e
  · exact s j y e ne

/-- Only the hints change. -/
structure SameAnswers (a b : AnswerTable) : Prop where
  cells : b._cells = a._cells
  ends : b._end = a._end
  recents : b._recent = a._recent

theorem makeRoom_answers {t : TreeTable} {D : Giving} (a : AnswerTable) (s : Records t D a._cells a._end.toNat a._slots) : a.MakeRoom.ifReturns fun b => SameAnswers a b ∧ Records t D a._cells a._end.toNat b._slots := by
  simp only [AnswerTable.MakeRoom]
  split; · trivial
  refine loop_ifReturns (fun s => Records t D a._cells a._end.toNat s.2) (by intro k h e ne; simp [Array.getElem?_replicate] at e; exact absurd e.2.symm ne) ?_
  rintro ⟨i, slots⟩ hs
  simp only [AnswerTable.MakeRoom.loop1]
  split
  · split
    case isFalse => trivial
    rename_i inside
    split
    · exact hs
    rename_i ne
    refine loop_ifReturns (fun _ => True) trivial ?_
    rintro ⟨slot, tries⟩ -
    simp only [AnswerTable.MakeRoom.loop1.loop1]
    have done : Records t D a._cells a._end.toNat (slots.setIfInBounds slot.toNat (a._slots.getD i.toNat 0#64)) := hs.set (.inr (s _ _ (getElem?_of_getD inside _) ne))
    split
    · split <;> first | exact done | trivial
    split
    · split
      · first | exact done | (split <;> first | exact done | trivial)
      · trivial
    · trivial
  · exact ⟨⟨rfl, rfl, rfl⟩, hs⟩

theorem remember_answers {t : TreeTable} {D : Giving} (a : AnswerTable) (s : Records t D a._cells a._end.toNat a._slots) (hash made : BitVec 32) (h : Record t D a._cells a._end.toNat made.toNat) :
    (a.Remember hash made).ifReturns fun b => SameAnswers a b ∧ Records t D a._cells a._end.toNat b._slots := by
  simp only [AnswerTable.Remember]
  refine loop_ifReturns (fun _ => True) trivial ?_
  rintro ⟨slot, tries⟩ -
  have done : Records t D a._cells a._end.toNat (a._slots.setIfInBounds slot.toNat ((hash.setWidth 64 <<< 32#32) ||| made.setWidth 64)) := s.set (.inr (by rw [low_of]; exact h))
  simp only [AnswerTable.Remember.loop1]
  split
  · split
    · exact ⟨⟨rfl, rfl, rfl⟩, done⟩
    · trivial
  split
  · split
    · exact ⟨⟨rfl, rfl, rfl⟩, done⟩
    · trivial
  · trivial

theorem Record.keep {t : TreeTable} {D : Giving} {a b : Array (BitVec 32)} {m n p : Nat} (h : Record t D a m p) (le : m ≤ n) (same : ∀ q, q < m → b[q]? = a[q]?) : Record t D b n p := by
  obtain ⟨f, k, vs, w, c, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨f, k, vs, w, c, by rw [same _ (by omega)]; exact h1, by rw [same _ (by omega)]; exact h2, h3, fun j l => by rw [same _ (by omega)]; exact h4 j l, by rw [same _ (by omega)]; exact h5, h6, h7, by omega⟩

theorem learn_loop {t : TreeTable} {D : Giving} {a : AnswerTable} (good : Answers t D a) (room : a._end.toNat ≤ 2 ^ 30) {f value : BitVec 32} {s : Array (BitVec 32)} {start count : BitVec 32} {vs : List Val} {w : Val}
    (l : Listed t s start.toNat vs) (hc : count.toNat = vs.length) (hn : vs.length < 256) (hs : start.toNat + count.toNat < 2 ^ 32) (is : Is t w value) (does : D f.toNat vs w)
    {cells : Array (BitVec 32)} (size : cells.size < 2 ^ 31) (old : ∀ p, p < a._end.toNat → ∀ c, a._cells[p]? = some c → cells[p]? = some c) (c0 : cells[a._end.toNat]? = some f) (c1 : cells[a._end.toNat + 1]? = some count) :
    (loop (fun (x : BitVec 32 × Array (BitVec 32)) => AnswerTable.Learn.loop1 count start s a._end f value a._slots a._count a._recent x.1 x.2) (0#32, cells)).ifReturns fun b => Answers t D b := by
  refine loop_ifReturns (fun (x : BitVec 32 × Array (BitVec 32)) => x.1.toNat ≤ count.toNat ∧ x.2.size < 2 ^ 31 ∧ (∀ p, p < a._end.toNat + 2 → x.2[p]? = cells[p]?) ∧ ∀ j, j < x.1.toNat → x.2[a._end.toNat + 2 + j]? = s[start.toNat + j]? ∧ a._end.toNat + 2 + j < x.2.size) ⟨by simp, size, fun _ _ => rfl, by simp⟩ ?_
  rintro ⟨x, now⟩ ⟨le, size', same, all⟩
  dsimp only at le size' same all ⊢
  simp only [AnswerTable.Learn.loop1]
  split
  · rename_i lt
    obtain ⟨lt, one⟩ := slt_step lt (by omega) (by omega)
    have s1 : (start + x).toNat = start.toNat + x.toNat := by rw [BitVec.toNat_add]; omega
    have p1 : (a._end + 2#32 + x).toNat = a._end.toNat + 2 + x.toNat := by rw [BitVec.toNat_add, add_small _ 2 (by omega) (by decide)]; omega
    rw [s1, p1]
    split
    case isFalse => trivial
    rename_i i1
    split
    case isFalse => trivial
    rename_i i2
    refine ⟨by dsimp only; omega, by simpa using size', fun p h => ?_, fun j h => ?_⟩
    · simp only; rw [Array.getElem?_setIfInBounds_ne (by omega)]; exact same p h
    · dsimp only at h
      simp only [Array.size_setIfInBounds]
      by_cases e : j = x.toNat
      · subst e
        refine ⟨?_, i2⟩
        rw [getElem?_of_getD i1 0#32]; simp [i2]
      · rw [Array.getElem?_setIfInBounds_ne (by omega)]; exact all j (by omega)
  · rename_i ge
    rw [slt_of (by omega) (by omega), decide_eq_true_eq] at ge
    have p1 : (a._end + 2#32 + count).toNat = a._end.toNat + 2 + count.toNat := by rw [BitVec.toNat_add, add_small _ 2 (by omega) (by decide)]; omega
    have p2 : (a._end + count + 3#32).toNat = a._end.toNat + count.toNat + 3 := by rw [BitVec.toNat_add, BitVec.toNat_add]; simp; omega
    rw [p1]
    split
    case isFalse => trivial
    rename_i i1
    generalize hx : now.setIfInBounds (a._end.toNat + 2 + count.toNat) value = last
    have before (p : Nat) (h : p < a._end.toNat + 2 + count.toNat) : last[p]? = now[p]? := by rw [← hx, Array.getElem?_setIfInBounds_ne (by omega)]
    have sz : last.size < 2 ^ 31 := by rw [← hx]; simpa using size'
    have new : Record t D last (a._end + count + 3#32).toNat a._end.toNat := by
      refine ⟨f, count, vs, w, value, ?_, ?_, hc.symm, fun j h => ?_, ?_, is, does, by omega⟩
      · rw [before _ (by omega), same _ (by omega)]; exact c0
      · rw [before _ (by omega), same _ (by omega)]; exact c1
      · rw [before _ (by omega), (all j (by omega)).1]; exact l j h
      · rw [← hx]; simp [i1]
    have rest (k : Nat) (h : BitVec 64) (e : a._slots[k]? = some h) (ne : h ≠ 0#64) : Record t D last (a._end + count + 3#32).toNat (low h).toNat := by
      obtain ⟨f, n, vs, w, c, h1, h2, h3, h4, h5, h6, h7, h8⟩ := good.slots k h e ne
      have go (p : Nat) (c : BitVec 32) (h : p < a._end.toNat) (e : a._cells[p]? = some c) : last[p]? = some c := by rw [before _ (by omega), same _ (by omega)]; exact old p h c e
      exact ⟨f, n, vs, w, c, go _ _ (by omega) h1, go _ _ (by omega) h2, h3, fun j l => (h4 j l).imp fun c ⟨x, y⟩ => ⟨go _ _ (by omega) x, y⟩, go _ _ (by omega) h5, h6, h7, by omega⟩
    simp only [Outcome.bind_ifReturns]
    refine Outcome.ifReturns_mono (any_ifReturns _) fun hash _ => ?_
    refine Outcome.ifReturns_mono (remember_answers { _cells := last, _end := a._end + count + 3#32, _slots := a._slots, _count := a._count + 1#32, _recent := a._recent } rest hash a._end new) fun b ⟨⟨b1, b2, b3⟩, b4⟩ => ?_
    dsimp only at b1 b2 b3 b4
    split
    · simp only [Outcome.bind_ifReturns]
      refine Outcome.ifReturns_mono (makeRoom_answers (t := t) (D := D) b (by rw [b1, b2]; exact b4)) fun d ⟨⟨d1, d2, d3⟩, d4⟩ => ?_
      exact ⟨by rw [d2, b2, p2]; omega, by rw [d1, b1]; exact sz, by rw [d1, d2]; exact d4, by rw [d3, b3]; exact good.recents⟩
    · exact ⟨by rw [b2, p2]; omega, by rw [b1]; exact sz, by rw [b1, b2]; exact b4, by rw [b3]; exact good.recents⟩

theorem learn_ok {t : TreeTable} {D : Giving} {a : AnswerTable} (good : Answers t D a) {f value : BitVec 32} {s : Array (BitVec 32)} {start count : BitVec 32} {vs : List Val} {w : Val}
    (l : Listed t s start.toNat vs) (hc : count.toNat = vs.length) (hn : vs.length < 256) (hs : start.toNat + count.toNat < 2 ^ 32) (is : Is t w value) (does : D f.toNat vs w) :
    (a.Learn f s start count value).ifReturns fun b => Answers t D b := by
  have few := good.few
  have size := good.size
  simp only [AnswerTable.Learn]
  split; · trivial
  rename_i room
  rw [slt_of (by decide) (by omega)] at room
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, decide_eq_true_eq, Nat.not_lt] at room
  have p1 : (a._end + 1#32).toNat = a._end.toNat + 1 := add_small _ 1 (by omega) (by decide)
  have last (cells : Array (BitVec 32)) (size : cells.size < 2 ^ 31) (old : ∀ (p : Nat) (c : BitVec 32), a._cells[p]? = some c → cells[p]? = some c) :
      (if a._end.toNat < cells.size then if (a._end + 1#32).toNat < cells.size then
          loop (fun (x : BitVec 32 × Array (BitVec 32)) => AnswerTable.Learn.loop1 count start s a._end f value a._slots a._count a._recent x.1 x.2) (0#32, (cells.setIfInBounds a._end.toNat f).setIfInBounds (a._end + 1#32).toNat count)
        else .throws .indexOutOfRange else .throws .indexOutOfRange).ifReturns fun b => Answers t D b := by
    rw [p1]
    split
    case isFalse => trivial
    rename_i i0
    split
    case isFalse => trivial
    rename_i i1
    refine learn_loop good room l hc hn hs is does (by simpa using size) (fun p h c e => ?_) ?_ ?_
    · rw [Array.getElem?_setIfInBounds_ne (by omega), Array.getElem?_setIfInBounds_ne (by omega)]; exact old p c e
    · rw [Array.getElem?_setIfInBounds_ne (by omega)]; simp [i0]
    · simp [i1]
  split
  · split; · trivial
    rename_i pos
    split; · trivial
    have all : (BitVec.ofNat 32 a._cells.size).toNat = a._cells.size := toNat_ofNat (by omega)
    rw [slt_zero] at pos
    have twice : (BitVec.ofNat 32 a._cells.size * 2#32).toNat = a._cells.size * 2 := by rw [BitVec.toNat_mul, all]; simp; omega
    simp only [decide_eq_true_eq, Nat.not_le, twice] at pos
    simp only [twice, all, BitVec.toNat_ofNat, Nat.zero_mod]
    exact last _ (by rw [(grown _).1]; exact pos) fun p c e => (grown _).2 p c e
  · exact last _ size fun _ _ h => h

end Loop

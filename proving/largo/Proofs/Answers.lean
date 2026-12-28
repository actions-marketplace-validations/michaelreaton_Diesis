-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import SameValues
open Dotnet
open Compiled.Diesis.Largo (TreeTable AnswerTable)

/-! What is remembered of the functions. -/
namespace Loop
open Machine (Val Prim)

set_option allowUnsafeReducibility true in
attribute [local irreducible] Array.getD

/-- What the functions give. -/
abbrev Giving := Nat → List Val → Val → Prop

/-- From this place on stands what a function has given. -/
def Record (t : TreeTable) (D : Giving) (cells : Array (BitVec 32)) (last p : Nat) : Prop :=
  ∃ f n vs w c, cells[p]? = some f ∧ cells[p + 1]? = some n ∧ vs.length = n.toNat ∧ Listed t cells (p + 2) vs ∧ cells[p + 2 + n.toNat]? = some c ∧ Is t w c ∧ D f.toNat vs w ∧ p + n.toNat + 3 ≤ last

/-- Not a function of the program: the look-ups in lists. -/
def lookedUp : BitVec 32 := 1048576#32

/-- What is said by an entry that is kept for a while. -/
def Fact (t : TreeTable) (D : Giving) (f a b c d : BitVec 32) : Prop :=
  if f = lookedUp then ∃ u v w, Is t u a ∧ Is t v b ∧ Is t w d ∧ Prim.Gives .find [u, v] w
  else ∃ u v x w, Is t u a ∧ Is t v b ∧ Is t x c ∧ Is t w d ∧ D f.toNat [u, v, x] w

def Recents (t : TreeTable) (D : Giving) (recent : Array (BitVec 32)) : Prop :=
  ∀ (k : Nat) (f a b c d : BitVec 32), f.toNat < 2 ^ 31 → recent[k * 5]? = some (f + 1#32) → recent[k * 5 + 1]? = some a → recent[k * 5 + 2]? = some b → recent[k * 5 + 3]? = some c → recent[k * 5 + 4]? = some d → Fact t D f a b c d

def Records (t : TreeTable) (D : Giving) (cells : Array (BitVec 32)) (last : Nat) (slots : Array (BitVec 64)) : Prop :=
  ∀ (k : Nat) (h : BitVec 64), slots[k]? = some h → h ≠ 0#64 → Record t D cells last (low h).toNat

structure Answers (t : TreeTable) (D : Giving) (a : AnswerTable) : Prop where
  few : a._end.toNat ≤ 2 ^ 30 + 300
  size : a._cells.size < 2 ^ 31
  slots : Records t D a._cells a._end.toNat a._slots
  recents : Recents t D a._recent

theorem Listed.more {t u : TreeTable} (g : Grows t u) {a : Array (BitVec 32)} {s : Nat} {vs : List Val} (h : Listed t a s vs) : Listed u a s vs :=
  fun j l => (h j l).imp fun _ ⟨x, y⟩ => ⟨x, g.is y⟩
theorem Fact.more {t u : TreeTable} (g : Grows t u) {D : Giving} {f a b c d : BitVec 32} (h : Fact t D f a b c d) : Fact u D f a b c d := by
  unfold Fact at *
  split at h
  · rename_i e; rw [ite_eq_left e]
    obtain ⟨u, v, w, h1, h2, h3, h4⟩ := h; exact ⟨u, v, w, g.is h1, g.is h2, g.is h3, h4⟩
  · rename_i e; rw [ite_eq_right e]
    obtain ⟨u, v, x, w, h1, h2, h3, h4, h5⟩ := h; exact ⟨u, v, x, w, g.is h1, g.is h2, g.is h3, g.is h4, h5⟩
theorem Answers.more {t u : TreeTable} (g : Grows t u) {D : Giving} {a : AnswerTable} (h : Answers t D a) : Answers u D a := by
  refine ⟨h.few, h.size, fun k x e ne => ?_, fun k f a b c d small e1 e2 e3 e4 e5 => (h.recents k f a b c d small e1 e2 e3 e4 e5).more g⟩
  obtain ⟨f, n, vs, w, c, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h.slots k x e ne
  exact ⟨f, n, vs, w, c, h1, h2, h3, h4.more g, h5, g.is h6, h7, h8⟩

theorem listed_same {t : TreeTable} {a b : Array (BitVec 32)} {s r : Nat} {vs ws : List Val} (h : Listed t a s vs) (g : Listed t b r ws) (len : vs.length = ws.length)
    (same : ∀ j, j < vs.length → ∃ c, a[s + j]? = some c ∧ b[r + j]? = some c) : vs = ws := by
  apply List.ext_getElem len
  intro j l1 l2
  obtain ⟨c, c1, c2⟩ := h j l1
  obtain ⟨d, d1, d2⟩ := g j l2
  obtain ⟨e, e1, e2⟩ := same j l1
  rw [c1] at e1; cases e1
  rw [d1] at e2; cases e2
  exact c2.same d2

/-! ### Looking something up -/

theorem sameArgs_ok (a : AnswerTable) (place : BitVec 32) (s : Array (BitVec 32)) (start count : BitVec 32) (hp : place.toNat < 2 ^ 31 + 2) (hc : count.toNat < 2 ^ 30) (hs : start.toNat + count.toNat < 2 ^ 32) :
    (a.Same place s start count).ifReturns fun r => r = true → ∀ j, j < count.toNat → ∃ c, a._cells[place.toNat + j]? = some c ∧ s[start.toNat + j]? = some c :=
  same_ok { _cells := a._cells, _end := 0#32, _slots := #[], _count := 0#32, _large := #[] } place s start count hp hc hs

/-- No value has this number. -/
def none' : BitVec 32 := 2147483648#32

theorem lookUp_ok {t : TreeTable} {D : Giving} {a : AnswerTable} (good : Answers t D a) (f : BitVec 32) {s : Array (BitVec 32)} {start count : BitVec 32} {vs : List Val} (l : Listed t s start.toNat vs) (hc : count.toNat = vs.length) (small : count.toNat < 2 ^ 30) (hs : start.toNat + count.toNat < 2 ^ 32) :
    (a.Known f s start count).ifReturns fun r => r ≠ none' → ∃ w, Is t w r ∧ D f.toNat vs w := by
  simp only [AnswerTable.Known, Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (any_ifReturns _) fun hash _ => ?_
  refine loop_ifReturns (fun _ => True) trivial ?_
  rintro ⟨tries, slot⟩ -
  simp only [AnswerTable.Known.loop1]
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
  split
  case isFalse => trivial
  rename_i i2
  split
  case isFalse => trivial
  rename_i e2
  have size := good.size
  have record := good.slots _ _ (getElem?_of_getD inside _) ne
  simp only [low] at record
  generalize BitVec.setWidth 32 (a._slots.getD slot.toNat 0#64 &&& 4294967295#64) = p at *
  have p1 : (p + 1#32).toNat = p.toNat + 1 := add_small p 1 (by omega) (by decide)
  have p2 : (p + 2#32).toNat = p.toNat + 2 := add_small p 2 (by omega) (by decide)
  have p3 : (p + 2#32 + count).toNat = p.toNat + 2 + count.toNat := by rw [BitVec.toNat_add, p2]; omega
  simp only [Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (sameArgs_ok a _ s start count (by rw [p2]; omega) small hs) fun r same => ?_
  split
  case isFalse => trivial
  rename_i yes
  rw [p3]
  split
  case isFalse => trivial
  rename_i i3
  intro _
  obtain ⟨f', n, ws, w, c, h1, h2, h3, h4, h5, h6, h7, _⟩ := record
  rw [getD_of h1] at e1
  rw [p1, getD_of h2] at e2
  subst e1 e2
  rw [getD_of h5]
  refine ⟨w, h6, ?_⟩
  rw [listed_same l h4 (by omega) fun j h => ?_]
  · exact h7
  · obtain ⟨c, c1, c2⟩ := same yes j (by omega)
    exact ⟨c, c2, by rw [← p2]; exact c1⟩

end Loop

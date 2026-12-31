-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import TreeTables
open Dotnet
open Compiled.Diesis.Largo (TreeTable ListIndex)

/-!
# The index of a list

`Indexed`: the index has the items of this list, each in the chain that the mark of its key says. The mark depends only on the value of the key. So a key that is not in its chain is not in the list, although the proofs do not say that a value is in the table only once.
-/
namespace Loop
open Machine (Val)

/-! ### The mark of a name -/

/-- The small number inside of trees with one branch, as the machine writes it. -/
def inside : Val → BitVec 32
  | .con _ [a] => inside a
  | .con _ _ => 0#32
  | .num n => if n < 2 ^ 30 then ~~~(BitVec.ofNat 32 n) else 0#32

def mixed (h c : BitVec 32) : BitVec 32 := (((h ^^^ (c * 2654435761#32)) <<< 13#32) ||| ((h ^^^ (c * 2654435761#32)) >>> 19#32)) * 2246822519#32

def textMark (h : BitVec 32) : Val → BitVec 32
  | .con _ [a, b] => textMark (mixed h (inside a)) b
  | v => mixed h (inside v)

def nameMark (h : BitVec 32) : Val → BitVec 32
  | .con _ [a, b] => nameMark (textMark h b) a
  | _ => h ^^^ (h >>> 15#32)

/-! ### Chains -/

structure Entry where
  mark : BitVec 32
  key : BitVec 32
  item : BitVec 32

/-- The entries of a chain from the place `p` on, all of them before the place `m`. -/
inductive Chain (a : Array (BitVec 32)) (m : Nat) : Nat → List Entry → Prop
  | stop : Chain a m 0 []
  | entry {p : Nat} {e : Entry} {next : BitVec 32} {es : List Entry} : p ≠ 0 → p + 4 ≤ m → a[p]? = some e.mark → a[p + 1]? = some e.key → a[p + 2]? = some e.item → a[p + 3]? = some next → Chain a m next.toNat es → Chain a m p (e :: es)

theorem Chain.keep {a b : Array (BitVec 32)} {m n : Nat} (le : m ≤ n) (same : ∀ p, p < m → b[p]? = a[p]?) {p : Nat} {es : List Entry} (h : Chain a m p es) : Chain b n p es := by
  induction h with
  | stop => exact .stop
  | entry h0 h1 h2 h3 h4 h5 _ ih => exact .entry h0 (by omega) (by rw [same _ (by omega)]; exact h2) (by rw [same _ (by omega)]; exact h3) (by rw [same _ (by omega)]; exact h4) (by rw [same _ (by omega)]; exact h5) ih

/-- The number of the chain for a mark. -/
def chainOf (mark : BitVec 32) : Nat := (mark &&& 1048575#32).toNat

structure Chains (x : ListIndex) (es : List Entry) : Prop where
  ends : x._end.toNat ≤ x._entries.size
  start : 0 < x._end.toNat
  size : x._entries.size < 2 ^ 31
  chains : ∀ (c : Nat) (p : BitVec 32), x._newest[c]? = some p → Chain x._entries x._end.toNat p.toNat (es.filter fun e => chainOf e.mark = c)

/-- An entry for this item of the list. -/
structure Stands (t : TreeTable) (item : Val) (e : Entry) : Prop where
  is : Is t item e.item
  key : Is t item.key e.key
  mark : e.mark = nameMark 0#32 item.key

/-- These are the entries for this list. -/
inductive Holds (t : TreeTable) : Val → List Entry → Prop
  | nil : Holds t (.con 0 []) []
  | cons {item rest : Val} {e : Entry} {es : List Entry} : Stands t item e → Holds t rest es → Holds t (.con 1 [item, rest]) (e :: es)

/-- `i` is the list with the index, or there is none yet. -/
def Indexed (t : TreeTable) (i : BitVec 32) (x : ListIndex) : Prop :=
  ∃ l es, (i = 2147483648#32 ∧ es = [] ∨ Is t l i) ∧ Holds t l es ∧ Chains x es

theorem Stands.more {t u : TreeTable} (g : Grows t u) {item : Val} {e : Entry} (h : Stands t item e) : Stands u item e := ⟨g.is h.is, g.is h.key, h.mark⟩
theorem Holds.more {t u : TreeTable} (g : Grows t u) {l : Val} {es : List Entry} (h : Holds t l es) : Holds u l es := by
  induction h with
  | nil => exact .nil
  | cons a _ ih => exact .cons (a.more g) ih
theorem Indexed.more {t u : TreeTable} (g : Grows t u) {i : BitVec 32} {x : ListIndex} (h : Indexed t i x) : Indexed u i x := by
  obtain ⟨l, es, a, b, c⟩ := h
  exact ⟨l, es, a.imp id g.is, b.more g, c⟩

/-- A new index has nothing. -/
theorem new_index : ListIndex.new.ifReturns fun x => ∀ t, Indexed t 2147483648#32 x := by
  refine fun t => ⟨.con 0 [], [], .inl ⟨rfl, rfl⟩, .nil, by simp, by simp, by simp, fun c p e => ?_⟩
  rw [Array.getElem?_replicate] at e
  split at e
  · cases e; exact .stop
  · cases e
end Loop

-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import LearntAnswers
import RecentAnswers
import IndexedLists
import Compiled
import Bytecode
open Dotnet
open Compiled.Diesis.Largo (TreeTable AnswerTable Runner)

/-!
What is true of the loop between two instructions: `State`.

The program is `C`, its constants are `K`, and `D` says what its functions give. `D` can be anything that agrees with the program: `Fixed.program`.
-/
namespace Loop
open Machine (Val Prim Opd Opds Rest)

set_option allowUnsafeReducibility true in
attribute [local irreducible] Array.getD

/-- What never changes while the loop runs. -/
structure Fixed (C : Nat → Option Nat) (K : List Val) (D : Giving) (r : Runner) : Prop where
  code : ∀ (q : Nat) (c : BitVec 32), r._code[q]? = some c → C q = some c.toNat
  codeSize : r._code.size < 2 ^ 31
  program : ∀ (f : Nat) (s n : BitVec 32), r._starts[f]? = some s → r._counts[f]? = some n → ∀ vs w, vs.length = n.toNat → Rest C K D s.toNat vs w → D f vs w
  counts : ∀ (f : Nat) (n : BitVec 32), r._counts[f]? = some n → n.toNat < 256
  functions : r._counts.size ≤ 2 ^ 20

/-- The tables and the stack are in order. -/
structure Tables (T0 : TreeTable) (K : List Val) (D : Giving) (r : Runner) : Prop where
  constants : ∀ (k : Nat) (c : BitVec 32), r._constants[k]? = some c → ∃ v, K[k]? = some v ∧ Is r._trees v c
  trees : Good r._trees
  /-- What there was at the beginning is still there. -/
  old : Grows T0 r._trees
  answers : Answers r._trees D r._answers
  stack : r._stack.size ≤ 2 ^ 29
  index : Indexed r._trees r._indexed r._index

/-- The frames below the place `fr`. What comes back to them has to satisfy `W`. -/
inductive Below (C : Nat → Option Nat) (K : List Val) (D : Giving) (W0 : Val → Prop) (t : TreeTable) (s counts : Array (BitVec 32)) : Nat → (Val → Prop) → Prop
  | bottom : Below C K D W0 t s counts 4 W0
  | call {fr g n at' old : BitVec 32} {top : Nat} {l : List Val} {W : Val → Prop} :
      4 ≤ fr.toNat → s[fr.toNat - 1]? = some g → counts[g.toNat]? = some n → n.toNat ≤ l.length → top = fr.toNat + l.length → Listed t s fr.toNat l →
      s[top]? = some at' → s[top + 1]? = some old → old = fr → Below C K D W0 t s counts fr.toNat W → (∀ w, D g.toNat (l.take n.toNat) w → W w) →
      Below C K D W0 t s counts (top + 3) (fun w => ∀ u, Rest C K D at'.toNat (l ++ [w]) u → D g.toNat (l.take n.toNat) u)

/-- A frame in which the loop is at work. -/
structure Active (C : Nat → Option Nat) (K : List Val) (D : Giving) (W0 : Val → Prop) (r : Runner) (g n : BitVec 32) (l : List Val) (W : Val → Prop) : Prop where
  bottom : 4 ≤ r._frame.toNat
  function : r._stack[r._frame.toNat - 1]? = some g
  count : r._counts[g.toNat]? = some n
  enough : n.toNat ≤ l.length
  top : r._top.toNat = r._frame.toNat + l.length
  values : Listed r._trees r._stack r._frame.toNat l
  below : Below C K D W0 r._trees r._stack r._counts r._frame.toNat W
  gives : ∀ w, D g.toNat (l.take n.toNat) w → W w

structure State (T0 : TreeTable) (C : Nat → Option Nat) (K : List Val) (D : Giving) (W0 : Val → Prop) (r : Runner) : Prop where
  fixed : Fixed C K D r
  tables : Tables T0 K D r
  run : (r._frame = 0#32 ∧ ∃ w, Is r._trees w r._result ∧ W0 w) ∨ ∃ g n l W, Active C K D W0 r g n l W ∧ ∀ w, Rest C K D r._at.toNat l w → D g.toNat (l.take n.toNat) w

variable {T0 : TreeTable} {C : Nat → Option Nat} {K : List Val} {D : Giving} {W0 : Val → Prop}

theorem Listed.keep {t : TreeTable} {a b : Array (BitVec 32)} {s m : Nat} {vs : List Val} (h : Listed t a s vs) (l : s + vs.length ≤ m) (same : ∀ p, p < m → b[p]? = a[p]?) : Listed t b s vs :=
  fun j k => by rw [same _ (by omega)]; exact h j k

theorem Below.more {t u : TreeTable} {a b counts : Array (BitVec 32)} (g : Grows t u) {fr : Nat} {W : Val → Prop} (h : Below C K D W0 t a counts fr W) (same : ∀ p, p < fr - 1 → b[p]? = a[p]?) : Below C K D W0 u b counts fr W := by
  induction h with
  | bottom => exact .bottom
  | @call fr g' n at' old top l W h1 h2 h3 h4 h5 h6 h7 h8 h9 _ h11 ih =>
    subst h5
    exact .call h1 (by rw [same _ (by omega)]; exact h2) h3 h4 rfl ((h6.keep (Nat.le_refl _) fun p l => same p (by omega)).more g) (by rw [same _ (by omega)]; exact h7) (by rw [same _ (by omega)]; exact h8) h9 (ih fun p l => same p (by omega)) h11

theorem Fixed.of_same {r u : Runner} (h : Fixed C K D r) (a : u._code = r._code) (b : u._starts = r._starts) (c : u._counts = r._counts) : Fixed C K D u :=
  ⟨by rw [a]; exact h.code, by rw [a]; exact h.codeSize, by rw [b, c]; exact h.program, by rw [c]; exact h.counts, by rw [c]; exact h.functions⟩

/-- Reading the program. -/
theorem Fixed.read {r : Runner} (h : Fixed C K D r) {p : BitVec 32} (l : p.toNat < r._code.size) : C p.toNat = some (r._code.getD p.toNat 0#32).toNat := h.code _ _ (getElem?_of_getD l _)

/-! ### Reading a value -/

theorem opd_const {l : List Val} {x : Nat} {v : Val} (h : 2 ^ 31 ≤ x) (e : K[2 ^ 32 - 1 - x]? = some v) : Opd K l x v := by unfold Opd; rw [ite_eq_right (by omega)]; exact e
theorem opd_place {l : List Val} {x : Nat} {v : Val} (h : x < 2 ^ 31) (e : l[x]? = some v) : Opd K l x v := by unfold Opd; rw [ite_eq_left h]; exact e

theorem getValue_ok {r : Runner} (tables : Tables T0 K D r) {l : List Val} (top : r._top.toNat = r._frame.toNat + l.length) (small : r._top.toNat < 2 ^ 31) (values : Listed r._trees r._stack r._frame.toNat l) (x : BitVec 32) :
    (r.GetValue x).ifReturns fun c => ∃ v, Opd K l x.toNat v ∧ Is r._trees v c := by
  simp only [Runner.GetValue]
  split
  · rename_i neg
    rw [slt_zero, decide_eq_true_eq] at neg
    split
    case isFalse => trivial
    rename_i i
    obtain ⟨v, e, is⟩ := tables.constants _ _ (getElem?_of_getD i 0#32)
    refine ⟨v, opd_const neg ?_, is⟩
    rw [BitVec.toNat_not] at e; exact e
  · rename_i pos
    rw [slt_zero, decide_eq_true_eq] at pos
    have p1 : (r._frame + x).toNat = r._frame.toNat + x.toNat := by rw [BitVec.toNat_add]; omega
    split
    case isFalse => trivial
    rename_i lt
    split
    case isFalse => trivial
    rename_i i
    have := tables.stack
    rw [slt_of (by omega) small, decide_eq_true_eq, p1] at lt
    obtain ⟨c, e, is⟩ := values x.toNat (by omega)
    rw [p1, getD_of e]
    exact ⟨_, opd_place (by omega) (List.getElem?_eq_getElem (by omega)), is⟩

/-! ### Collecting values -/

theorem opds_of {l : List Val} : ∀ {vs : List Val} {q : Nat}, (∀ j (h : j < vs.length), ∃ x, C (q + j) = some x ∧ Opd K l x vs[j]) → Opds C K l q vs.length vs
  | [], _, _ => .nil
  | v :: vs, q, h => by
    obtain ⟨x, a, b⟩ := h 0 (by simp)
    exact .cons a b (opds_of fun j k => by
      obtain ⟨y, c, d⟩ := h (j + 1) (by simp; omega)
      exact ⟨y, by rw [← c]; congr 1; omega, d⟩)

theorem collect_ok {r : Runner} (fixed : Fixed C K D r) (tables : Tables T0 K D r) {l : List Val} (top : r._top.toNat = r._frame.toNat + l.length) (small : r._top.toNat < 2 ^ 31) (values : Listed r._trees r._stack r._frame.toNat l)
    {places count to : BitVec 32} (hp : places.toNat < 2 ^ 31) (ht : to.toNat < 2 ^ 31) (after : r._top.toNat ≤ to.toNat) :
    (r.Collect places count to).ifReturns fun u => ∃ s, u = { r with _stack := s } ∧ s.size = r._stack.size ∧ (∀ p, p < to.toNat → s[p]? = r._stack[p]?) ∧
      (count.toNat < 2 ^ 31 → ∃ vs, vs.length = count.toNat ∧ Opds C K l places.toNat vs.length vs ∧ Listed r._trees s to.toNat vs) := by
  simp only [Runner.Collect]
  refine loop_ifReturns (fun (x : BitVec 32 × Array (BitVec 32)) => x.2.size = r._stack.size ∧ (∀ p, p < to.toNat → x.2[p]? = r._stack[p]?) ∧ x.1.toNat < 2 ^ 31 ∧ (count.toNat < 2 ^ 31 → x.1.toNat ≤ count.toNat) ∧
    ∃ vs, vs.length = x.1.toNat ∧ (∀ j (h : j < vs.length), ∃ x, C (places.toNat + j) = some x ∧ Opd K l x vs[j]) ∧ Listed r._trees x.2 to.toNat vs) ⟨rfl, fun _ _ => rfl, by simp, by simp, [], rfl, by simp, by intro j h; simp at h⟩ ?_
  rintro ⟨x, s⟩ ⟨size, same, few, le, vs, len, opds, listed⟩
  dsimp only at size same few le len listed ⊢
  simp only [Runner.Collect.loop1]
  split
  · rename_i lt
    have p1 : (places + x).toNat = places.toNat + x.toNat := by rw [BitVec.toNat_add]; omega
    have p2 : (to + x).toNat = to.toNat + x.toNat := by rw [BitVec.toNat_add]; omega
    have inc : (x + 1#32).toNat = x.toNat + 1 := add_small x 1 few (by decide)
    split
    case isFalse => trivial
    rename_i i1
    simp only [Outcome.bind_ifReturns]
    refine Outcome.ifReturns_mono (getValue_ok (r := { r with _stack := s }) (K := K) (D := D) ⟨tables.constants, tables.trees, tables.old, tables.answers, by dsimp only; rw [size]; exact tables.stack, tables.index⟩ top small (values.keep (m := to.toNat) (by omega) same) _) ?_
    rintro c ⟨v, o, is⟩
    split
    case isFalse => trivial
    rename_i i2
    have bound : count.toNat < 2 ^ 31 → x.toNat < count.toNat := fun h => by rw [slt_of few h, decide_eq_true_eq] at lt; exact lt
    have := tables.stack
    refine ⟨by simpa using size, fun p h => ?_, by dsimp only; omega, fun h => by have := bound h; dsimp only; omega, vs ++ [v], by simp [inc, len], fun j h => ?_, fun j h => ?_⟩
    · dsimp only; rw [Array.getElem?_setIfInBounds_ne (by omega)]; exact same p h
    · by_cases e : j < vs.length
      · rw [List.getElem_append_left e]; exact opds j e
      · have : j = x.toNat := by simp at h; omega
        subst this
        refine ⟨_, by rw [← p1]; exact fixed.read i1, ?_⟩
        rw [List.getElem_append_right (by omega)]; simpa using o
    · dsimp only
      by_cases e : j < vs.length
      · rw [List.getElem_append_left e, Array.getElem?_setIfInBounds_ne (by omega)]; exact listed j e
      · have : j = x.toNat := by simp at h; omega
        subst this
        refine ⟨c, by rw [p2]; rw [p2] at i2; simp [i2], ?_⟩
        rw [List.getElem_append_right (by omega)]; simpa using is
  · rename_i ge
    refine ⟨s, rfl, size, same, fun h => ⟨vs, ?_, opds_of opds, listed⟩⟩
    rw [slt_of few h, decide_eq_true_eq] at ge
    have := le h; omega
end Loop

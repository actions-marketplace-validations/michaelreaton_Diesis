-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import StepsInFrame
open Dotnet
open Compiled.Diesis.Largo (TreeTable AnswerTable Runner)

/-! Calls, returns, and what is remembered. -/
namespace Loop
open Machine (Val Prim Opd Opds Rest)

set_option allowUnsafeReducibility true in
attribute [local irreducible] Array.getD

variable {T0 : TreeTable} {C : Nat → Option Nat} {K : List Val} {D : Giving} {W0 : Val → Prop} {r : Runner}

/-! ### What is known already -/

theorem know_large (fixed : Fixed C K D r) {f start count : BitVec 32} (h : 256 ≤ count.toNat) {claim : BitVec 32 → Prop} : (r.Know f start count).ifReturns claim := by
  simp only [Runner.Know]
  split
  case isFalse => trivial
  rename_i i
  split
  case isFalse => trivial
  rename_i e
  have := fixed.counts _ _ (getElem?_of_getD i 0#32)
  rw [← e] at this; omega

theorem know_ok (fixed : Fixed C K D r) (answers : Answers r._trees D r._answers) {f start count : BitVec 32} {vs : List Val} (l : Listed r._trees r._stack start.toNat vs) (hc : count.toNat = vs.length) (hn : vs.length < 256) (hs : start.toNat < 2 ^ 31) :
    (r.Know f start count).ifReturns fun c => r._counts[f.toNat]? = some count ∧ (c ≠ none' → ∃ w, Is r._trees w c ∧ D f.toNat vs w) := by
  simp only [Runner.Know]
  split
  case isFalse => trivial
  rename_i i
  split
  case isFalse => trivial
  rename_i e
  have same : r._counts[f.toNat]? = some count := by rw [e]; exact getElem?_of_getD i 0#32
  split
  case isFalse => trivial
  split
  · exact ⟨same, fun h => absurd rfl h⟩
  split
  · exact Outcome.ifReturns_mono (lookUp_ok answers f l hc (by omega) (by omega)) fun c h => ⟨same, h⟩
  split
  case isFalse => trivial
  rename_i three
  have len : vs.length = 3 := by rw [← hc, three]; rfl
  split
  case isFalse => trivial
  split
  case isFalse => trivial
  split
  case isFalse => trivial
  have few := fixed.functions
  match vs, len, l with
  | [u, v, x], _, l =>
    obtain ⟨a, a1, a2⟩ := l 0 (by simp)
    obtain ⟨b, b1, b2⟩ := l 1 (by simp)
    obtain ⟨d, d1, d2⟩ := l 2 (by simp)
    simp only [Nat.add_zero] at a1
    rw [add_small _ 1 hs (by decide), add_small _ 2 hs (by decide), getD_of a1, getD_of b1, getD_of d1]
    refine Outcome.ifReturns_mono (recent_ok answers (by omega) a b d) fun c h => ⟨same, fun ne => ?_⟩
    have fact := h ne
    unfold Fact at fact
    have other : f ≠ lookedUp := by intro h; subst h; simp only [lookedUp, BitVec.toNat_ofNat] at i; omega
    rw [ite_eq_right other] at fact
    obtain ⟨u', v', x', w, h1, h2, h3, h4, h5⟩ := fact
    have e1 := At.same a2 h1; have e2 := At.same b2 h2; have e3 := At.same d2 h3
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at e1 e2 e3
    subst e1 e2 e3
    exact ⟨w, h4, h5⟩

theorem learn_answer (fixed : Fixed C K D r) (tables : Tables T0 K D r) {g n : BitVec 32} {l : List Val} {W : Val → Prop} (h : Active C K D W0 r g n l W) {w : Val} {c : BitVec 32} (is : Is r._trees w c) (does : D g.toNat (l.take n.toNat) w) :
    (r.Learn c).ifReturns fun u => ∃ a, u = { r with _answers := a } ∧ Answers r._trees D a := by
  have small := h.small tables
  have t := h.top
  have b := h.bottom
  have en := h.enough
  have nn := fixed.counts _ _ h.count
  have f1 : (r._frame - 1#32).toNat = r._frame.toNat - 1 := by rw [BitVec.toNat_sub]; simp; omega
  have args : Listed r._trees r._stack r._frame.toNat (l.take n.toNat) := fun j k => by
    rw [List.getElem_take]; exact h.values j (by simp at k; omega)
  have len : (l.take n.toNat).length = n.toNat := by simp; omega
  have few := fixed.functions
  have gi := (Array.getElem?_eq_some_iff.mp h.count).1
  simp only [Runner.Learn]
  rw [f1, getD_of h.function, getD_of h.count]
  split
  case isFalse => trivial
  split
  case isFalse => trivial
  split
  · split
    case isFalse => trivial
    simp only [Outcome.bind_ifReturns]
    exact Outcome.ifReturns_mono (learn_ok tables.answers args len.symm (by omega) (by omega) is does) fun a h => ⟨a, rfl, h⟩
  split
  · split
    case isFalse => trivial
    split
    case isFalse => exact ⟨r._answers, rfl, tables.answers⟩
    rename_i three
    split
    case isFalse => trivial
    split
    case isFalse => trivial
    split
    case isFalse => trivial
    simp only [Outcome.bind_ifReturns]
    refine Outcome.ifReturns_mono (learnRecent_ok tables.answers ?_) fun a h => ⟨a, rfl, h⟩
    rw [three] at len does args
    generalize List.take (3#32).toNat l = vs at len does args
    match vs, len, args, does with
    | [u, v, x], _, args, does =>
      obtain ⟨a, a1, a2⟩ := args 0 (by simp)
      obtain ⟨b, b1, b2⟩ := args 1 (by simp)
      obtain ⟨d, d1, d2⟩ := args 2 (by simp)
      simp only [Nat.add_zero] at a1
      rw [add_small _ 1 (by omega) (by decide), add_small _ 2 (by omega) (by decide), getD_of a1, getD_of b1, getD_of d1]
      have other : g ≠ lookedUp := by intro h; subst h; simp only [lookedUp, BitVec.toNat_ofNat] at gi; omega
      unfold Fact
      rw [ite_eq_right other]
      exact ⟨u, v, x, w, a2, b2, d2, is, does⟩
  · exact ⟨r._answers, rfl, tables.answers⟩
end Loop

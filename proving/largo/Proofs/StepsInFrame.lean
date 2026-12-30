-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Frames
open Dotnet
open Compiled.Diesis.Largo (TreeTable AnswerTable Runner)

/-! The instructions that stay in the frame: making and opening trees, and joining two ways. -/
namespace Loop
open Machine (Val Prim Opd Opds Rest)

set_option allowUnsafeReducibility true in
attribute [local irreducible] Array.getD

variable {T0 : TreeTable} {C : Nat → Option Nat} {K : List Val} {D : Giving} {W0 : Val → Prop}

theorem Active.top_le {r : Runner} {g n : BitVec 32} {l : List Val} {W : Val → Prop} (h : Active C K D W0 r g n l W) : r._top.toNat ≤ r._stack.size := by
  rw [h.top]
  cases e : l.length with
  | zero => have := (Array.getElem?_eq_some_iff.mp h.function).1; have := h.bottom; omega
  | succ k =>
    obtain ⟨c, a, _⟩ := h.values k (by omega)
    have := (Array.getElem?_eq_some_iff.mp a).1; omega

theorem Active.small {r : Runner} {g n : BitVec 32} {l : List Val} {W : Val → Prop} (h : Active C K D W0 r g n l W) (t : Tables T0 K D r) : r._top.toNat ≤ 2 ^ 29 := Nat.le_trans h.top_le t.stack

/-- The loop goes on in the same frame. -/
theorem go_on {r u : Runner} (fixed : Fixed C K D r) (tables : Tables T0 K D u) {g n : BitVec 32} {l l' : List Val} {W : Val → Prop} (h : Active C K D W0 r g n l W)
    (rest : ∀ w, Rest C K D r._at.toNat l w → D g.toNat (l.take n.toNat) w)
    (code : u._code = r._code) (starts : u._starts = r._starts) (counts : u._counts = r._counts) (frame : u._frame = r._frame) (grows : Grows r._trees u._trees)
    (same : ∀ p, p < r._frame.toNat → u._stack[p]? = r._stack[p]?) (top : u._top.toNat = r._frame.toNat + l'.length) (values : Listed u._trees u._stack r._frame.toNat l')
    (take : l'.take n.toNat = l.take n.toNat) (enough : n.toNat ≤ l'.length) (step : ∀ w, Rest C K D u._at.toNat l' w → Rest C K D r._at.toNat l w) : State T0 C K D W0 u := by
  have := h.bottom
  refine ⟨fixed.of_same code starts counts, tables, .inr ⟨g, n, l', W, ⟨by rw [frame]; exact h.bottom, by rw [frame, same _ (by omega)]; exact h.function, by rw [counts]; exact h.count, enough, by rw [frame]; exact top, by rw [frame]; exact values, ?_, by rw [take]; exact h.gives⟩, fun w a => by rw [take]; exact rest w (step w a)⟩⟩
  rw [frame, counts]
  exact h.below.more grows fun p l => same p (by omega)

theorem Listed.push {t : TreeTable} {a b : Array (BitVec 32)} {s : Nat} {l : List Val} (h : Listed t a s l) {v : Val} {c : BitVec 32} (same : ∀ p, p < s + l.length → b[p]? = a[p]?) (e : b[s + l.length]? = some c) (is : Is t v c) : Listed t b s (l ++ [v]) := by
  intro j k
  by_cases i : j < l.length
  · rw [List.getElem_append_left i, same _ (by omega)]; exact h j i
  · have : j = l.length := by simp at k; omega
    subst this
    exact ⟨c, e, by simpa using is⟩

theorem Listed.append {t : TreeTable} {a b : Array (BitVec 32)} {s : Nat} {l vs : List Val} (h : Listed t a s l) (same : ∀ p, p < s + l.length → b[p]? = a[p]?) (g : Listed t b (s + l.length) vs) : Listed t b s (l ++ vs) := by
  intro j k
  by_cases i : j < l.length
  · rw [List.getElem_append_left i, same _ (by omega)]; exact h j i
  · obtain ⟨c, c1, c2⟩ := g (j - l.length) (by simp at k; omega)
    exact ⟨c, by rw [← c1]; congr 1; omega, by rw [List.getElem_append_right (by omega)]; exact c2⟩

theorem take_append {l vs : List Val} {n : Nat} (h : n ≤ l.length) : (l ++ vs).take n = l.take n := by rw [List.take_append_of_le_length h]

/-- One more value is put on the frame, and the loop goes on at another place. -/
theorem push_ok {r r0 : Runner} (fixed : Fixed C K D r0) (tables : Tables T0 K D r) {g n : BitVec 32} {l : List Val} {W : Val → Prop} (h : Active C K D W0 r0 g n l W)
    (rest : ∀ w, Rest C K D r0._at.toNat l w → D g.toNat (l.take n.toNat) w)
    (code : r._code = r0._code) (starts : r._starts = r0._starts) (counts : r._counts = r0._counts) (frame : r._frame = r0._frame) (top : r._top = r0._top) (grows : Grows r0._trees r._trees)
    (same : ∀ p, p < r0._top.toNat → r._stack[p]? = r0._stack[p]?) {v : Val} {c : BitVec 32} (is : Is r._trees v c) {to : BitVec 32} (step : ∀ w, Rest C K D to.toNat (l ++ [v]) w → Rest C K D r0._at.toNat l w) :
    (r.Push c).ifReturns fun u => State T0 C K D W0 { u with _at := to } := by
  simp only [Runner.Push]
  split
  case isFalse => trivial
  rename_i i
  have st := tables.stack
  have t := h.top
  have b := h.bottom
  have old : Listed r._trees r._stack r0._frame.toNat l := (h.values.keep (Nat.le_refl _) fun p k => same p (by omega)).more grows
  rw [top] at i ⊢
  refine go_on fixed ⟨tables.constants, tables.trees, tables.old, tables.answers, by simpa using st, tables.index⟩ h rest code starts counts frame grows (l' := l ++ [v]) ?_ ?_ ?_ (take_append h.enough) (by have := h.enough; simp; omega) step
  · intro p k; dsimp only; rw [Array.getElem?_setIfInBounds_ne (by omega)]; exact same p (by omega)
  · dsimp only; rw [add_small _ 1 (by omega) (by decide)]; simp; omega
  · refine old.push (a := r._stack) (c := c) (fun p k => ?_) ?_ is
    · dsimp only; rw [Array.getElem?_setIfInBounds_ne (by omega)]
    · dsimp only; rw [← t]; simp [i]

theorem tree_large {t : TreeTable} {tag start count : BitVec 32} {a : Array (BitVec 32)} (h : 256 ≤ count.toNat) {claim : BitVec 32 × TreeTable → Prop} : (t.Tree tag a start count).ifReturns claim := by
  have : count.ult 256#32 = false := by simp [BitVec.ult]; omega
  unfold TreeTable.Tree
  rw [this, Bool.and_false]
  exact trivial

variable {r : Runner}

theorem make_ok (s : State T0 C K D W0 r) {g n : BitVec 32} {l : List Val} {W : Val → Prop} (h : Active C K D W0 r g n l W) (rest : ∀ w, Rest C K D r._at.toNat l w → D g.toNat (l.take n.toNat) w)
    (inside : r._at.toNat < r._code.size) (op : C r._at.toNat = some 0) : (r.Make r._at).ifReturns (State T0 C K D W0) := by
  have cs := s.fixed.codeSize
  have small := h.small s.tables
  simp only [Runner.Make]
  split
  case isFalse => trivial
  rename_i i1
  split
  case isFalse => trivial
  rename_i i2
  have c1 := s.fixed.read i1
  have c2 := s.fixed.read i2
  have p1 := add_small r._at 1 (by omega) (by decide)
  have p2 := add_small r._at 2 (by omega) (by decide)
  have p3 := add_small r._at 3 (by omega) (by decide)
  rw [p1] at c1
  rw [p2] at c2 i2
  rw [p1, p2]
  generalize r._code.getD (r._at.toNat + 1) 0#32 = tag at *
  generalize r._code.getD (r._at.toNat + 2) 0#32 = count at *
  simp only [Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (collect_ok s.fixed s.tables h.top (by omega) h.values (by omega) (by omega) (Nat.le_refl _)) ?_
  rintro _ ⟨a, rfl, size, same, listed⟩
  dsimp only
  by_cases few : 256 ≤ count.toNat
  · exact tree_large few
  obtain ⟨vs, len, opds, listed⟩ := listed (by omega)
  refine Outcome.ifReturns_mono (tree_ok s.tables.trees (tag := tag) listed len.symm (by omega)) ?_
  rintro ⟨c, t⟩ ⟨_, _, made⟩
  have p4 : (r._at + 3#32 + count).toNat = r._at.toNat + 3 + vs.length := by rw [BitVec.toNat_add, p3]; omega
  rw [p3] at opds
  refine push_ok (r := { r with _stack := a, _trees := t }) s.fixed ⟨fun k c e => ?_, made.good, s.tables.old.trans made.grows, s.tables.answers.more made.grows, by dsimp only; rw [size]; exact s.tables.stack, s.tables.index.more made.grows⟩ h rest rfl rfl rfl rfl rfl made.grows same made.is fun w a => ?_
  · obtain ⟨v, a, b⟩ := s.tables.constants k c e; exact ⟨v, a, made.grows.is b⟩
  · rw [p4] at a; exact .make op c1 (by rw [len]; exact c2) opds a

theorem join_ok (s : State T0 C K D W0 r) {g n : BitVec 32} {l : List Val} {W : Val → Prop} (h : Active C K D W0 r g n l W) (rest : ∀ w, Rest C K D r._at.toNat l w → D g.toNat (l.take n.toNat) w)
    (inside : r._at.toNat < r._code.size) (op : C r._at.toNat = some 9) : (r.Join r._at).ifReturns (State T0 C K D W0) := by
  have cs := s.fixed.codeSize
  have small := h.small s.tables
  have b := h.bottom
  have t := h.top
  have st := s.tables.stack
  have p1 := add_small r._at 1 (by omega) (by decide)
  have p2 := add_small r._at 2 (by omega) (by decide)
  have p3 := add_small r._at 3 (by omega) (by decide)
  have f1 : (r._frame - 1#32).toNat = r._frame.toNat - 1 := by rw [BitVec.toNat_sub]; simp; omega
  simp only [Runner.Join]
  rw [f1, getD_of h.function, getD_of h.count]
  split
  case isFalse => trivial
  rename_i i1
  have c1 := s.fixed.read i1
  split
  case isFalse => trivial
  split
  case isFalse => trivial
  split; · trivial
  rename_i fits
  split
  case isFalse => trivial
  rename_i i2
  have c2 := s.fixed.read i2
  rw [p1] at c1; rw [p2] at c2
  rw [p1] at fits ⊢; rw [p2]
  generalize r._code.getD (r._at.toNat + 1) 0#32 = place at *
  generalize r._code.getD (r._at.toNat + 2) 0#32 = x at *
  simp only [Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (getValue_ok s.tables h.top (by omega) h.values x) ?_
  rintro c ⟨v, o, is⟩
  split
  case isFalse => trivial
  rename_i i0
  split
  case isFalse => trivial
  rename_i i3
  have c3 := s.fixed.read i3
  rw [p3] at c3 ⊢
  have nn := s.fixed.counts _ _ h.count
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at fits
  obtain ⟨f2, f3⟩ := fits
  rw [slt_of (by omega) (by omega), decide_eq_false_iff_not] at f3
  have ps : place.toNat < 2 ^ 31 := by
    -- a place below zero is less than the number of values
    refine Decidable.byContradiction fun no => ?_
    have : place.slt n = true := by
      rw [BitVec.slt_iff_toInt_lt, BitVec.toInt_eq_toNat_of_lt (x := n) (by omega), BitVec.toInt_eq_toNat_cond]; split <;> omega
    rw [this] at f2; cases f2
  rw [slt_of ps (by omega), decide_eq_false_iff_not] at f2
  have p4 : (r._frame + place).toNat = r._frame.toNat + place.toNat := by rw [BitVec.toNat_add]; omega
  rw [p4] at f3 i0
  refine go_on (l' := l.take place.toNat ++ [v]) s.fixed ⟨s.tables.constants, s.tables.trees, s.tables.old, s.tables.answers, by simpa using st, s.tables.index⟩ h rest rfl rfl rfl rfl (.refl _) ?_ ?_ ?_ ?_ ?_ fun w a => ?_
  · intro p k; dsimp only; rw [p4, Array.getElem?_setIfInBounds_ne (by omega)]
  · dsimp only; rw [add_small _ 1 (by omega) (by decide), p4]; simp; omega
  · have : Listed r._trees r._stack r._frame.toNat (l.take place.toNat) := fun j k => by
      rw [List.getElem_take]; exact h.values j (by simp at k; omega)
    refine this.push (a := r._stack) (c := c) (fun p k => ?_) ?_ is
    · dsimp only; rw [p4, Array.getElem?_setIfInBounds_ne (by simp at k; omega)]
    · dsimp only
      have : (l.take place.toNat).length = place.toNat := by simp; omega
      rw [this, p4]; simp [i0]
  · rw [take_append (by simp; omega), List.take_take]; congr 1; omega
  · simp; omega
  · exact .join op c1 c2 c3 o a

/-! ### Opening a tree -/

theorem open_ok {vs : List Val} {value count : BitVec 32} (small : r._top.toNat < 2 ^ 31) (place : value.toNat < 2 ^ 31) (parts : Listed r._trees r._trees._cells (value.toNat + 2) vs) (hc : count.toNat = vs.length) (hn : vs.length < 256) (st : r._stack.size < 2 ^ 31) :
    (r.Open value count).ifReturns fun u => ∃ a, u = { r with _stack := a } ∧ a.size = r._stack.size ∧ (∀ p, p < r._top.toNat → a[p]? = r._stack[p]?) ∧ Listed r._trees a r._top.toNat vs := by
  simp only [Runner.Open]
  refine loop_ifReturns (fun (x : BitVec 32 × Array (BitVec 32)) => x.2.size = r._stack.size ∧ (∀ p, p < r._top.toNat → x.2[p]? = r._stack[p]?) ∧ x.1.toNat ≤ vs.length ∧ ∀ j (h : j < x.1.toNat) (l : j < vs.length), ∃ c, x.2[r._top.toNat + j]? = some c ∧ Is r._trees vs[j] c) ⟨rfl, fun _ _ => rfl, by simp, by simp⟩ ?_
  rintro ⟨x, a⟩ ⟨size, same, le, listed⟩
  dsimp only at size same le listed ⊢
  simp only [Runner.Open.loop1]
  split
  · rename_i lt
    obtain ⟨lt, inc⟩ := slt_step lt (by omega) (by omega)
    simp only [TreeTable.Branch]
    have p1 : (value + 2#32 + x).toNat = value.toNat + 2 + x.toNat := by rw [BitVec.toNat_add, add_small value 2 place (by decide)]; omega
    have p2 : (r._top + x).toNat = r._top.toNat + x.toNat := by rw [BitVec.toNat_add]; omega
    obtain ⟨c, c1, c2⟩ := parts x.toNat (by omega)
    rw [p1, p2, getD_of c1]
    split
    case isFalse => trivial
    simp only [Outcome.bind_ifReturns, Outcome.value_ifReturns]
    split
    case isFalse => trivial
    rename_i i
    refine ⟨by simpa using size, fun p k => ?_, by dsimp only; omega, fun j k l => ?_⟩
    · dsimp only; rw [Array.getElem?_setIfInBounds_ne (by omega)]; exact same p k
    · dsimp only at k ⊢
      by_cases e : j = x.toNat
      · subst e; exact ⟨c, by simp [i], c2⟩
      · rw [Array.getElem?_setIfInBounds_ne (by omega)]; exact listed j (by omega) l
  · rename_i ge
    rw [slt_of (by omega) (by omega), decide_eq_true_eq] at ge
    exact ⟨a, rfl, size, same, fun j k => listed j (by omega) k⟩

theorem large_tag {k : Nat} (few : k < 2 ^ 31) : ((~~~(BitVec.ofNat 32 k)).sshiftRight' 8#32).slt 0#32 = true := by
  exact shift_neg (by rw [toNat_ofNat (by omega)]; exact few)

theorem match_ok (s : State T0 C K D W0 r) {g n : BitVec 32} {l : List Val} {W : Val → Prop} (h : Active C K D W0 r g n l W) (rest : ∀ w, Rest C K D r._at.toNat l w → D g.toNat (l.take n.toNat) w)
    (inside : r._at.toNat < r._code.size) (op : C r._at.toNat = some 4) : (r.Match r._at).ifReturns (State T0 C K D W0) := by
  have cs := s.fixed.codeSize
  have small := h.small s.tables
  have b := h.bottom
  have t := h.top
  have st := s.tables.stack
  have p1 := add_small r._at 1 (by omega) (by decide)
  have p2 := add_small r._at 2 (by omega) (by decide)
  have p3 := add_small r._at 3 (by omega) (by decide)
  have p4 := add_small r._at 4 (by omega) (by decide)
  simp only [Runner.Match]
  split
  case isFalse => trivial
  rename_i i1
  have c1 := s.fixed.read i1
  rw [p1] at c1 ⊢
  simp only [Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (getValue_ok s.tables h.top (by omega) h.values _) ?_
  rintro value ⟨v, o, is⟩
  simp only [TreeTable.Tag]
  split
  case isFalse => trivial
  rename_i iv
  simp only [Outcome.value_ifReturns]
  have cells := s.tables.trees.size
  cases kind is with
  | small m few e => rw [e, not_toNat (by omega)] at iv; omega
  | large m k x many place few head e value' =>
    rw [getD_of head]
    rw [large_tag few, ite_eq_left rfl]
    trivial
  | tree tag vs place ht hn head parts =>
    rw [getD_of head, head_tag ht hn]
    have tn : (BitVec.ofNat 32 tag).toNat = tag := toNat_ofNat (by omega)
    split; · trivial
    split
    case isFalse => trivial
    rename_i i2
    have c2 := s.fixed.read i2
    rw [p2] at c2 ⊢
    split
    case isFalse => trivial
    rename_i lt
    have lt : tag < (r._code.getD (r._at.toNat + 2) 0#32).toNat := by
      generalize r._code.getD (r._at.toNat + 2) 0#32 = y at lt
      by_cases e : y.toNat < 2 ^ 31
      · rw [slt_of (by omega) e, decide_eq_true_eq, tn] at lt; exact lt
      · omega
    have q0 : (2#32 * BitVec.ofNat 32 tag).toNat = 2 * tag := by rw [BitVec.toNat_mul, tn]; simp; omega
    have q1 : (r._at + 4#32 + 2#32 * BitVec.ofNat 32 tag).toNat = r._at.toNat + 4 + 2 * tag := by rw [BitVec.toNat_add, p4, q0]; omega
    have q2 : (r._at + 3#32 + 2#32 * BitVec.ofNat 32 tag).toNat = r._at.toNat + 3 + 2 * tag := by rw [BitVec.toNat_add, p3, q0]; omega
    split
    case isFalse => trivial
    rename_i i4
    have c4 := s.fixed.read i4
    rw [q1] at c4 ⊢
    simp only [TreeTable.Branches]
    rw [ite_eq_left iv, getD_of head, head_count ht hn]
    simp only [Outcome.bind_ifReturns, Outcome.value_ifReturns]
    split
    case isFalse => trivial
    rename_i e
    rw [← e] at c4 ⊢
    have cn : (BitVec.ofNat 32 vs.length).toNat = vs.length := toNat_ofNat (by omega)
    rw [cn] at c4
    simp only [Outcome.bind_ifReturns]
    refine Outcome.ifReturns_mono (open_ok (by omega) place parts cn hn (by omega)) ?_
    rintro _ ⟨a, rfl, size, same, listed⟩
    dsimp only
    split
    case isFalse => trivial
    rename_i i3
    have c3 := s.fixed.read i3
    rw [q2] at c3 ⊢
    refine go_on (l' := l ++ vs) s.fixed ⟨s.tables.constants, s.tables.trees, s.tables.old, s.tables.answers, by dsimp only; rw [size]; exact st, s.tables.index⟩ h rest rfl rfl rfl rfl (.refl _) ?_ ?_ ?_ (take_append h.enough) ?_ fun w x => ?_
    · intro p k; exact same p (by omega)
    · dsimp only; rw [BitVec.toNat_add, cn]; simp; omega
    · exact h.values.append (a := r._stack) (fun p k => same p (by omega)) (by rw [← t]; exact listed)
    · have := h.enough; simp; omega
    · exact .choose op c1 c2 o lt c3 c4 x
end Loop

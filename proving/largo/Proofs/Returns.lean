-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Calls
open Dotnet
open Compiled.Diesis.Largo (TreeTable AnswerTable Runner)

/-! Going back to the frame before, and going on in a new one. -/
namespace Loop
open Machine (Val Prim Opd Opds Rest)

set_option allowUnsafeReducibility true in
attribute [local irreducible] Array.getD

variable {T0 : TreeTable} {C : Nat → Option Nat} {K : List Val} {D : Giving} {W0 : Val → Prop} {r : Runner}

theorem below_bottom {t : TreeTable} {s counts : Array (BitVec 32)} {fr : Nat} {W : Val → Prop} (h : Below C K D W0 t s counts fr W) (e : fr = 4) : W = W0 := by
  cases h with
  | bottom => rfl
  | call => omega

theorem below_call {t : TreeTable} {s counts : Array (BitVec 32)} {f : Nat} {W : Val → Prop} (h : Below C K D W0 t s counts f W) (e : f ≠ 4) :
    ∃ (fr g n at' : BitVec 32) (l : List Val) (V : Val → Prop), f = fr.toNat + l.length + 3 ∧ 4 ≤ fr.toNat ∧ s[fr.toNat - 1]? = some g ∧ counts[g.toNat]? = some n ∧ n.toNat ≤ l.length ∧ Listed t s fr.toNat l ∧
      s[fr.toNat + l.length]? = some at' ∧ s[fr.toNat + l.length + 1]? = some fr ∧ Below C K D W0 t s counts fr.toNat V ∧ (∀ w, D g.toNat (l.take n.toNat) w → V w) ∧
      W = fun w => ∀ u, Rest C K D at'.toNat (l ++ [w]) u → D g.toNat (l.take n.toNat) u := by
  cases h with
  | bottom => omega
  | @call fr g n at' old top l V h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
    subst h5 h9
    exact ⟨_, g, n, at', l, V, rfl, h1, h2, h3, h4, h6, h7, h8, h10, h11, rfl⟩

theorem return_ok (fixed : Fixed C K D r) (tables : Tables T0 K D r) {g n : BitVec 32} {l : List Val} {W : Val → Prop} (h : Active C K D W0 r g n l W) {w : Val} {c : BitVec 32} (is : Is r._trees w c) (does : D g.toNat (l.take n.toNat) w) :
    (r.Return c).ifReturns (State T0 C K D W0) := by
  have small := h.small tables
  have t := h.top
  have b := h.bottom
  have st := tables.stack
  simp only [Runner.Return, Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (learn_answer fixed tables h is does) ?_
  rintro _ ⟨a, rfl, answers⟩
  dsimp only
  have good := h.gives w does
  split
  · rename_i e
    have : r._frame.toNat = 4 := by rw [e]; rfl
    rw [below_bottom h.below this] at good
    exact ⟨fixed.of_same rfl rfl rfl, ⟨tables.constants, tables.trees, tables.old, answers, st, tables.index⟩, .inl ⟨rfl, w, is, good⟩⟩
  rename_i ne
  have ne : r._frame.toNat ≠ 4 := fun h => ne (BitVec.eq_of_toNat_eq h)
  obtain ⟨fr, g', n', at', l', V, e, h1, h2, h3, h4, h5, h6, h7, h8, h9, rfl⟩ := below_call h.below ne
  have p1 : (r._frame - 3#32).toNat = fr.toNat + l'.length := by rw [BitVec.toNat_sub]; simp; omega
  have p2 : (r._frame - 3#32 + 1#32).toNat = fr.toNat + l'.length + 1 := by rw [add_small _ 1 (by omega) (by decide), p1]
  split
  case isFalse => trivial
  rename_i i
  split
  case isFalse => trivial
  rw [p2, p1, getD_of h7, getD_of h6]
  rw [p1] at i
  refine ⟨fixed.of_same rfl rfl rfl, ⟨tables.constants, tables.trees, tables.old, answers, by simpa using st, tables.index⟩, .inr ⟨g', n', l' ++ [w], V, ⟨h1, ?_, h3, by simp; omega, ?_, ?_, ?_, by rw [take_append h4]; exact h9⟩, ?_⟩⟩
  · dsimp only; rw [Array.getElem?_setIfInBounds_ne (by omega)]; exact h2
  · dsimp only; rw [p2]; simp; omega
  · refine h5.push (c := c) (fun p k => ?_) ?_ is
    · dsimp only; rw [Array.getElem?_setIfInBounds_ne (by omega)]
    · dsimp only; simp [i]
  · refine h8.more (.refl _) fun p k => ?_
    dsimp only; rw [Array.getElem?_setIfInBounds_ne (by omega)]
  · intro u rest; rw [take_append h4]; exact good u rest

/-! ### Calls -/

theorem Active.of_stack {g n : BitVec 32} {l : List Val} {W : Val → Prop} (h : Active C K D W0 r g n l W) {s : Array (BitVec 32)} (same : ∀ p, p < r._top.toNat → s[p]? = r._stack[p]?) : Active C K D W0 { r with _stack := s } g n l W := by
  have b := h.bottom
  have t := h.top
  exact ⟨b, by dsimp only; rw [same _ (by omega)]; exact h.function, h.count, h.enough, t, h.values.keep (Nat.le_refl _) fun p k => same p (by omega), h.below.more (.refl _) fun p k => same p (by omega), h.gives⟩

theorem makeRoom_stack (tables : Tables T0 K D r) : r.MakeRoom.ifReturns fun u => ∃ s, u = { r with _stack := s } ∧ s.size ≤ 2 ^ 29 ∧ ∀ (p : Nat) (c : BitVec 32), r._stack[p]? = some c → s[p]? = some c := by
  have st := tables.stack
  have all : (BitVec.ofNat 32 r._stack.size).toNat = r._stack.size := toNat_ofNat (by omega)
  simp only [Runner.MakeRoom]
  split
  case isFalse => trivial
  rename_i lt
  rw [slt_of (by omega) (by decide), decide_eq_true_eq, all] at lt
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at lt
  have twice : (BitVec.ofNat 32 r._stack.size * 2#32).toNat = r._stack.size * 2 := by rw [BitVec.toNat_mul, all]; simp; omega
  split; · trivial
  split; · trivial
  simp only [twice, all, BitVec.toNat_ofNat, Nat.zero_mod]
  exact ⟨_, rfl, by rw [(grown _).1]; omega, fun p c e => (grown _).2 p c e⟩

/-- A new frame after the one that is at work. -/
theorem enter_ok (fixed : Fixed C K D r) (tables : Tables T0 K D r) {g n : BitVec 32} {l : List Val} {W : Val → Prop} (h : Active C K D W0 r g n l W) {f count to : BitVec 32} {vs : List Val}
    (args : Listed r._trees r._stack (r._top.toNat + 3) vs) (counts : r._counts[f.toNat]? = some count) (hc : count.toNat = vs.length)
    (back : ∀ w, D f.toNat vs w → ∀ u, Rest C K D to.toNat (l ++ [w]) u → D g.toNat (l.take n.toNat) u) :
    (if r._top.toNat < r._stack.size then if (r._top + 1#32).toNat < r._stack.size then if (r._top + 2#32).toNat < r._stack.size then if f.toNat < r._starts.size then
      (.value { r with _stack := ((r._stack.setIfInBounds r._top.toNat to).setIfInBounds (r._top + 1#32).toNat r._frame).setIfInBounds (r._top + 2#32).toNat f, _frame := r._top + 3#32, _top := r._top + 3#32 + count, _at := r._starts.getD f.toNat 0#32 } : Outcome Runner)
      else .throws .indexOutOfRange else .throws .indexOutOfRange else .throws .indexOutOfRange else .throws .indexOutOfRange).ifReturns (State T0 C K D W0) := by
  have small := h.small tables
  have t := h.top
  have b := h.bottom
  have st := tables.stack
  have few := fixed.counts _ _ counts
  have p1 := add_small r._top 1 (by omega) (by decide)
  have p2 := add_small r._top 2 (by omega) (by decide)
  have p3 := add_small r._top 3 (by omega) (by decide)
  rw [p1, p2]
  split
  case isFalse => trivial
  rename_i i0
  split
  case isFalse => trivial
  rename_i i1
  split
  case isFalse => trivial
  rename_i i2
  split
  case isFalse => trivial
  rename_i i3
  have all : vs.take count.toNat = vs := by rw [hc, List.take_length]
  generalize hs : ((r._stack.setIfInBounds r._top.toNat to).setIfInBounds (r._top.toNat + 1) r._frame).setIfInBounds (r._top.toNat + 2) f = s
  have sz : s.size = r._stack.size := by rw [← hs]; simp
  have other (p : Nat) (h : p < r._top.toNat ∨ r._top.toNat + 3 ≤ p) : s[p]? = r._stack[p]? := by
    rw [← hs, Array.getElem?_setIfInBounds_ne (by omega), Array.getElem?_setIfInBounds_ne (by omega), Array.getElem?_setIfInBounds_ne (by omega)]
  have s0 : s[r._top.toNat]? = some to := by rw [← hs, Array.getElem?_setIfInBounds_ne (by omega), Array.getElem?_setIfInBounds_ne (by omega)]; simp [i0]
  have s1 : s[r._top.toNat + 1]? = some r._frame := by rw [← hs, Array.getElem?_setIfInBounds_ne (by omega)]; simp [i1]
  have s2 : s[r._top.toNat + 2]? = some f := by rw [← hs]; simp [i2]
  refine ⟨fixed.of_same rfl rfl rfl, ⟨tables.constants, tables.trees, tables.old, tables.answers, by dsimp only; omega, tables.index⟩, .inr ⟨f, count, vs, fun w => ∀ u, Rest C K D to.toNat (l ++ [w]) u → D g.toNat (l.take n.toNat) u,
    ⟨by dsimp only; omega, by dsimp only; rw [p3]; exact s2, counts, by omega, by dsimp only; rw [BitVec.toNat_add, p3]; omega, ?_, ?_, by rw [all]; exact back⟩, ?_⟩⟩
  · dsimp only; rw [p3]; intro j k; rw [other _ (by omega)]; exact args j k
  · dsimp only; rw [p3]
    exact .call b (by rw [other _ (by omega)]; exact h.function) h.count h.enough t (h.values.keep (Nat.le_refl _) fun p k => other p (by omega)) s0 s1 rfl (h.below.more (.refl _) fun p k => other p (by omega)) h.gives
  · rw [all]; exact fun w x => fixed.program _ _ _ (getElem?_of_getD i3 0#32) counts vs w hc.symm x

theorem call_ok (s : State T0 C K D W0 r) {g n : BitVec 32} {l : List Val} {W : Val → Prop} (h : Active C K D W0 r g n l W) (rest : ∀ w, Rest C K D r._at.toNat l w → D g.toNat (l.take n.toNat) w)
    (inside : r._at.toNat < r._code.size) (op : C r._at.toNat = some 1) : (r.Call r._at).ifReturns (State T0 C K D W0) := by
  have cs := s.fixed.codeSize
  have small := h.small s.tables
  have t := h.top
  have st := s.tables.stack
  have p1 := add_small r._at 1 (by omega) (by decide)
  have p2 := add_small r._at 2 (by omega) (by decide)
  have p3 := add_small r._at 3 (by omega) (by decide)
  have t3 := add_small r._top 3 (by omega) (by decide)
  simp only [Runner.Call]
  split
  case isFalse => trivial
  rename_i i1
  split
  case isFalse => trivial
  rename_i i2
  have c1 := s.fixed.read i1
  have c2 := s.fixed.read i2
  rw [p1] at c1
  rw [p2] at c2 i2
  rw [p1, p2]
  generalize r._code.getD (r._at.toNat + 1) 0#32 = f at *
  generalize r._code.getD (r._at.toNat + 2) 0#32 = count at *
  simp only [Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (collect_ok s.fixed s.tables h.top (by omega) h.values (by omega) (by omega) (by omega)) ?_
  rintro _ ⟨a, rfl, size, same, listed⟩
  have fixed' : Fixed C K D { r with _stack := a } := s.fixed.of_same rfl rfl rfl
  by_cases few : 256 ≤ count.toNat
  · exact know_large fixed' few
  obtain ⟨vs, len, opds, listed⟩ := listed (by omega)
  rw [p3] at opds
  have p4 : (r._at + 3#32 + count).toNat = r._at.toNat + 3 + vs.length := by rw [BitVec.toNat_add, p3]; omega
  have h' := h.of_stack (s := a) fun p k => same p (by omega)
  have tables' : Tables T0 K D { r with _stack := a } := ⟨s.tables.constants, s.tables.trees, s.tables.old, s.tables.answers, by dsimp only; omega, s.tables.index⟩
  refine Outcome.ifReturns_mono (know_ok fixed' s.tables.answers (f := f) (count := count) listed len.symm (by omega) (by omega)) ?_
  rintro c ⟨counts, known⟩
  dsimp only at counts known ⊢
  have back : ∀ w, D f.toNat vs w → ∀ u, Rest C K D (r._at + 3#32 + count).toNat (l ++ [w]) u → D g.toNat (l.take n.toNat) u := fun w d u x => rest u (.call op c1 (by rw [len]; exact c2) opds d (by rw [← p4]; exact x))
  split
  case isFalse ne =>
    obtain ⟨w, is, d⟩ := known ne
    simp only [Outcome.bind_ifReturns]
    refine push_ok (r := { r with _stack := a }) s.fixed tables' h rest rfl rfl rfl rfl rfl (.refl _) (fun p k => same p (by omega)) is fun u x => .call op c1 (by rw [len]; exact c2) opds d (by rw [← p4]; exact x)
  split
  · simp only [Outcome.bind_ifReturns]
    refine Outcome.ifReturns_mono (makeRoom_stack tables') ?_
    rintro _ ⟨b, rfl, size', old⟩
    dsimp only at old ⊢
    have lt : r._top.toNat ≤ a.size := h'.top_le
    have eq (p : Nat) (h : p < r._top.toNat) : b[p]? = a[p]? := by
      have := getElem?_of_getD (a := a) (i := p) (by omega) 0#32
      rw [this]; exact old p _ this
    rw [t3] at listed
    exact enter_ok (r := { r with _stack := b }) (s.fixed.of_same rfl rfl rfl) ⟨s.tables.constants, s.tables.trees, s.tables.old, s.tables.answers, size', s.tables.index⟩ (h'.of_stack eq) (fun j k => (listed j k).imp fun _ ⟨x, y⟩ => ⟨old _ _ x, y⟩) counts len.symm back
  · rw [t3] at listed
    exact enter_ok (r := { r with _stack := a }) fixed' tables' h' listed counts len.symm back

theorem move_ok {vs : List Val} {count : BitVec 32} (args : Listed r._trees r._stack r._top.toNat vs) (hc : count.toNat = vs.length) (hn : vs.length < 256) (le : r._frame.toNat ≤ r._top.toNat) (small : r._top.toNat < 2 ^ 31) :
    (r.Move count).ifReturns fun u => ∃ a, u = { r with _stack := a } ∧ a.size = r._stack.size ∧ (∀ p, p < r._frame.toNat → a[p]? = r._stack[p]?) ∧ Listed r._trees a r._frame.toNat vs := by
  simp only [Runner.Move]
  refine loop_ifReturns (fun (x : BitVec 32 × Array (BitVec 32)) => x.2.size = r._stack.size ∧ x.1.toNat ≤ vs.length ∧ (∀ p, p < r._frame.toNat ∨ r._frame.toNat + x.1.toNat ≤ p → x.2[p]? = r._stack[p]?) ∧ ∀ j, j < x.1.toNat → x.2[r._frame.toNat + j]? = r._stack[r._top.toNat + j]?) ⟨rfl, by simp, fun _ _ => rfl, by simp⟩ ?_
  rintro ⟨x, a⟩ ⟨size, few, same, done⟩
  dsimp only at size few same done ⊢
  simp only [Runner.Move.loop1]
  split
  · rename_i lt
    obtain ⟨lt, inc⟩ := slt_step lt (by omega) (by omega)
    have p1 : (r._top + x).toNat = r._top.toNat + x.toNat := by rw [BitVec.toNat_add]; omega
    have p2 : (r._frame + x).toNat = r._frame.toNat + x.toNat := by rw [BitVec.toNat_add]; omega
    rw [p1, p2]
    split
    case isFalse => trivial
    rename_i i1
    split
    case isFalse => trivial
    rename_i i2
    refine ⟨by simpa using size, by dsimp only; omega, fun p k => ?_, fun j k => ?_⟩
    · dsimp only at k ⊢; rw [Array.getElem?_setIfInBounds_ne (by omega)]; exact same p (by omega)
    · dsimp only at k ⊢
      by_cases e : j = x.toNat
      · subst e
        rw [← same _ (.inr (by omega)), getElem?_of_getD i1 0#32]; simp [i2]
      · rw [Array.getElem?_setIfInBounds_ne (by omega)]; exact done j (by omega)
  · rename_i ge
    rw [slt_of (by omega) (by omega), decide_eq_true_eq] at ge
    exact ⟨a, rfl, size, fun p k => same p (.inl k), fun j k => by rw [done j (by omega)]; exact args j k⟩

theorem lastCall_ok (s : State T0 C K D W0 r) {g n : BitVec 32} {l : List Val} {W : Val → Prop} (h : Active C K D W0 r g n l W) (rest : ∀ w, Rest C K D r._at.toNat l w → D g.toNat (l.take n.toNat) w)
    (inside : r._at.toNat < r._code.size) (op : C r._at.toNat = some 2) : (r.LastCall r._at).ifReturns (State T0 C K D W0) := by
  have cs := s.fixed.codeSize
  have small := h.small s.tables
  have t := h.top
  have b := h.bottom
  have st := s.tables.stack
  have p1 := add_small r._at 1 (by omega) (by decide)
  have p2 := add_small r._at 2 (by omega) (by decide)
  have p3 := add_small r._at 3 (by omega) (by decide)
  have f1 : (r._frame - 1#32).toNat = r._frame.toNat - 1 := by rw [BitVec.toNat_sub]; simp; omega
  simp only [Runner.LastCall]
  split
  case isFalse => trivial
  rename_i i1
  split
  case isFalse => trivial
  rename_i i2
  have c1 := s.fixed.read i1
  have c2 := s.fixed.read i2
  rw [p1] at c1
  rw [p2] at c2 i2
  rw [p1, p2]
  generalize r._code.getD (r._at.toNat + 1) 0#32 = f at *
  generalize r._code.getD (r._at.toNat + 2) 0#32 = count at *
  simp only [Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (collect_ok s.fixed s.tables h.top (by omega) h.values (by omega) (by omega) (Nat.le_refl _)) ?_
  rintro _ ⟨a, rfl, size, same, listed⟩
  have fixed' : Fixed C K D { r with _stack := a } := s.fixed.of_same rfl rfl rfl
  by_cases few : 256 ≤ count.toNat
  · exact know_large fixed' few
  obtain ⟨vs, len, opds, listed⟩ := listed (by omega)
  rw [p3] at opds
  have h' := h.of_stack (s := a) same
  have tables' : Tables T0 K D { r with _stack := a } := ⟨s.tables.constants, s.tables.trees, s.tables.old, s.tables.answers, by dsimp only; omega, s.tables.index⟩
  refine Outcome.ifReturns_mono (know_ok fixed' s.tables.answers (f := f) (start := r._top) (count := count) listed len.symm (by omega) (by omega)) ?_
  rintro c ⟨counts, known⟩
  dsimp only at counts known ⊢
  have last : ∀ w, D f.toNat vs w → D g.toNat (l.take n.toNat) w := fun w d => rest w (.last op c1 (by rw [len]; exact c2) opds d)
  split
  case isFalse ne =>
    obtain ⟨w, is, d⟩ := known ne
    exact return_ok fixed' tables' h' is (last w d)
  simp only [Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (move_ok (r := { r with _stack := a }) listed len.symm (by omega) (by dsimp only; omega) (by dsimp only; omega)) ?_
  rintro _ ⟨d, rfl, size', same', listed'⟩
  dsimp only at size' same' listed' ⊢
  rw [f1]
  split
  case isFalse => trivial
  rename_i i3
  split
  case isFalse => trivial
  rename_i i4
  have all : vs.take count.toNat = vs := by rw [← len, List.take_length]
  refine ⟨s.fixed.of_same rfl rfl rfl, ⟨s.tables.constants, s.tables.trees, s.tables.old, s.tables.answers, by simp only [Array.size_setIfInBounds]; omega, s.tables.index⟩, .inr ⟨f, count, vs, W, ⟨b, by simp [i3], counts, by omega, by dsimp only; rw [BitVec.toNat_add]; omega, ?_, ?_, by rw [all]; exact fun w x => h.gives w (last w x)⟩, ?_⟩⟩
  · intro j k; dsimp only; rw [Array.getElem?_setIfInBounds_ne (by omega)]; exact listed' j k
  · refine h'.below.more (.refl _) fun p k => ?_
    dsimp only at k ⊢; rw [Array.getElem?_setIfInBounds_ne (by omega)]; exact same' p (by omega)
  · rw [all]; exact fun w x => s.fixed.program _ _ _ (getElem?_of_getD i4 0#32) counts vs w len x
end Loop

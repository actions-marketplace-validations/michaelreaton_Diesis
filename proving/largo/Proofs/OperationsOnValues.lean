-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import IndexMethods
open Dotnet
open Compiled.Diesis.Largo (TreeTable AnswerTable Runner)

/-! What the operations on two values give, and looking for the entry of a list. -/
namespace Loop
open Machine (Val Prim primAt FindIn)

set_option allowUnsafeReducibility true in
attribute [local irreducible] Array.getD

variable {T0 : TreeTable} {K : List Val} {D : Giving} {r : Runner}

/-! ### Looking for an entry -/

theorem find_step (tables : Tables T0 K D r) {k : Val} {key : BitVec 32} (hk : Is r._trees k key) {l : Val} {x : BitVec 32} (hl : Is r._trees l x) {claim : Val → Prop} (goal : ∀ w, FindIn k l w → claim w) :
    (Runner.Find.loop1 r._indexed r._code r._starts r._counts r._remembered r._constants r._trees._cells r._trees._end r._trees._slots r._trees._count r._trees._large r._answers._cells r._answers._end r._answers._slots r._answers._count r._answers._recent r._index._newest r._index._entries r._index._end r._stack r._frame r._top r._at r._result key x).ifReturns fun step => match step with
      | .next y => ∃ l', Is r._trees l' y ∧ ∀ w, FindIn k l' w → claim w
      | .done y => Result T0 K D r y claim := by
  have good := tables.trees
  unfold Runner.Find.loop1
  extract_lets v1 v2 v3 v4 v5 v6 next2
  have last : next2.ifReturns fun step => match step with
      | .next y => ∃ l', Is r._trees l' y ∧ ∀ w, FindIn k l' w → claim w
      | .done y => Result T0 K D r y claim := by
    refine ite_ok (fun e => ?_) fun _ => ?_
    · have e : x = r._indexed := of_decide_eq_true e
      subst e
      obtain ⟨l', es, stand, holds, chains⟩ := tables.index
      have stand : Is r._trees l' r._indexed := stand.resolve_left fun h => by
        have := kind (h.1 ▸ hl)
        cases this with
        | small n few is => have := congrArg BitVec.toNat is; rw [not_toNat (by omega)] at this; simp at this; omega
        | large _ _ _ _ place => exact absurd place (by decide)
        | tree _ _ place => exact absurd place (by decide)
      cases hl.same stand
      rw [Outcome.bind_ifReturns]
      refine Outcome.ifReturns_mono (findEntry_ok (r := r) good hk chains holds.stands) ?_
      rintro p (⟨rfl, others⟩ | ⟨ne, before, e, after, rfl, others, same, item⟩)
      · rw [ite_eq_left rfl, Outcome.bind_ifReturns]
        refine Outcome.ifReturns_mono (tree_ok (t := r._trees) good (vs := []) (start := 0#32) (by intro j h; simp at h) rfl (by decide)) ?_
        rintro ⟨c, t⟩ ⟨_, _, made⟩
        exact ⟨t, r._answers, _, rfl, tables.with_trees made.good made.grows, made.grows, made.is, goal _ (holds.finds_none others)⟩
      · rw [ite_eq_right ne, Outcome.bind_ifReturns]
        refine Outcome.ifReturns_mono item ?_
        rintro _ rfl
        obtain ⟨u, hu, f⟩ := holds.finds others same
        rw [Outcome.bind_ifReturns]
        refine Outcome.ifReturns_mono (tree1_ok (t := r._trees) good hu (tag := 1#32)) ?_
        rintro ⟨c, t⟩ ⟨_, made⟩
        exact ⟨t, r._answers, _, rfl, tables.with_trees made.good made.grows, made.grows, made.is, goal _ f⟩
    · rw [Outcome.bind_ifReturns]
      refine Outcome.ifReturns_mono (tag_ok good hl) fun b hb => ?_
      refine ite_ok (fun e => ?_) fun _ => trivial
      obtain ⟨vs, rfl⟩ := hb 0 (by decide) e
      rw [Outcome.bind_ifReturns]
      refine Outcome.ifReturns_mono (branches_ok hl) ?_
      rintro _ ⟨rfl, hn⟩
      refine ite_ok (fun e => ?_) fun _ => trivial
      have : vs = [] := List.eq_nil_of_length_eq_zero (by have := congrArg BitVec.toNat e; rw [toNat_ofNat (by omega)] at this; exact this)
      subst this
      exact result_same tables hl (goal _ .none)
  refine ite_ok (fun _ => last) fun _ => ?_
  rw [Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (tag_ok good hl) fun a ha => ?_
  refine ite_ok (fun e => ?_) fun _ => last
  obtain ⟨vs, rfl⟩ := ha 1 (by decide) e
  rw [Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (branches_ok hl) ?_
  rintro _ ⟨rfl, hn⟩
  refine ite_ok (fun e => ?_) fun _ => last
  have len := two_branches hn e
  match vs, len with
  | [item, rest], _ =>
    simp only [Outcome.bind_ifReturns]
    refine Outcome.ifReturns_mono (branch_ok good hl (j := 0#32) (by simp)) fun i hi => ?_
    refine Outcome.ifReturns_mono (head_ok (r := r) good hi) fun j hj => ?_
    refine Outcome.ifReturns_mono (head_ok (r := r) good hj) fun n hn => ?_
    refine Outcome.ifReturns_mono (areSame_ok good hn hk) fun b hb => ?_
    refine ite_ok (fun yes => ?_) fun no => ?_
    · have same := hb.mp yes
      simp only [Outcome.bind_ifReturns]
      refine Outcome.ifReturns_mono (tree1_ok good hi (tag := 1#32)) ?_
      rintro ⟨c, t⟩ ⟨_, made⟩
      exact ⟨t, r._answers, _, rfl, tables.with_trees made.good made.grows, made.grows, made.is, goal _ (.here item rest same)⟩
    · simp only [Outcome.bind_ifReturns]
      refine Outcome.ifReturns_mono (branch_ok good hl (j := 1#32) (by simp)) fun m hm => ?_
      exact ⟨rest, hm, fun w f => goal w (.next item rest w (fun h => no (hb.mpr h)) f)⟩

theorem find_ok' (tables : Tables T0 K D r) {k l : Val} {list key : BitVec 32} (hl : Is r._trees l list) (hk : Is r._trees k key) : (r.Find list key).ifReturns fun x => Result T0 K D r x fun w => FindIn k l w := by
  simp only [Runner.Find]
  refine loop_ifReturns (fun x => ∃ l', Is r._trees l' x ∧ ∀ w, FindIn k l' w → FindIn k l w) ⟨l, hl, fun _ h => h⟩ ?_
  rintro x ⟨l', h, goal⟩
  exact Outcome.ifReturns_mono (find_step tables hk h goal) fun s h => by cases s <;> exact h

theorem lookUpIn_ok (tables : Tables T0 K D r) {k l : Val} {list key : BitVec 32} (hl : Is r._trees l list) (hk : Is r._trees k key) : (r.LookUp list key).ifReturns fun x => Result T0 K D r x fun w => FindIn k l w := by
  simp only [Runner.LookUp, Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (recent_ok tables.answers (f := 1048576#32) (by decide) list key 0#32) fun c fact => ?_
  split
  case isFalse ne =>
    have fact := fact ne
    unfold Fact at fact
    rw [ite_eq_left (show 1048576#32 = lookedUp from rfl)] at fact
    obtain ⟨u, v, w, h1, h2, h3, h4⟩ := fact
    cases h1.same hl; cases h2.same hk
    cases h4 with
    | find _ _ _ f => exact result_same tables h3 f
  simp only [Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (find_ok' tables hl hk) ?_
  rintro ⟨c, u⟩ ⟨t, a, w, e, tables', grows, is, f⟩
  dsimp only at e is ⊢
  subst e
  have fact : Fact t D 1048576#32 list key 0#32 c := by
    unfold Fact
    rw [ite_eq_left (show 1048576#32 = lookedUp from rfl)]
    exact ⟨l, k, w, grows.is hl, grows.is hk, is, .find l k w f⟩
  refine Outcome.ifReturns_mono (learnRecent_ok tables'.answers fact) fun b answers => ?_
  exact ⟨t, b, w, rfl, ⟨tables'.constants, tables'.trees, tables'.old, answers, tables'.stack, tables'.index⟩, grows, is, f⟩

/-! ### Operations on two values -/

theorem calculateTwo_ok (tables : Tables T0 K D r) {v u : Val} {i j : BitVec 32} (h : Is r._trees v i) (g : Is r._trees u j) (op : BitVec 32) :
    (r.Calculate_int_int_int op i j).ifReturns fun x => Result T0 K D r x fun w => ∃ p, primAt op.toNat = some p ∧ p.Gives [v, u] w := by
  have good := tables.trees
  unfold Runner.Calculate_int_int_int
  split
  · rename_i e; subst e
    simp only [Outcome.bind_ifReturns]
    refine Outcome.ifReturns_mono (areSame_ok good h g) fun b hb => truth_ok tables b ⟨.eq, rfl, ?_⟩
    cases b with
    | true => rw [hb.mp rfl]; exact .same _
    | false => exact .other _ _ fun e => by have := hb.mpr e; cases this
  dsimp only
  split
  · rename_i e
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_false_iff, Bool.not_eq_false'] at e
    obtain ⟨rfl, a, b, c, d⟩ := e
    obtain ⟨n, hn, rfl, rfl⟩ := neg_small h a
    obtain ⟨m, hm, rfl, rfl⟩ := neg_small g b
    simp only [BitVec.not_not] at c d ⊢
    have s : (BitVec.ofNat 32 n + BitVec.ofNat 32 m).toNat = n + m := by rw [BitVec.toNat_add, toNat_ofNat (by omega), toNat_ofNat (by omega)]; omega
    rw [slt_of (by omega) (by decide), decide_eq_true_eq, s] at d
    exact result_same tables (small_is _ s d) ⟨.add, rfl, .add n m⟩
  split
  · rename_i e
    simp only [Bool.and_eq_true, decide_eq_true_eq] at e
    obtain ⟨rfl, a, b⟩ := e
    obtain ⟨n, hn, rfl, rfl⟩ := neg_small h a
    obtain ⟨m, hm, rfl, rfl⟩ := neg_small g b
    rw [small_slt hn hm]
    simp only [BitVec.not_not, decide_eq_true_eq]
    refine result_same tables (w := .num (n - m)) ?_ ⟨.sub, rfl, .sub n m⟩
    split
    · exact small_is _ (by rw [BitVec.toNat_sub, toNat_ofNat (by omega), toNat_ofNat (by omega)]; omega) (by omega)
    · have : n - m = 0 := by omega
      rw [this]; exact small_is _ (x := 0#32) rfl (by decide)
  split
  · rename_i e; subst e
    simp only [Outcome.bind_ifReturns]
    refine Outcome.ifReturns_mono (isLess_ok rfl h g) ?_
    rintro _ ⟨n, m, rfl, rfl, rfl⟩
    exact truth_ok tables _ ⟨.lt, rfl, .lt n m⟩
  split
  · rename_i e; subst e
    simp only [Outcome.bind_ifReturns]
    refine Outcome.ifReturns_mono (isLess_ok rfl g h) ?_
    rintro _ ⟨m, n, rfl, rfl, rfl⟩
    refine truth_ok tables _ ⟨.le, rfl, ?_⟩
    have : (!decide (m < n)) = decide (n ≤ m) := by by_cases l : m < n <;> simp [l] <;> omega
    rw [this]; exact .le n m
  split
  · rename_i e; subst e
    simp only [Outcome.bind_ifReturns]
    refine Outcome.ifReturns_mono (isNumber_ok h) ?_
    rintro _ (⟨rfl, _⟩ | ⟨rfl, tag, vs, rfl⟩)
    · rw [Bool.true_or, ite_eq_left rfl]; trivial
    split; · trivial
    rename_i neg
    simp only [Bool.false_or, Bool.not_eq_true', Bool.not_eq_false] at neg
    obtain ⟨m, hm, rfl, rfl⟩ := neg_small g neg
    simp only [Outcome.bind_ifReturns, BitVec.not_not]
    refine Outcome.ifReturns_mono (branches_ok h) ?_
    rintro _ ⟨rfl, hn⟩
    have mn : (BitVec.ofNat 32 m).toNat = m := toNat_ofNat (by omega)
    have ln : (BitVec.ofNat 32 vs.length).toNat = vs.length := toNat_ofNat (by omega)
    split
    case isFalse => trivial
    rename_i lt
    rw [slt_of (by omega) (by omega), decide_eq_true_eq, mn, ln] at lt
    simp only [Outcome.bind_ifReturns]
    refine Outcome.ifReturns_mono (branch_ok good h (j := BitVec.ofNat 32 m) (by omega)) fun c is => ?_
    refine result_same tables (w := vs[m]) (by simpa only [mn] using is) ⟨.part, rfl, ?_⟩
    have : vs[m] = (Val.con tag vs).part m := by simp [Val.part, Val.args, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt]
    rw [this]; exact .part _ m lt
  split
  · rename_i e; subst e
    refine Outcome.ifReturns_mono (lookUpIn_ok tables h g) ?_
    rintro ⟨c, x⟩ ⟨t, a, w, e, tables', grows, is, f⟩
    exact ⟨t, a, w, e, tables', grows, is, .find, rfl, .find _ _ _ f⟩
  simp only [Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (getNumber_ok h) ?_
  rintro x ⟨n, rfl, hn⟩
  refine Outcome.ifReturns_mono (getNumber_ok g) ?_
  rintro y ⟨m, rfl, hm⟩
  refine Outcome.ifReturns_mono (calculate_is op hn hm) fun z hz => ?_
  refine Outcome.ifReturns_mono (number_ok good z) ?_
  rintro ⟨c, t⟩ ⟨k, hk, made⟩
  exact ⟨t, r._answers, _, rfl, tables.with_trees made.good made.grows, made.grows, made.is, hz k hk⟩
end Loop

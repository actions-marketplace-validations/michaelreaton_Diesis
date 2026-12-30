-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Calculations
open Dotnet
open Compiled.Diesis.Largo (TreeTable AnswerTable Runner)

/-! What the operations on two values give, and looking for the entry of a list. -/
namespace Loop
open Machine (Val Prim primAt FindIn)

set_option allowUnsafeReducibility true in
attribute [local irreducible] Array.getD

variable {T0 : TreeTable} {K : List Val} {D : Giving} {r : Runner}

/-! ### Parts of trees -/

theorem isNumber_ok {t : TreeTable} {v : Val} {i : BitVec 32} (h : Is t v i) : (t.IsNumber i).ifReturns fun x => (x = true ∧ ∃ n, v = .num n) ∨ (x = false ∧ ∃ tag vs, v = .con tag vs) := by
  simp only [TreeTable.IsNumber]
  cases kind h with
  | small n few is => subst is; rw [not_slt (by omega), ite_eq_left rfl]; exact .inl ⟨rfl, n, rfl⟩
  | large n k x many place few head => rw [place_slt place, ite_eq_right (by decide), ite_eq_left (lt_of_some head), getD_of head, not_slt few]; exact .inl ⟨rfl, n, rfl⟩
  | tree tag vs place ht hn head => rw [place_slt place, ite_eq_right (by decide), ite_eq_left (lt_of_some head), getD_of head, head_slt ht hn]; exact .inr ⟨rfl, tag, vs, rfl⟩

theorem branches_ok {t : TreeTable} {tag : Nat} {vs : List Val} {i : BitVec 32} (h : Is t (.con tag vs) i) : (t.Branches i).ifReturns fun x => x = BitVec.ofNat 32 vs.length ∧ vs.length < 256 := by
  simp only [TreeTable.Branches]
  cases kind h with
  | tree tag vs place ht hn head => rw [ite_eq_left (lt_of_some head), getD_of head, head_count ht hn]; exact ⟨rfl, hn⟩

theorem branch_ok {t : TreeTable} (good : Good t) {tag : Nat} {vs : List Val} {i j : BitVec 32} (h : Is t (.con tag vs) i) (l : j.toNat < vs.length) : (t.Branch i j).ifReturns fun x => Is t vs[j.toNat] x := by
  simp only [TreeTable.Branch]
  have := good.size
  cases kind h with
  | tree tag vs place ht hn head parts =>
    have p : (i + 2#32 + j).toNat = i.toNat + 2 + j.toNat := by rw [BitVec.toNat_add, add_small i 2 place (by decide)]; omega
    obtain ⟨c, c1, c2⟩ := parts _ l
    rw [p, getD_of c1, ite_eq_left (lt_of_some c1)]; exact c2

/-- The tag says that this is a tree. -/
theorem tag_ok {t : TreeTable} (good : Good t) {v : Val} {i : BitVec 32} (h : Is t v i) : (t.Tag i).ifReturns fun x => ∀ n, n < 2 ^ 22 → x = BitVec.ofNat 32 n → ∃ vs, v = .con n vs := by
  simp only [TreeTable.Tag]
  have size := good.size
  split
  case isFalse => trivial
  rename_i inside
  intro n hn e
  cases kind h with
  | small m few is => rw [is, not_toNat (by omega)] at inside; omega
  | large m k x many place few head =>
    rw [getD_of head] at e
    have := large_tag few
    rw [e, place_slt (by rw [toNat_ofNat (by omega)]; omega)] at this; cases this
  | tree tag vs place ht hv head =>
    rw [getD_of head, head_tag ht hv] at e
    have := congrArg BitVec.toNat e
    rw [toNat_ofNat (by omega), toNat_ofNat (by omega)] at this
    exact ⟨vs, by rw [this]⟩

theorem head_ok (good : Good r._trees) {v : Val} {i : BitVec 32} (h : Is r._trees v i) : (r.Head i).ifReturns fun x => Is r._trees (v.part 0) x := by
  simp only [Runner.Head, Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (isNumber_ok h) ?_
  rintro x (⟨rfl, _⟩ | ⟨rfl, tag, vs, rfl⟩)
  · rw [ite_eq_left rfl]; trivial
  rw [ite_eq_right (by decide)]
  simp only [Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (branches_ok h) ?_
  rintro _ ⟨rfl, hn⟩
  split; · trivial
  rename_i ne
  have : 0 < vs.length := Nat.pos_of_ne_zero fun e => ne (by rw [e])
  refine Outcome.ifReturns_mono (branch_ok good h (j := 0#32) this) fun x is => ?_
  simp only [Val.part, Val.args, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem this]; exact is

theorem find_step (tables : Tables T0 K D r) {k : Val} {key : BitVec 32} (hk : Is r._trees k key) {l : Val} {x : BitVec 32} (hl : Is r._trees l x) {claim : Val → Prop} (goal : ∀ w, FindIn k l w → claim w) :
    (Runner.Find.loop1 r._trees._cells r._trees._end r._trees._slots r._trees._count r._trees._large r._code r._starts r._counts r._remembered r._constants r._answers._cells r._answers._end r._answers._slots r._answers._count r._answers._recent r._stack r._frame r._top r._at r._result key x).ifReturns fun step => match step with
      | .next y => ∃ l', Is r._trees l' y ∧ ∀ w, FindIn k l' w → claim w
      | .done y => Result T0 K D r y claim := by
  have good := tables.trees
  simp only [Runner.Find.loop1, Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (tag_ok good hl) fun a ha => ?_
  have last : ((TreeTable.Tag r._trees x).bind fun (r2 : BitVec 32) =>
        if r2 = 0#32 then (TreeTable.Branches r._trees x).bind fun (r3 : BitVec 32) => if r3 = 0#32 then .value (.done (x, r)) else .throws .invalidOperation
        else .throws .invalidOperation : Outcome (Step (BitVec 32) (BitVec 32 × Runner))).ifReturns fun step => match step with
      | .next y => ∃ l', Is r._trees l' y ∧ ∀ w, FindIn k l' w → claim w
      | .done y => Result T0 K D r y claim := by
    simp only [Outcome.bind_ifReturns]
    refine Outcome.ifReturns_mono (tag_ok good hl) fun b hb => ?_
    split
    case isFalse => trivial
    rename_i e
    obtain ⟨vs, rfl⟩ := hb 0 (by decide) e
    simp only [Outcome.bind_ifReturns]
    refine Outcome.ifReturns_mono (branches_ok hl) ?_
    rintro _ ⟨rfl, hn⟩
    split
    case isFalse => trivial
    rename_i e
    have : vs = [] := List.eq_nil_of_length_eq_zero (by have := congrArg BitVec.toNat e; rw [toNat_ofNat (by omega)] at this; exact this)
    subst this
    exact result_same tables hl (goal _ .none)
  split
  case isFalse => exact last
  rename_i e
  obtain ⟨vs, rfl⟩ := ha 1 (by decide) e
  simp only [Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (branches_ok hl) ?_
  rintro _ ⟨rfl, hn⟩
  split
  case isFalse => exact last
  rename_i e
  have len : vs.length = 2 := by have := congrArg BitVec.toNat e; rw [toNat_ofNat (by omega)] at this; exact this
  match vs, len with
  | [item, rest], _ =>
    simp only [Outcome.bind_ifReturns]
    refine Outcome.ifReturns_mono (branch_ok good hl (j := 0#32) (by simp)) fun i hi => ?_
    refine Outcome.ifReturns_mono (head_ok good hi) fun j hj => ?_
    refine Outcome.ifReturns_mono (head_ok good hj) fun n hn => ?_
    refine Outcome.ifReturns_mono (areSame_ok good hn hk) fun b hb => ?_
    split
    · rename_i yes
      have same := hb.mp yes
      simp only [Outcome.bind_ifReturns]
      refine Outcome.ifReturns_mono (tree1_ok good hi (tag := 1#32)) ?_
      rintro ⟨c, t⟩ ⟨_, made⟩
      exact ⟨t, r._answers, _, rfl, tables.with_trees made.good made.grows, made.grows, made.is, goal _ (.here item rest same)⟩
    · rename_i no
      simp only [Outcome.bind_ifReturns]
      refine Outcome.ifReturns_mono (branch_ok good hl (j := 1#32) (by simp)) fun m hm => ?_
      exact ⟨rest, hm, fun w f => goal w (.next item rest w (fun h => no (hb.mpr h)) f)⟩

theorem find_ok' (tables : Tables T0 K D r) {k l : Val} {list key : BitVec 32} (hl : Is r._trees l list) (hk : Is r._trees k key) : (r.Find list key).ifReturns fun x => Result T0 K D r x fun w => FindIn k l w := by
  simp only [Runner.Find]
  refine loop_ifReturns (fun x => ∃ l', Is r._trees l' x ∧ ∀ w, FindIn k l' w → FindIn k l w) ⟨l, hl, fun _ h => h⟩ ?_
  rintro x ⟨l', h, goal⟩
  refine Outcome.ifReturns_mono (find_step tables hk h goal) fun step ok => ?_
  cases step <;> exact ok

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
  exact ⟨t, b, w, rfl, ⟨tables'.constants, tables'.trees, tables'.old, answers, tables'.stack⟩, grows, is, f⟩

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

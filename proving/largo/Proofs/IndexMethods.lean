-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import PartsOfTrees
import SameValues
import IndexedLists
open Dotnet
open Compiled.Diesis.Largo (TreeTable AnswerTable ListIndex Runner)

/-! What the methods of the index do: finding the entry of a key, and one more item. -/
namespace Loop
open Machine (Val FindIn)

set_option allowUnsafeReducibility true in
attribute [local irreducible] Array.getD

/-! ### Marks -/

theorem two_branches {n : Nat} (h : n < 256) (e : BitVec.ofNat 32 n = 2#32) : n = 2 := by have := congrArg BitVec.toNat e; rw [toNat_ofNat (by omega)] at this; exact this
theorem one_branch {n : Nat} (h : n < 256) (e : BitVec.ofNat 32 n = 1#32) : n = 1 := by have := congrArg BitVec.toNat e; rw [toNat_ofNat (by omega)] at this; exact this

theorem inside_number {t : TreeTable} {n : Nat} {i : BitVec 32} (h : Is t (.num n) i) : (if i.slt 0#32 then i else 0#32) = inside (.num n) := by
  unfold inside
  cases kind h with
  | small _ few is => subst is; rw [not_slt (by omega), ite_eq_left rfl, ite_eq_left few]
  | large _ _ _ many place => rw [place_slt place, ite_eq_right (by decide), ite_eq_right (by omega)]

theorem inside_tree {t : TreeTable} {tag : Nat} {vs : List Val} {i : BitVec 32} (h : Is t (.con tag vs) i) (l : vs.length ≠ 1) : (if i.slt 0#32 then i else 0#32) = inside (.con tag vs) := by
  have e : inside (.con tag vs) = 0#32 := by
    match vs, l with
    | [], _ => simp [inside]
    | [_], l => exact absurd rfl l
    | _ :: _ :: _, _ => simp [inside]
  rw [e]
  cases kind h with
  | tree _ _ place => rw [place_slt place, ite_eq_right (by decide)]

theorem smallInside_ok {t : TreeTable} (good : Good t) {v : Val} {i : BitVec 32} (h : Is t v i) : (t.SmallInside i).ifReturns fun x => x = inside v := by
  unfold TreeTable.SmallInside
  refine loop_ifReturns (fun x => ∃ u, Is t u x ∧ inside u = inside v) ⟨v, h, rfl⟩ ?_
  rintro x ⟨u, is, same⟩
  simp only [TreeTable.SmallInside.loop1, Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (isNumber_ok is) ?_
  rintro y (⟨rfl, n, rfl⟩ | ⟨rfl, tag, vs, rfl⟩)
  · rw [ite_eq_left rfl]; exact (inside_number is).trans same
  rw [ite_eq_right (by decide)]
  simp only [Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (branches_ok is) ?_
  rintro _ ⟨rfl, hn⟩
  split
  · rename_i e
    have one := one_branch hn e
    simp only [Outcome.bind_ifReturns]
    refine Outcome.ifReturns_mono (branch_ok good is (j := 0#32) (by rw [one]; decide)) fun y p => ?_
    match vs, one with
    | [a], _ => exact ⟨a, p, by rw [← same]; simp [inside]⟩
  · rename_i e
    exact (inside_tree is fun one => e (by rw [one])).trans same

theorem mix_is (h c : BitVec 32) : TreeTable.Mix h c = .value (mixed h c) := rfl

theorem textMark_other (h : BitVec 32) {v : Val} (l : ∀ tag a b, v ≠ .con tag [a, b]) : textMark h v = mixed h (inside v) := by
  unfold textMark
  split
  · exact absurd rfl (l _ _ _)
  · rfl
theorem nameMark_other (h : BitVec 32) {v : Val} (l : ∀ tag a b, v ≠ .con tag [a, b]) : nameMark h v = h ^^^ (h >>> 15#32) := by
  unfold nameMark
  split
  · exact absurd rfl (l _ _ _)
  · rfl

theorem markOfText_ok {t : TreeTable} (good : Good t) {v : Val} {m i : BitVec 32} (h : Is t v i) : (t.MarkOfText m i).ifReturns fun x => x = textMark m v := by
  unfold TreeTable.MarkOfText
  refine loop_ifReturns (fun x => ∃ u, Is t u x.1 ∧ textMark x.2 u = textMark m v) ⟨v, h, rfl⟩ ?_
  rintro ⟨x, now⟩ ⟨u, is, same⟩
  dsimp only at is same
  have last (l : ∀ tag a b, u ≠ .con tag [a, b]) : ((t.SmallInside x).bind fun r2 => (TreeTable.Mix now r2).bind fun r3 => .value (.done r3) : Outcome (Step (BitVec 32 × BitVec 32) (BitVec 32))).ifReturns fun step => match step with
      | .next y => ∃ u, Is t u y.1 ∧ textMark y.2 u = textMark m v
      | .done y => y = textMark m v := by
    simp only [Outcome.bind_ifReturns]
    refine Outcome.ifReturns_mono (smallInside_ok good is) ?_
    rintro _ rfl
    rw [mix_is]
    exact (textMark_other now l).symm.trans same
  simp only [TreeTable.MarkOfText.loop1, Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (isNumber_ok is) ?_
  rintro y (⟨rfl, n, rfl⟩ | ⟨rfl, tag, vs, rfl⟩)
  · rw [ite_eq_left rfl]; exact Outcome.ifReturns_mono (last nofun) fun s h => by cases s <;> exact h
  rw [ite_eq_right (by decide)]
  simp only [Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (branches_ok is) ?_
  rintro _ ⟨rfl, hn⟩
  split
  · rename_i e
    have two := two_branches hn e
    simp only [Outcome.bind_ifReturns]
    refine Outcome.ifReturns_mono (branch_ok good is (j := 0#32) (by rw [two]; decide)) fun y p => ?_
    match vs, two with
    | [a, b], _ =>
      refine Outcome.ifReturns_mono (smallInside_ok good p) ?_
      rintro _ rfl
      simp only [mix_is, Outcome.value_ifReturns]
      refine Outcome.ifReturns_mono (branch_ok good is (j := 1#32) (by simp)) fun z q => ?_
      exact ⟨b, q, by rw [← same]; simp [textMark]⟩
  · rename_i e
    exact Outcome.ifReturns_mono (last fun _ a b h => e (by cases h; rfl)) fun s h => by cases s <;> exact h

theorem markOfName_ok {t : TreeTable} (good : Good t) {v : Val} {i : BitVec 32} (h : Is t v i) : (t.MarkOfName i).ifReturns fun x => x = nameMark 0#32 v := by
  unfold TreeTable.MarkOfName
  refine loop_ifReturns (fun x => ∃ u, Is t u x.1 ∧ nameMark x.2 u = nameMark 0#32 v) ⟨v, h, rfl⟩ ?_
  rintro ⟨x, now⟩ ⟨u, is, same⟩
  dsimp only at is same
  simp only [TreeTable.MarkOfName.loop1, Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (isNumber_ok is) ?_
  rintro y (⟨rfl, n, rfl⟩ | ⟨rfl, tag, vs, rfl⟩)
  · rw [ite_eq_left rfl]; exact (nameMark_other now fun _ _ _ h => by cases h).symm.trans same
  rw [ite_eq_right (by decide)]
  simp only [Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (branches_ok is) ?_
  rintro _ ⟨rfl, hn⟩
  split
  · rename_i e
    have two := two_branches hn e
    simp only [Outcome.bind_ifReturns]
    refine Outcome.ifReturns_mono (branch_ok good is (j := 1#32) (by rw [two]; decide)) fun y p => ?_
    match vs, two with
    | [a, b], _ =>
      refine Outcome.ifReturns_mono (markOfText_ok good p) ?_
      rintro _ rfl
      refine Outcome.ifReturns_mono (branch_ok good is (j := 0#32) (by simp)) fun z q => ?_
      exact ⟨a, q, by rw [← same]; simp [nameMark]⟩
  · rename_i e
    exact (nameMark_other now fun _ a b h => e (by cases h; rfl)).symm.trans same

/-! ### Going through a chain -/

theorem place_add {p k : Nat} {x : BitVec 32} (e : x.toNat = p) (h : p + 4 < 2 ^ 32) (k4 : k < 4) : (x + BitVec.ofNat 32 k).toNat = p + k := by
  rw [BitVec.toNat_add, toNat_ofNat (by omega), e]; omega

theorem Chains.few {x : ListIndex} {es : List Entry} (h : Chains x es) : x._end.toNat < 2 ^ 31 := by have := h.ends; have := h.size; omega

theorem seek_ok {x : ListIndex} (small : x._end.toNat < 2 ^ 31) {p mark : BitVec 32} {es : List Entry} (h : Chain x._entries x._end.toNat p.toNat es) :
    (x.Seek p mark).ifReturns fun q => ∃ before rest, es = before ++ rest ∧ Chain x._entries x._end.toNat q.toNat rest ∧ ∀ e ∈ before, e.mark ≠ mark := by
  unfold ListIndex.Seek
  refine loop_ifReturns (fun q => ∃ before rest, es = before ++ rest ∧ Chain x._entries x._end.toNat q.toNat rest ∧ ∀ e ∈ before, e.mark ≠ mark) ⟨[], es, rfl, h, nofun⟩ ?_
  rintro q ⟨before, rest, eq, chain, others⟩
  simp only [ListIndex.Seek.loop1]
  split
  · exact ⟨before, rest, eq, chain, others⟩
  rename_i ne
  split
  case isFalse => trivial
  split
  · exact ⟨before, rest, eq, chain, others⟩
  rename_i other
  split
  case isFalse => trivial
  generalize e : q.toNat = at_ at chain
  cases chain with
  | stop => exact absurd (BitVec.eq_of_toNat_eq (by rw [e]; rfl)) ne
  | @entry _ f next more h0 h1 h2 h3 h4 h5 chain =>
    rw [e, getD_of h2] at other
    have := place_add (k := 3) e (by omega) (by decide)
    rw [show q + 3#32 = q + BitVec.ofNat 32 3 from rfl, this, getD_of h5]
    refine ⟨before ++ [f], more, by simp [eq], chain, fun g m => ?_⟩
    rcases List.mem_append.mp m with m | m
    · exact others g m
    · rw [List.mem_singleton.mp m]; exact other

variable {T0 : TreeTable} {K : List Val} {D : Giving} {r : Runner}

/-- No item with this key can have this entry. -/
def Other (t : TreeTable) (k : Val) (e : Entry) : Prop := ∀ item, Stands t item e → item.key ≠ k

theorem findEntry_ok (good : Good r._trees) {k : Val} {key : BitVec 32} (hk : Is r._trees k key) {es : List Entry} (chains : Chains r._index es) (marks : ∀ e ∈ es, ∃ item, Stands r._trees item e) :
    (r.FindEntry key).ifReturns fun p => (p = 0#32 ∧ ∀ e ∈ es, Other r._trees k e) ∨
      (p ≠ 0#32 ∧ ∃ before e after, es = before ++ e :: after ∧ (∀ f ∈ before, Other r._trees k f) ∧ Is r._trees k e.key ∧ (r._index.Item p).ifReturns fun i => i = e.item) := by
  have few := chains.few
  unfold Runner.FindEntry
  simp only [Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (markOfName_ok good hk) ?_
  rintro _ rfl
  generalize hm : nameMark 0#32 k = mark
  have byMark {e : Entry} (h : e.mark ≠ mark) : Other r._trees k e := fun item s q => h (by rw [s.mark, q, hm])
  have seek {p : BitVec 32} {before rest : List Entry} (chain : Chain r._index._entries r._index._end.toNat p.toNat rest) (all : (es.filter fun e => chainOf e.mark = chainOf mark) = before ++ rest) (others : ∀ e ∈ before, Other r._trees k e) :
      (r._index.Seek p mark).ifReturns fun q => ∃ before rest, (es.filter fun e => chainOf e.mark = chainOf mark) = before ++ rest ∧ Chain r._index._entries r._index._end.toNat q.toNat rest ∧ ∀ e ∈ before, Other r._trees k e :=
    Outcome.ifReturns_mono (seek_ok few chain) fun q ⟨b, c, e, chain, o⟩ => ⟨before ++ b, c, by rw [all, e, List.append_assoc], chain, fun f m => (List.mem_append.mp m).elim (others f) fun m => byMark (o f m)⟩
  have first : (r._index.First mark).ifReturns fun q => ∃ before rest, (es.filter fun e => chainOf e.mark = chainOf mark) = before ++ rest ∧ Chain r._index._entries r._index._end.toNat q.toNat rest ∧ ∀ e ∈ before, Other r._trees k e := by
    unfold ListIndex.First
    dsimp only
    split
    case isFalse => trivial
    rename_i i
    exact seek (before := []) (chains.chains _ _ (getElem?_of_getD i 0#32)) rfl nofun
  refine Outcome.ifReturns_mono first fun q start => ?_
  refine loop_ifReturns (fun q => ∃ before rest, (es.filter fun e => chainOf e.mark = chainOf mark) = before ++ rest ∧ Chain r._index._entries r._index._end.toNat q.toNat rest ∧ ∀ e ∈ before, Other r._trees k e) start ?_
  rintro p ⟨before, rest, all, chain, others⟩
  simp only [Runner.FindEntry.loop1]
  split
  · rename_i e; subst e
    refine .inl ⟨rfl, fun e m => ?_⟩
    generalize z : (0#32 : BitVec 32).toNat = q at chain
    cases chain with
    | stop =>
      by_cases c : chainOf e.mark = chainOf mark
      · exact others e (by rw [List.append_nil] at all; rw [← all]; exact List.mem_filter.mpr ⟨m, by simpa using c⟩)
      · exact byMark fun h => c (by rw [h])
    | entry h => exact absurd z.symm h
  rename_i ne
  generalize e : p.toNat = q at chain
  cases chain with
  | stop => exact absurd (BitVec.eq_of_toNat_eq (by rw [e]; rfl)) ne
  | @entry _ f next more h0 h1 h2 h3 h4 h5 chain =>
    have mem : f ∈ es := (List.mem_filter.mp (by rw [all]; simp : f ∈ es.filter _)).1
    obtain ⟨item, stands⟩ := marks f mem
    have p1 : (p + 1#32).toNat = q + 1 := place_add (k := 1) e (by omega) (by decide)
    have p2 : (p + 2#32).toNat = q + 2 := place_add (k := 2) e (by omega) (by decide)
    have p3 : (p + 3#32).toNat = q + 3 := place_add (k := 3) e (by omega) (by decide)
    simp only [ListIndex.Key, p1, ite_eq_left (lt_of_some h3), getD_of h3, Outcome.bind_ifReturns, Outcome.value_ifReturns]
    refine Outcome.ifReturns_mono (areSame_ok good stands.key hk) fun b hb => ?_
    split
    · rename_i yes
      obtain ⟨b1, b2, e1, e2, e3⟩ := List.filter_eq_append_iff.mp all
      obtain ⟨c1, c2, d1, d2, _, _⟩ := List.filter_eq_cons_iff.mp e3
      refine .inr ⟨ne, b1 ++ c1, f, c2, by rw [e1, d1, List.append_assoc], fun g m => ?_, by rw [← hb.mp yes]; exact stands.key, ?_⟩
      · rcases List.mem_append.mp m with m | m
        · by_cases c : chainOf g.mark = chainOf mark
          · exact others g (by rw [← e2]; exact List.mem_filter.mpr ⟨m, by simpa using c⟩)
          · exact byMark fun h => c (by rw [h])
        · exact byMark fun h => d2 g m (by rw [h]; simp)
      · simp only [ListIndex.Item, p2, ite_eq_left (lt_of_some h4), getD_of h4]; exact rfl
    · rename_i no
      simp only [ListIndex.Next, p3, ite_eq_left (lt_of_some h5), getD_of h5, Outcome.bind_ifReturns]
      refine seek (before := before ++ [f]) chain (by rw [all]; simp) fun g m => ?_
      rcases List.mem_append.mp m with m | m
      · exact others g m
      · rw [List.mem_singleton.mp m]
        exact fun other s q => no (hb.mpr (by rw [stands.key.same s.key, q]))

theorem Holds.stands {t : TreeTable} {l : Val} {es : List Entry} (h : Holds t l es) : ∀ e ∈ es, ∃ item, Stands t item e := by
  induction h with
  | nil => nofun
  | cons a _ ih => intro e m; cases m with
    | head => exact ⟨_, a⟩
    | tail _ m => exact ih e m

theorem Holds.finds_none {t : TreeTable} {k l : Val} {es : List Entry} (h : Holds t l es) (others : ∀ e ∈ es, Other t k e) : FindIn k l (.con 0 []) := by
  induction h with
  | nil => exact .none
  | cons a _ ih => exact .next _ _ _ (others _ (.head _) _ a) (ih fun e m => others e (.tail _ m))

theorem Holds.finds {t : TreeTable} {k l : Val} {before after : List Entry} {e : Entry} (h : Holds t l (before ++ e :: after)) (others : ∀ e ∈ before, Other t k e) (is : Is t k e.key) : ∃ item, Is t item e.item ∧ FindIn k l (.con 1 [item]) := by
  induction before generalizing l with
  | nil => cases h with
    | cons a _ => exact ⟨_, a.is, .here _ _ (a.key.same is)⟩
  | cons f before ih => cases h with
    | cons a h =>
      obtain ⟨item, i, f⟩ := ih h fun e m => others e (.tail _ m)
      exact ⟨item, i, .next _ _ _ (others _ (.head _) _ a) f⟩

/-! ### One more item -/

theorem add_ok {x : ListIndex} {es : List Entry} (h : Chains x es) (e : Entry) : (x.Add e.mark e.key e.item).ifReturns fun y => Chains y (e :: es) := by
  have few := h.few
  have size := h.size
  have ends := h.ends
  have start := h.start
  have p1 : (x._end + 1#32).toNat = x._end.toNat + 1 := place_add (k := 1) rfl (by omega) (by decide)
  have p2 : (x._end + 2#32).toNat = x._end.toNat + 2 := place_add (k := 2) rfl (by omega) (by decide)
  have p3 : (x._end + 3#32).toNat = x._end.toNat + 3 := place_add (k := 3) rfl (by omega) (by decide)
  have p4 : (x._end + 4#32).toNat = x._end.toNat + 4 := add_small _ 4 (by omega) (by decide)
  have last (a : Array (BitVec 32)) (small : a.size < 2 ^ 31) (old : ∀ p, p < x._end.toNat → a[p]? = x._entries[p]?) :
      (if x._end.toNat < a.size then
        if (x._end + 1#32).toNat < a.size then
          if (x._end + 2#32).toNat < a.size then
            if (e.mark &&& 1048575#32).toNat < x._newest.size then
              if (x._end + 3#32).toNat < a.size then
                .value {
                  _newest := x._newest.setIfInBounds (e.mark &&& 1048575#32).toNat x._end,
                  _entries := (((a.setIfInBounds x._end.toNat e.mark).setIfInBounds (x._end + 1#32).toNat e.key).setIfInBounds (x._end + 2#32).toNat e.item).setIfInBounds (x._end + 3#32).toNat (x._newest.getD (e.mark &&& 1048575#32).toNat 0#32),
                  _end := x._end + 4#32 }
              else .throws .indexOutOfRange
            else .throws .indexOutOfRange
          else .throws .indexOutOfRange
        else .throws .indexOutOfRange
      else .throws .indexOutOfRange : Outcome ListIndex).ifReturns fun y => Chains y (e :: es) := by
    rw [p1, p2, p3]
    split
    case isFalse => trivial
    split
    case isFalse => trivial
    split
    case isFalse => trivial
    split
    case isFalse => trivial
    rename_i i
    split
    case isFalse => trivial
    rename_i room
    refine ⟨by simp only [Array.size_setIfInBounds, p4]; omega, by simp only [p4]; omega, by simpa only [Array.size_setIfInBounds] using small, fun c p k => ?_⟩
    simp only [p4]
    have keep {q : Nat} {l : List Entry} (c : Chain x._entries x._end.toNat q l) : Chain ((((a.setIfInBounds x._end.toNat e.mark).setIfInBounds (x._end.toNat + 1) e.key).setIfInBounds (x._end.toNat + 2) e.item).setIfInBounds (x._end.toNat + 3) (x._newest.getD (e.mark &&& 1048575#32).toNat 0#32)) (x._end.toNat + 4) q l :=
      c.keep (by omega) fun p l => by
        rw [Array.getElem?_setIfInBounds_ne (by omega), Array.getElem?_setIfInBounds_ne (by omega), Array.getElem?_setIfInBounds_ne (by omega), Array.getElem?_setIfInBounds_ne (by omega)]; exact old p l
    by_cases same : c = chainOf e.mark
    · subst same
      rw [show chainOf e.mark = (e.mark &&& 1048575#32).toNat from rfl, Array.getElem?_setIfInBounds_self_of_lt i] at k
      cases k
      rw [List.filter_cons_of_pos (by simp)]
      refine .entry (next := x._newest.getD (e.mark &&& 1048575#32).toNat 0#32) (by omega) (Nat.le_refl _) ?_ ?_ ?_ ?_ (keep (h.chains _ _ (getElem?_of_getD i 0#32)))
      · rw [Array.getElem?_setIfInBounds_ne (by omega), Array.getElem?_setIfInBounds_ne (by omega), Array.getElem?_setIfInBounds_ne (by omega), Array.getElem?_setIfInBounds_self_of_lt (by omega)]
      · rw [Array.getElem?_setIfInBounds_ne (by omega), Array.getElem?_setIfInBounds_ne (by omega), Array.getElem?_setIfInBounds_self_of_lt (by simp only [Array.size_setIfInBounds]; omega)]
      · rw [Array.getElem?_setIfInBounds_ne (by omega), Array.getElem?_setIfInBounds_self_of_lt (by simp only [Array.size_setIfInBounds]; omega)]
      · rw [Array.getElem?_setIfInBounds_self_of_lt (by simp only [Array.size_setIfInBounds]; omega)]
    · dsimp only at k
      rw [Array.getElem?_setIfInBounds_ne (show (e.mark &&& 1048575#32).toNat ≠ c from fun q => same q.symm)] at k
      rw [List.filter_cons_of_neg (by simpa using fun q => same q.symm)]
      exact keep (h.chains _ _ k)
  simp only [ListIndex.Add]
  split
  · split; · trivial
    rename_i pos
    split; · trivial
    have all : (BitVec.ofNat 32 x._entries.size).toNat = x._entries.size := toNat_ofNat (by omega)
    rw [slt_zero] at pos
    have twice : (BitVec.ofNat 32 x._entries.size * 2#32).toNat = x._entries.size * 2 := by rw [BitVec.toNat_mul, all]; simp; omega
    simp only [decide_eq_true_eq, Nat.not_le, twice] at pos
    simp only [twice, all, BitVec.toNat_ofNat, Nat.zero_mod]
    exact last _ (by rw [(grown _).1]; exact pos) fun p l => by
      rw [getElem?_of_getD (a := x._entries) (by omega) 0#32]; exact (grown _).2 _ _ (getElem?_of_getD (by omega) 0#32)
  · exact last _ size fun _ _ => rfl

theorem indexOneMore_ok (tables : Tables T0 K D r) (ready : r._indexed ≠ 2147483648#32) {l : Val} {list : BitVec 32} (hl : Is r._trees l list) :
    (r.IndexOneMore list).ifReturns fun y => ∃ i x, y.2 = { r with _indexed := i, _index := x } ∧ Tables T0 K D y.2 ∧ i ≠ 2147483648#32 := by
  have good := tables.trees
  unfold Runner.IndexOneMore
  refine loop_ifReturns (fun x => ∃ l, Is r._trees l x) ⟨l, hl⟩ ?_
  rintro x ⟨l, is⟩
  unfold Runner.IndexOneMore.loop1
  have stays : ∃ i x, r = { r with _indexed := i, _index := x } ∧ Tables T0 K D r ∧ i ≠ 2147483648#32 := ⟨r._indexed, r._index, rfl, tables, ready⟩
  simp only [Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (tag_ok good is) fun a ha => ?_
  refine ite_ok (fun e => ?_) fun _ => stays
  obtain ⟨vs, rfl⟩ := ha 1 (by decide) e
  simp only [Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (branches_ok is) ?_
  rintro _ ⟨rfl, hn⟩
  refine ite_ok (fun e => ?_) fun _ => stays
  have two := two_branches hn e
  match vs, two with
  | [item, rest], _ =>
    simp only [Outcome.bind_ifReturns]
    refine Outcome.ifReturns_mono (branch_ok good is (j := 1#32) (by simp)) fun y hy => ?_
    refine ite_ok (fun e => ?_) fun _ => ⟨rest, hy⟩
    subst e
    simp only [Outcome.bind_ifReturns]
    refine Outcome.ifReturns_mono (branch_ok good is (j := 0#32) (by simp)) fun i hi => ?_
    refine Outcome.ifReturns_mono (head_ok (r := r) good hi) fun j hj => ?_
    refine Outcome.ifReturns_mono (head_ok (r := r) good hj) fun n hn => ?_
    refine Outcome.ifReturns_mono (markOfName_ok good hn) ?_
    rintro _ rfl
    obtain ⟨l', es, stand, holds, chains⟩ := tables.index
    have stand := stand.resolve_left fun h => ready h.1
    cases stand.same hy
    refine Outcome.ifReturns_mono (add_ok chains ⟨nameMark 0#32 ((item.part 0).part 0), n, i⟩) fun u hu => ?_
    have one : Stands r._trees item ⟨nameMark 0#32 ((item.part 0).part 0), n, i⟩ := ⟨hi, hn, rfl⟩
    refine ⟨x, u, rfl, ⟨tables.constants, tables.trees, tables.old, tables.answers, tables.stack, _, _, .inr is, .cons one holds, hu⟩, fun e => ?_⟩
    have := kind is
    cases this with
    | tree _ _ place => rw [e] at place; exact absurd place (by decide)

theorem index_ok (tables : Tables T0 K D r) {l : Val} {list : BitVec 32} (hl : Is r._trees l list) : (r.Index list).ifReturns fun u => ∃ i x, u = { r with _indexed := i, _index := x } ∧ Tables T0 K D u := by
  have good := tables.trees
  unfold Runner.Index
  have stays : ∃ i x, r = { r with _indexed := i, _index := x } ∧ Tables T0 K D r := ⟨r._indexed, r._index, rfl, tables⟩
  refine ite_ok (fun e => ?_) fun ready => ?_
  · simp only [Outcome.bind_ifReturns]
    refine Outcome.ifReturns_mono (tag_ok good hl) fun a ha => ?_
    refine ite_ok (fun z => ?_) fun _ => stays
    obtain ⟨vs, rfl⟩ := ha 0 (by decide) z
    simp only [Outcome.bind_ifReturns]
    refine Outcome.ifReturns_mono (branches_ok hl) ?_
    rintro _ ⟨rfl, hn⟩
    refine ⟨_, r._index, rfl, tables.constants, tables.trees, tables.old, tables.answers, tables.stack, ?_⟩
    dsimp only
    split
    · rename_i z
      have : vs = [] := List.eq_nil_of_length_eq_zero (by have := congrArg BitVec.toNat z; rw [toNat_ofNat (by omega)] at this; exact this)
      subst this
      obtain ⟨l', es, stand, holds, chains⟩ := tables.index
      rcases stand with ⟨_, rfl⟩ | stand
      · exact ⟨_, _, .inr hl, .nil, chains⟩
      · rw [e] at stand
        have := kind stand
        cases this with
        | small n few is => have := congrArg BitVec.toNat is; rw [not_toNat (by omega)] at this; simp at this; omega
        | large _ _ _ _ place => exact absurd place (by decide)
        | tree _ _ place => exact absurd place (by decide)
    · exact tables.index
  · refine loop_ifReturns (fun s => s.1 ≠ 2147483648#32 ∧ ∃ i x, { _code := s.2.2.1, _starts := s.2.2.2.1, _counts := s.2.2.2.2.1, _remembered := s.2.2.2.2.2.1, _constants := s.2.2.2.2.2.2.1, _trees := { _cells := s.2.2.2.2.2.2.2.1, _end := s.2.2.2.2.2.2.2.2.1, _slots := s.2.2.2.2.2.2.2.2.2.1, _count := s.2.2.2.2.2.2.2.2.2.2.1, _large := s.2.2.2.2.2.2.2.2.2.2.2.1 }, _answers := { _cells := s.2.2.2.2.2.2.2.2.2.2.2.2.1, _end := s.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _slots := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _count := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _recent := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 }, _indexed := s.1, _index := { _newest := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _entries := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _end := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 }, _stack := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _frame := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _top := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _at := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _result := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 } = { r with _indexed := i, _index := x } ∧ Tables T0 K D { _code := s.2.2.1, _starts := s.2.2.2.1, _counts := s.2.2.2.2.1, _remembered := s.2.2.2.2.2.1, _constants := s.2.2.2.2.2.2.1, _trees := { _cells := s.2.2.2.2.2.2.2.1, _end := s.2.2.2.2.2.2.2.2.1, _slots := s.2.2.2.2.2.2.2.2.2.1, _count := s.2.2.2.2.2.2.2.2.2.2.1, _large := s.2.2.2.2.2.2.2.2.2.2.2.1 }, _answers := { _cells := s.2.2.2.2.2.2.2.2.2.2.2.2.1, _end := s.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _slots := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _count := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _recent := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 }, _indexed := s.1, _index := { _newest := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _entries := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _end := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 }, _stack := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _frame := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _top := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _at := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _result := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 }) ⟨ready, stays⟩ ?_
    rintro s ⟨ready, i, x, same, tables⟩
    unfold Runner.Index.loop1
    refine ite_ok (fun _ => ⟨i, x, same, tables⟩) fun _ => ?_
    rw [Outcome.bind_ifReturns]
    have is : Is ({ _code := s.2.2.1, _starts := s.2.2.2.1, _counts := s.2.2.2.2.1, _remembered := s.2.2.2.2.2.1, _constants := s.2.2.2.2.2.2.1, _trees := { _cells := s.2.2.2.2.2.2.2.1, _end := s.2.2.2.2.2.2.2.2.1, _slots := s.2.2.2.2.2.2.2.2.2.1, _count := s.2.2.2.2.2.2.2.2.2.2.1, _large := s.2.2.2.2.2.2.2.2.2.2.2.1 }, _answers := { _cells := s.2.2.2.2.2.2.2.2.2.2.2.2.1, _end := s.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _slots := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _count := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _recent := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 }, _indexed := s.1, _index := { _newest := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _entries := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _end := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 }, _stack := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _frame := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _top := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _at := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _result := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 } : Runner)._trees l list := by rw [same]; exact hl
    refine Outcome.ifReturns_mono (indexOneMore_ok tables ready is) ?_
    rintro ⟨b, u⟩ ⟨j, y, e, tables', ready'⟩
    dsimp only at e tables'
    refine ⟨by rw [e]; exact ready', j, y, ?_, tables'⟩
    exact e.trans (congrArg (fun q : Runner => { q with _indexed := j, _index := y }) same)
end Loop

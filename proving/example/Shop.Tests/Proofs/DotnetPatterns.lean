-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import DotnetProofs

/-!
Proofs that come back again and again, each as one theorem. What is left to prove is what is special about the code: what one step does.
Start with the one whose first line says what your test says.
-/

namespace Dotnet

/-- To return a value is to return, and to return this one. The tactics for numbers look for the second form. -/
theorem is_value {α : Type} {x : Outcome α} {a : α} : x = .value a ↔ x.returns fun r => r = a := by
  cases x <;> simp

/-! ### Arrays

No array of .NET has 2^31 elements or more, so `a.size < 2147483648` may stand before any statement about an array. -/

theorem length_toNat {α : Type} (a : Array α) (small : a.size < 2147483648) : (BitVec.ofNat 32 a.size).toNat = a.size := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem length_toInt {α : Type} (a : Array α) (small : a.size < 2147483648) : (BitVec.ofNat 32 a.size).toInt = a.size := by
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [length_toNat a small]; omega), length_toNat a small]

/-- The number after a small one. -/
theorem next_toNat (i : BitVec 32) (small : i.toNat < 2147483648) : (i + 1#32).toNat = i.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]

/-- The test of a loop with an index of type `int`. -/
theorem slt_small (i n : BitVec 32) (hi : i.toNat < 2147483648) (hn : n.toNat < 2147483648) : i.slt n = decide (i.toNat < n.toNat) := by
  rw [Bool.eq_iff_iff, BitVec.slt_iff_toInt_lt, decide_eq_true_eq, BitVec.toInt_eq_toNat_of_lt (by omega), BitVec.toInt_eq_toNat_of_lt (by omega)]
  omega

/-- The test of `for (int i = 0; i < a.Length; i++)` at an element, and after the last one. -/
theorem index_within {α : Type} (a : Array α) (small : a.size < 2147483648) (i : BitVec 32) (h : i.toNat < a.size) : i.slt (BitVec.ofNat 32 a.size) = true := by
  rw [slt_small i _ (by omega) (by rw [length_toNat a small]; exact small), length_toNat a small]; exact decide_eq_true h
theorem index_at_end {α : Type} (a : Array α) (small : a.size < 2147483648) (i : BitVec 32) (h : i.toNat = a.size) : i.slt (BitVec.ofNat 32 a.size) = false := by
  rw [slt_small i _ (by omega) (by rw [length_toNat a small]; exact small), length_toNat a small]; exact decide_eq_false (by omega)

theorem getD_eq {α : Type} (a : Array α) (i : Nat) (d : α) (h : i < a.size) : a.getD i d = a[i] := by
  simp [Array.getD, h]

/-- The first `n + 1` elements are the first `n` and the next one. -/
theorem first_and_next {α : Type} (a : Array α) (n : Nat) (h : n < a.size) (d : α) : a.toList.take (n + 1) = a.toList.take n ++ [a.getD n d] := by
  rw [List.take_succ_eq_append_getElem (by simpa using h), getD_eq a n d h]
  rfl

/-- The first `n + 1` elements after number `n` was written. -/
theorem first_and_written {α : Type} (a : Array α) (n : Nat) (h : n < a.size) (x : α) : (a.setIfInBounds n x).toList.take (n + 1) = a.toList.take n ++ [x] := by
  rw [List.take_succ_eq_append_getElem (by simpa using h)]
  simp [List.take_set_of_le]

/-- **A loop over the first `n` elements of an array is a fold.** `for (int i = 0; i < n; i++) s = f(s, a[i])` -/
theorem loop_over_first {α σ β : Type} (a : Array α) (n : Nat) (within : n ≤ a.size) (small : n < 2147483648) (d : α) (f : σ → α → σ) (g : σ → β)
    {round : BitVec 32 × σ → Outcome (Step (BitVec 32 × σ) β)} {start : σ}
    (step : ∀ i s, i.toNat < n → round (i, s) = .value (.next (i + 1#32, f s (a.getD i.toNat d))))
    (last : ∀ i s, i.toNat = n → round (i, s) = .value (.done (g s))) :
    loop round (0#32, start) = .value (g ((a.toList.take n).foldl f start)) := by
  have all := loop_returns (round := round) (start := (0#32, start)) (claim := fun r => r = g ((a.toList.take n).foldl f start))
    (fun s => s.1.toNat ≤ n ∧ s.2 = (a.toList.take s.1.toNat).foldl f start) (fun s => n - s.1.toNat)
    ⟨Nat.zero_le _, rfl⟩ ?_
  · obtain ⟨r, got, rfl⟩ := (Outcome.returns_iff ..).mp all
    exact got
  · rintro ⟨i, s⟩ ⟨before, so_far⟩
    simp only [] at before so_far
    by_cases h : i.toNat < n
    · rw [step i s h]
      have next := next_toNat i (by omega)
      simp only [Outcome.value_returns, next]
      refine ⟨⟨h, ?_⟩, by omega⟩
      rw [first_and_next a _ (by omega) d, List.foldl_append, ← so_far]
      rfl
    · have : i.toNat = n := by omega
      rw [last i s this]
      simp only [Outcome.value_returns, so_far, this]

/-- **A loop over a whole array is a fold.** `for (int i = 0; i < a.Length; i++) s = f(s, a[i])` and `foreach (x in a) s = f(s, x)` -/
theorem loop_over_array {α σ β : Type} (a : Array α) (small : a.size < 2147483648) (d : α) (f : σ → α → σ) (g : σ → β)
    {round : BitVec 32 × σ → Outcome (Step (BitVec 32 × σ) β)} {start : σ}
    (step : ∀ i s, i.toNat < a.size → round (i, s) = .value (.next (i + 1#32, f s (a.getD i.toNat d))))
    (last : ∀ i s, i.toNat = a.size → round (i, s) = .value (.done (g s))) :
    loop round (0#32, start) = .value (g (a.toList.foldl f start)) := by
  rw [loop_over_first a a.size (Nat.le_refl _) small d f g step last, List.take_of_length_le (Nat.le_of_eq Array.length_toList)]

/-- **A loop over what is left of an array from one element on is a fold.** `for (int i = k; i < a.Length; i++) s = f(s, a[i])` -/
theorem loop_over_rest {α σ β : Type} (a : Array α) (small : a.size < 2147483648) (d : α) (f : σ → α → σ) (g : σ → β)
    {round : BitVec 32 × σ → Outcome (Step (BitVec 32 × σ) β)} (k : Nat) (within : k ≤ a.size) (start : σ)
    (step : ∀ i s, i.toNat < a.size → round (i, s) = .value (.next (i + 1#32, f s (a.getD i.toNat d))))
    (last : ∀ i s, i.toNat = a.size → round (i, s) = .value (.done (g s))) :
    loop round (BitVec.ofNat 32 k, start) = .value (g ((a.toList.drop k).foldl f start)) := by
  have rest : ∀ n i s, a.size - i.toNat = n → i.toNat ≤ a.size → loop round (i, s) = .value (g ((a.toList.drop i.toNat).foldl f s)) := by
    intro n
    induction n with
    | zero =>
      intro i s left within
      rw [loop_eq, last i s (by omega), List.drop_eq_nil_of_le (by simp; omega)]
      rfl
    | succ n ih =>
      intro i s left within
      have more : i.toNat < a.size := by omega
      have next := next_toNat i (by omega)
      rw [loop_eq, step i s more, List.drop_eq_getElem_cons (by simpa using more), getD_eq a _ d more]
      simp only [Outcome.value_bind, List.foldl_cons, Array.getElem_toList]
      rw [ih (i + 1#32) _ (by omega) (by omega), next]
  have here : (BitVec.ofNat 32 k).toNat = k := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [rest _ _ start rfl (by omega), here]

/-- Two folds over the same elements stay together when one step keeps them so. -/
theorem folds_belong {α σ τ : Type} (belong : σ → τ → Prop) {f : σ → α → σ} {g : τ → α → τ} (step : ∀ s t x, belong s t → belong (f s x) (g t x))
    (xs : List α) {s : σ} {t : τ} (before : belong s t) : belong (xs.foldl f s) (xs.foldl g t) := by
  induction xs generalizing s t with
  | nil => exact before
  | cons x rest ih => exact ih (step s t x before)
/-- The same, when both build up the same. -/
theorem folds_same {α σ : Type} {f g : σ → α → σ} (step : ∀ s x, f s x = g s x) (xs : List α) {s t : σ} (before : s = t) : xs.foldl f s = xs.foldl g t :=
  folds_belong Eq (fun s t x h => by rw [h, step]) xs before

theorem getD_first {α : Type} (x d : α) (rest : List α) : (Array.mk (x :: rest)).getD 0 d = x := rfl
theorem not_empty {α : Type} (x : α) (rest : List α) (small : (Array.mk (x :: rest)).size < 2147483648) : (BitVec.ofNat 32 (Array.mk (x :: rest)).size = 0#32) = False := by
  refine eq_false fun h => ?_
  have := congrArg BitVec.toNat h; rw [length_toNat _ small] at this; simp at this

/-- One round of a loop over an array is what the fold does, and after the last element the loop is left. -/
macro "round_of_fold" round:ident : tactic => `(tactic|
  (intro i s h
   simp (disch := assumption) only [$round:ident, index_within, index_at_end, h, Nat.lt_irrefl, ite_true, ite_false, reduceCtorEq, Bool.false_eq_true]))

/-- Puts folds in the place of loops, with the theorems that say which fold each loop is. What is left of an array after its first element is known when the array is written out. -/
macro "as_folds" "[" loops:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  ((try simp (disch := first | assumption | simp) only [$loops,*])
   <;> (try simp (disch := assumption) only [not_empty])
   <;> (try simp only [List.size_toArray, List.length_nil, List.length_cons, BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_lt_succ, Nat.lt_irrefl, ite_true, ite_false, List.drop_zero, List.drop_succ_cons,
     List.foldl_cons, List.foldl_nil, getD_first, Outcome.value_bind, Outcome.throws_bind, Outcome.value.injEq])))

/-- **Adding one for each hit counts them.** `foreach (x in a) if (hit(x)) count++;` An array has fewer than 2^31 elements, so the count cannot run over. -/
theorem fold_counts {α : Type} (hit : α → Bool) (xs : List α) (start : BitVec 32) (small : start.toNat + xs.length < 4294967296) :
    (xs.foldl (fun count x => if hit x then count + 1#32 else count) start).toNat = start.toNat + xs.countP hit := by
  induction xs generalizing start with
  | nil => simp
  | cons x rest ih =>
    simp only [List.length_cons] at small
    have next : (start + 1#32).toNat = start.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    rw [List.foldl_cons, List.countP_cons]
    split
    · rw [ih _ (by omega), next]; omega
    · rw [ih _ (by omega)]; omega

/-- What comes after some calls, one after the other, each on what the one before has left: an object, or the sum so far. If one of them throws, that is the end. -/
def afterCalls {σ ι : Type} (call : σ → ι → Outcome σ) : σ → List ι → Outcome σ
  | s, [] => .value s
  | s, x :: rest => (call s x).bind fun s => afterCalls call s rest

/-- The calls of one list after those of another. -/
theorem afterCalls_append {σ ι : Type} (call : σ → ι → Outcome σ) (s : σ) (first second : List ι) :
    afterCalls call s (first ++ second) = (afterCalls call s first).bind fun s => afterCalls call s second := by
  induction first generalizing s with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.cons_append, afterCalls]
    cases call s x with
    | value s => exact ih s
    | throws e => rfl
    | unfinished => rfl

/-- **A loop over a whole array, when a step can throw,** is these steps one after the other. `foreach (decimal x in a) s = checked(s + x)` -/
theorem loop_over_array_that_may_throw {α σ β : Type} (a : Array α) (small : a.size < 2147483648) (d : α) (f : σ → α → Outcome σ) (g : σ → β)
    {round : BitVec 32 × σ → Outcome (Step (BitVec 32 × σ) β)} {start : σ}
    (step : ∀ i s, i.toNat < a.size → round (i, s) = (f s (a.getD i.toNat d)).bind fun s => .value (.next (i + 1#32, s)))
    (last : ∀ i s, i.toNat = a.size → round (i, s) = .value (.done (g s))) :
    loop round (0#32, start) = (afterCalls f start a.toList).bind fun s => .value (g s) := by
  have rest : ∀ n i s, a.size - i.toNat = n → i.toNat ≤ a.size → loop round (i, s) = (afterCalls f s (a.toList.drop i.toNat)).bind fun s => .value (g s) := by
    intro n
    induction n with
    | zero =>
      intro i s left within
      rw [loop_eq, last i s (by omega), List.drop_eq_nil_of_le (by simp; omega)]
      rfl
    | succ n ih =>
      intro i s left within
      have more : i.toNat < a.size := by omega
      have next := next_toNat i (by omega)
      rw [loop_eq, step i s more, List.drop_eq_getElem_cons (by simpa using more), getD_eq a _ d more]
      simp only [afterCalls, Array.getElem_toList]
      cases f s a[i.toNat] with
      | value s => simp only [Outcome.value_bind]; rw [ih (i + 1#32) s (by omega) (by omega), next]
      | throws e => rfl
      | unfinished => rfl
  exact rest _ 0#32 start rfl (Nat.zero_le _)

/-- **The order does not matter**, when it does not matter for two neighbours. -/
theorem fold_any_order {α σ : Type} (f : σ → α → σ) (swap : ∀ s x y, f (f s x) y = f (f s y) x) {a b : List α} (same : a.Perm b) (s : σ) :
    a.foldl f s = b.foldl f s := by
  induction same generalizing s with
  | nil => rfl
  | cons x _ ih => exact ih _
  | swap x y l => simp only [List.foldl_cons, swap]
  | trans _ _ one two => rw [one, two]

/-! ### Every case -/

/-- Whether something is true of the 2 ^ k numbers from a first one on. -/
def everyFrom (p : Nat → Bool) : Nat → Nat → Bool
  | 0, first => p first
  | k + 1, first => everyFrom p k first && everyFrom p k (first + 2 ^ k)

theorem everyFrom_sound (p : Nat → Bool) (k first : Nat) (all : everyFrom p k first = true) (n : Nat) (from_ : first ≤ n) (before : n < first + 2 ^ k) : p n = true := by
  induction k generalizing first with
  | zero => rw [show n = first by rw [Nat.pow_zero] at before; omega]; exact all
  | succ k ih =>
    rw [Nat.pow_succ] at before
    simp only [everyFrom, Bool.and_eq_true] at all
    by_cases h : n < first + 2 ^ k
    · exact ih first all.1 from_ h
    · exact ih _ all.2 (by omega) (by omega)

/-- **A claim about a number between two limits, by looking at every one of them.** The kernel does it, which is fast enough for some ten thousand. -/
theorem every_case {w : Nat} (claim : BitVec w → Outcome Bool) (low : Int) (count k : Nat) (enough : count ≤ 2 ^ k)
    (all : everyFrom (fun n => Nat.ble count n || (match claim (BitVec.ofInt w (low + n)) with | .value true => true | _ => false)) k 0 = true)
    (x : BitVec w) (least : low ≤ x.toInt) (most : x.toInt < low + count) : claim x = .value true := by
  have here := everyFrom_sound _ k 0 all (x.toInt - low).toNat (Nat.zero_le _) (by omega)
  have same : BitVec.ofInt w (low + ((x.toInt - low).toNat : Nat)) = x := by
    rw [show low + ((x.toInt - low).toNat : Int) = x.toInt by omega, BitVec.ofInt_toInt]
  have small : Nat.ble count (x.toInt - low).toNat = false := by
    rw [← Bool.not_eq_true, Nat.ble_eq]; omega
  rw [same, small, Bool.false_or] at here
  split at here
  · next h => exact h
  · cases here

/-- The same for a number without a sign. -/
theorem every_case_unsigned {w : Nat} (claim : BitVec w → Outcome Bool) (low count k : Nat) (enough : count ≤ 2 ^ k)
    (all : everyFrom (fun n => Nat.ble count n || (match claim (BitVec.ofNat w (low + n)) with | .value true => true | _ => false)) k 0 = true)
    (x : BitVec w) (least : low ≤ x.toNat) (most : x.toNat < low + count) : claim x = .value true := by
  have here := everyFrom_sound _ k 0 all (x.toNat - low) (Nat.zero_le _) (by omega)
  have small : Nat.ble count (x.toNat - low) = false := by
    rw [← Bool.not_eq_true, Nat.ble_eq]; omega
  rw [show low + (x.toNat - low) = x.toNat by omega, BitVec.ofNat_toNat, BitVec.setWidth_eq, small, Bool.false_or] at here
  split at here
  · next h => exact h
  · cases here

/-! ### An object, and any number of calls -/

/-- **A rule holds after any sequence of calls**, if each call keeps it. -/
theorem rule_after_calls {σ ι : Type} (call : σ → ι → Outcome σ) (rule : σ → Prop)
    (keeps : ∀ s x, rule s → (call s x).ifReturns rule) (s : σ) (before : rule s) (calls : List ι) :
    (afterCalls call s calls).ifReturns rule := by
  induction calls generalizing s with
  | nil => simpa only [afterCalls, Outcome.value_ifReturns] using before
  | cons x rest ih =>
    simp only [afterCalls, Outcome.bind_ifReturns]
    exact Outcome.ifReturns_mono (keeps s x before) fun s => ih s

/-- **Any number of rounds come to an end**, each with what the one before has left, and none of them throws, if there is a rule that is true at the beginning, and that a round
keeps. The rule is a condition of the program, as `s => s.Count <= s.Capacity`. -/
theorem rounds_return {σ ι : Type} (start : Outcome σ) (round : σ → ι → Outcome σ) (rule : σ → Outcome Bool)
    (first : start.bind rule = .value true) (keeps : ∀ s x, rule s = .value true → (round s x).bind rule = .value true) (rounds : List ι) :
    (start.bind fun s => afterCalls round s rounds).returns fun _ => True := by
  have all : ∀ rounds s, rule s = .value true → (afterCalls round s rounds).returns fun _ => True := by
    intro rounds
    induction rounds with
    | nil => intro s _; exact True.intro
    | cons x rest ih =>
      intro s now
      have next := keeps s x now
      simp only [afterCalls]
      cases h : round s x with
      | value t => rw [h] at next; exact ih t next
      | throws e => rw [h] at next; cases next
      | unfinished => rw [h] at next; cases next
  cases start with
  | value s => exact all rounds s first
  | throws e => cases first
  | unfinished => cases first

/-- The same for an object with a list in it that grows. No list of .NET has 2^31 elements or more, so the claim is about fewer rounds than that, and the rule knows how many there were. -/
theorem rounds_return_sized {σ ι : Type} (start : Outcome σ) (round : σ → ι → Outcome σ) (rule : Nat → σ → Prop)
    (first : start.returns (rule 0)) (keeps : ∀ n s x, n + 1 < 2147483648 → rule n s → (round s x).returns (rule (n + 1))) (rounds : List ι)
    (few : rounds.length < 2147483648) : (start.bind fun s => afterCalls round s rounds).returns fun _ => True := by
  have all : ∀ rounds n s, n + rounds.length < 2147483648 → rule n s → (afterCalls round s rounds).returns fun _ => True := by
    intro rounds
    induction rounds with
    | nil => intro n s _ _; exact True.intro
    | cons x rest ih =>
      intro n s few now
      simp only [List.length_cons] at few
      have next := keeps n s x (by omega) now
      simp only [afterCalls]
      cases h : round s x with
      | value t => rw [h] at next; exact ih (n + 1) t (by omega) next
      | throws e => rw [h] at next; exact next.elim
      | unfinished => rw [h] at next; exact next.elim
  cases start with
  | value s => exact all rounds 0 s (by omega) first
  | throws e => exact first.elim
  | unfinished => exact first.elim

/-- **What an object keeps up to date is what one would calculate afresh** from everything it was given. `history` is what it was given, the last first. -/
theorem kept_equals_afresh {σ ι β : Type} (call : σ → ι → Outcome σ) (read : σ → β) (afresh : List ι → β) (belong : σ → List ι → Prop)
    (keeps : ∀ s h x, belong s h → (call s x).ifReturns fun s => belong s (x :: h))
    (reads : ∀ s h, belong s h → read s = afresh h)
    (s : σ) (h : List ι) (before : belong s h) (calls : List ι) :
    (afterCalls call s calls).ifReturns fun s => read s = afresh (calls.reverse ++ h) := by
  induction calls generalizing s h with
  | nil => simpa only [afterCalls, Outcome.value_ifReturns, List.reverse_nil, List.nil_append] using reads s h before
  | cons x rest ih =>
    simp only [afterCalls, Outcome.bind_ifReturns, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact Outcome.ifReturns_mono (keeps s h x before) fun s now => ih s _ now

/-! ### Two ways to do the same -/

/-- What some calls return, one after the other, each on what the one before has left. -/
def outputs {σ ι β : Type} (call : σ → ι → Outcome (β × σ)) : σ → List ι → Outcome (List β)
  | _, [] => .value []
  | s, x :: rest => (call s x).bind fun r => (outputs call r.2 rest).bind fun later => .value (r.1 :: later)

/-- **The fast one gives the same as the simple one**, on every sequence of inputs, if one step does on states that belong together. -/
theorem same_outputs {σ τ ι β : Type} (fast : σ → ι → Outcome (β × σ)) (simple : τ → ι → Outcome (β × τ)) (belong : σ → τ → Prop)
    (step : ∀ s t x, belong s t →
      (∃ e, fast s x = .throws e ∧ simple t x = .throws e) ∨ ∃ b s' t', fast s x = .value (b, s') ∧ simple t x = .value (b, t') ∧ belong s' t')
    (s : σ) (t : τ) (before : belong s t) (inputs : List ι) : outputs fast s inputs = outputs simple t inputs := by
  induction inputs generalizing s t with
  | nil => rfl
  | cons x rest ih =>
    rcases step s t x before with ⟨e, one, two⟩ | ⟨b, s', t', one, two, after⟩
    · simp only [outputs, one, two, Outcome.bind]
    · simp only [outputs, one, two, Outcome.bind, ih s' t' after]

/-! ### The first part of the input gives the first part of the output

What a test with "calculate again after each new element" looks for: no result may change when more input comes. Written `r.toList <+: q.toList`, "`r` is how `q` begins".
A method that calls others keeps it when each of them does: `two_bind` with the theorem of each call. A loop is followed for both inputs at once: `loop_and_longer`,
`loop_beside` for one that ends in the same round, and `loop_alone` for what the longer input still does afterwards. `side_ways` makes one goal of each fact at the end of a
round, `side_fact` closes those about sizes, numbers and first elements. -/

theorem Outcome.ifReturns_value {α} {x : Outcome α} {c : α → Prop} : x.ifReturns c ↔ ∀ a, x = .value a → c a := by
  cases x <;> simp [Outcome.ifReturns]

/-- **Two loops side by side, and then the longer one alone.** `belong` is what holds of the variables of both before each round, `after` what holds of the
result of the short one and the variables of the long one from then on. -/
theorem loop_and_longer {σ τ β γ : Type} {short : σ → Outcome (Step σ β)} {long : τ → Outcome (Step τ γ)} {s : σ} {t : τ} {claim : β → γ → Prop}
    (belong : σ → τ → Prop) (after : β → τ → Prop) (before : belong s t)
    (both : ∀ s t, belong s t → (short s).ifReturns fun x => (long t).ifReturns fun y =>
      (∀ s', x = .next s' → ∀ t', y = .next t' → belong s' t') ∧ (∀ s', x = .next s' → ∀ c, y = .done c → False) ∧ ∀ b, x = .done b → after b t)
    (alone : ∀ b t, after b t → (long t).ifReturns fun y => (∀ t', y = .next t' → after b t') ∧ ∀ c, y = .done c → claim b c) :
    (loop short s).ifReturns fun b => (loop long t).ifReturns fun c => claim b c := by
  have rest : ∀ b t, after b t → (loop long t).ifReturns fun c => claim b c := fun b t h =>
    loop_ifReturns (after b) h fun t h => Outcome.ifReturns_mono (alone b t h) fun y h => by
      cases y with
      | next t => exact h.1 t rfl
      | done c => exact h.2 c rfl
  have pair : ∀ n s t, belong s t → (rounds n short s).ifReturns fun b => (loop long t).ifReturns fun c => claim b c := by
    intro n
    induction n with
    | zero => intros; simp [rounds, Outcome.ifReturns]
    | succ n ih =>
      intro s t h
      simp only [rounds, Outcome.bind_ifReturns]
      refine Outcome.ifReturns_mono (both s t h) ?_
      rintro (s | b) h
      · simp only []
        rw [Outcome.ifReturns_value]
        intro b gives
        rw [loop_eq, Outcome.bind_ifReturns]
        refine Outcome.ifReturns_mono h ?_
        rintro (t | c) h
        · exact Outcome.ifReturns_value.mp (ih s t (h.1 s rfl t rfl)) b gives
        · exact (h.2.1 s rfl c rfl).elim
      · simp only [Outcome.value_ifReturns]
        cases e : long t with
        | value y => rw [e] at h; exact rest b t (h.2.2 b rfl)
        | throws x => rw [loop_eq, e]; trivial
        | unfinished => rw [loop_eq, e]; trivial
  by_cases h : ∃ n, (rounds n short s).ended
  · obtain ⟨n, h⟩ := h
    rw [loop_of_rounds n h]; exact pair n s t before
  · rw [loop_forever h]; simp [Outcome.ifReturns]

/-- **Two loops that end in the same round.** -/
theorem loop_beside {σ τ β γ : Type} {one : σ → Outcome (Step σ β)} {two : τ → Outcome (Step τ γ)} {s : σ} {t : τ} {claim : β → γ → Prop}
    (belong : σ → τ → Prop) (before : belong s t)
    (both : ∀ s t, belong s t → (one s).ifReturns fun x => (two t).ifReturns fun y =>
      (∀ s', x = .next s' → ∀ t', y = .next t' → belong s' t') ∧ (∀ s', x = .next s' → ∀ c, y = .done c → False) ∧
      (∀ b, x = .done b → ∀ t', y = .next t' → False) ∧ ∀ b, x = .done b → ∀ c, y = .done c → claim b c) :
    (loop one s).ifReturns fun b => (loop two t).ifReturns fun c => claim b c := by
  refine loop_and_longer (after := fun b t => (two t).ifReturns fun y => (∀ t', y = .next t' → False) ∧ ∀ c, y = .done c → claim b c) belong before ?_ ?_
  · intro s t h
    refine Outcome.ifReturns_mono (both s t h) fun x h => Outcome.ifReturns_mono h fun y all => ⟨all.1, all.2.1, fun b e => ?_⟩
    exact Outcome.ifReturns_mono h fun y h => ⟨h.2.2.1 b e, h.2.2.2 b e⟩
  · intro b t h
    exact Outcome.ifReturns_mono h fun y h => ⟨fun t' e => (h.1 t' e).elim, h.2⟩

/-- One loop, with what holds of its variables before each round. -/
theorem loop_alone {σ β : Type} {round : σ → Outcome (Step σ β)} {s : σ} {claim : β → Prop} (always : σ → Prop) (before : always s)
    (each : ∀ s, always s → (round s).ifReturns fun y => (∀ t, y = .next t → always t) ∧ ∀ c, y = .done c → claim c) : (loop round s).ifReturns claim :=
  loop_ifReturns always before fun s h => Outcome.ifReturns_mono (each s h) fun y h => by
    cases y with
    | next t => exact h.1 t rfl
    | done c => exact h.2 c rfl
theorem first_size {α : Type} {b a : Array α} (h : b.toList <+: a.toList) : b.size ≤ a.size := h.length_le
theorem first_getD {α : Type} {b a : Array α} (h : b.toList <+: a.toList) (i : Nat) (d : α) (within : i < b.size) : b.getD i d = a.getD i d := by
  rw [getD_eq b i d within, getD_eq a i d (Nat.lt_of_lt_of_le within (first_size h))]
  have := h.getElem (i := i) (by simpa using within)
  simpa only [Array.getElem_toList] using this
theorem first_same {α : Type} {b a : Array α} (h : b.toList <+: a.toList) (size : b.size = a.size) : b = a := by
  have := h.eq_of_length (by simpa using size)
  exact Array.toList_inj.mp this
theorem first_push {α : Type} {b a : Array α} (h : b.toList <+: a.toList) (size : b.size = a.size) (x : α) : (b.push x).toList <+: (a.push x).toList := by
  rw [first_same h size]; exact List.prefix_refl _
theorem first_push_long {α : Type} {b a : Array α} (h : b.toList <+: a.toList) (x : α) : b.toList <+: (a.push x).toList := by
  rw [Array.toList_push]; exact h.trans (List.prefix_append _ _)
theorem first_set {α : Type} {b a : Array α} (h : b.toList <+: a.toList) (i : Nat) (x : α) : (b.setIfInBounds i x).toList <+: (a.setIfInBounds i x).toList := by
  obtain ⟨rest, h⟩ := h
  rw [Array.toList_setIfInBounds, Array.toList_setIfInBounds, ← h]
  by_cases within : i < b.toList.length
  · rw [List.set_append_left _ _ within]; exact List.prefix_append _ _
  · rw [List.set_append_right _ _ (by omega), List.set_eq_of_length_le (by omega)]; exact List.prefix_append _ _
theorem first_set_long {α : Type} {b a : Array α} (h : b.toList <+: a.toList) (i : Nat) (x : α) (after : b.size ≤ i) : b.toList <+: (a.setIfInBounds i x).toList := by
  have := first_set h i x
  rwa [Array.setIfInBounds_eq_of_size_le after] at this
theorem first_replicate {α : Type} {n m : Nat} (h : n ≤ m) (x : α) : (Array.replicate n x).toList <+: (Array.replicate m x).toList := by
  rw [Array.toList_replicate, Array.toList_replicate, show m = n + (m - n) by omega, ← List.replicate_append_replicate]; exact List.prefix_append _ _
theorem first_extract {α : Type} (a : Array α) (n : Nat) : (a.extract 0 n).toList <+: a.toList := by
  simpa using List.take_prefix n a.toList
theorem two_bind {α β γ δ : Type} {x : Outcome α} {y : Outcome β} {f : α → Outcome γ} {g : β → Outcome δ} {middle : α → β → Prop} {claim : γ → δ → Prop}
    (first : x.ifReturns fun a => y.ifReturns fun b => middle a b) (then_ : ∀ a b, middle a b → (f a).ifReturns fun c => (g b).ifReturns fun d => claim c d) :
    (x.bind f).ifReturns fun c => (y.bind g).ifReturns fun d => claim c d := by
  rw [Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono first fun a h => ?_
  rw [Outcome.ifReturns_value]
  intro c gives
  rw [Outcome.bind_ifReturns]
  exact Outcome.ifReturns_mono h fun b m => Outcome.ifReturns_value.mp (then_ a b m) c gives
theorem two_weaker {α β : Type} {x : Outcome α} {y : Outcome β} {one two : α → β → Prop}
    (h : x.ifReturns fun a => y.ifReturns fun b => one a b) (weaker : ∀ a b, one a b → two a b) : x.ifReturns fun a => y.ifReturns fun b => two a b :=
  Outcome.ifReturns_mono h fun a h => Outcome.ifReturns_mono h (weaker a)
theorem size_set {α : Type} (a : Array α) (i : Nat) (x : α) : (a.setIfInBounds i x).size = a.size := Array.size_setIfInBounds ..

/-- What is known about sizes and numbers, for the rounds of two runs. -/
macro "side_numbers" : tactic => `(tactic|
  first
  | omega
  | (simp only [size_set, Array.size_push, List.size_toArray, List.length_nil, Array.size_replicate, Array.size_extract, Array.size_empty, BitVec.slt_iff_toInt_lt, BitVec.ult_iff_toNat_lt, BitVec.toInt_eq_toNat_cond, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_mul,
      Bool.not_eq_true, decide_eq_true_eq, decide_eq_false_iff_not, ← BitVec.toNat_inj, slt_no, ult_no, Bool.false_eq_true, Bool.true_eq_false, not_true_eq_false, not_false_eq_true, Nat.reducePow, Nat.reduceMod] at * <;> omega))

syntax "side_arrays" : tactic
macro_rules | `(tactic| side_arrays) => `(tactic|
  first
  | assumption
  | exact List.prefix_refl _
  | exact List.nil_prefix
  | exact first_push (by side_arrays) (by side_numbers) _
  | exact first_set (by side_arrays) _ _
  | exact first_set_long (by side_arrays) _ _ (by side_numbers)
  | exact first_push_long (by side_arrays) _
  | exact first_replicate (by side_numbers) _)

theorem returns_when {α : Type} {x : Outcome α} {p : Prop} {q : α → Prop} : (x.ifReturns fun a => p → q a) ↔ (p → x.ifReturns q) := by
  cases x <;> simp
theorem returns_ways {α : Type} {x : Outcome α} {c : Prop} {p q : α → Prop} :
    (x.ifReturns fun a => (c → p a) ∧ (¬c → q a)) ↔ (c → x.ifReturns p) ∧ (¬c → x.ifReturns q) := by
  by_cases h : c <;> simp [h]
theorem returns_true {α : Type} {x : Outcome α} : (x.ifReturns fun _ => True) ↔ True := by
  cases x <;> simp

theorem returns_if {α : Type} (c : Prop) [Decidable c] (x y : Outcome α) (p : α → Prop) :
    (if c then x else y).ifReturns p ↔ (c → x.ifReturns p) ∧ (¬c → y.ifReturns p) := by
  split <;> simp_all

/-- Every way through a round, one goal for each fact that is left to show. -/
macro "side_ways" : tactic => `(tactic|
  (try simp only [returns_if, returns_ways, Outcome.bind_ifReturns, Outcome.value_ifReturns, Outcome.throws_ifReturns, returns_when, Step.next.injEq, Step.done.injEq, reduceCtorEq, false_implies, forall_eq', forall_eq, returns_true, implies_true, and_true, true_and]
   repeat' (first | intro _ | refine And.intro ?_ ?_ | exact True.intro)))
/-- One of the ways that cannot happen, or a fact about sizes, numbers or the first elements. -/
macro "side_fact" : tactic => `(tactic| first | rfl | assumption | side_numbers | side_arrays | (exfalso; side_numbers))

end Dotnet

-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Calculus

/-! When may an answer that was kept be given again? A computation looks things up one at a time, and
what it looks up next may depend on what it has found. If everything it read is still the same, it gives
the same answer. Nothing less will do for a checker that knows only what was read and what came out. -/

namespace Reuse

/-- A computation that asks for values by key. -/
inductive Asks (K V A : Type) where
  | done (a : A)
  | read (k : K) (next : V → Asks K V A)

namespace Asks

variable {K V A : Type}

def answer (look : K → V) : Asks K V A → A
  | done a => a
  | read k next => answer look (next (look k))

/-- What was read, in order, with what was found. -/
def trace (look : K → V) : Asks K V A → List (K × V)
  | done _ => []
  | read k next => (k, look k) :: trace look (next (look k))

/-- **The rule for kept answers.** -/
theorem kept {look now : K → V} : ∀ q : Asks K V A, (∀ p ∈ q.trace look, now p.1 = p.2) →
    q.answer now = q.answer look ∧ q.trace now = q.trace look
  | done _, _ => ⟨rfl, rfl⟩
  | read k next, h => by
    have hk : now k = look k := h (k, look k) List.mem_cons_self
    have ih := kept (next (look k)) fun p hp => h p (List.mem_cons_of_mem _ hp)
    simp only [answer, trace, hk, ih, and_self]

/-- Asks for the listed keys, and gives `a` if it finds the listed values and `b` if not. -/
def replay [DecidableEq V] (a b : A) : List (K × V) → Asks K V A
  | [] => done a
  | (k, v) :: rest => read k fun w => if w = v then replay a b rest else done b

theorem replay_same [DecidableEq V] {a b : A} {look : K → V} : ∀ {t : List (K × V)}, (∀ p ∈ t, look p.1 = p.2) →
    (replay a b t).answer look = a ∧ (replay a b t).trace look = t
  | [], _ => ⟨rfl, rfl⟩
  | (k, v) :: rest, h => by
    have hk : look k = v := h (k, v) (by simp)
    have ih := replay_same (a := a) (b := b) (t := rest) fun p hp => h p (by simp [hp])
    simp only [replay, answer, trace, hk, ite_true, ih, and_self]

theorem replay_other [DecidableEq V] {a b : A} {now : K → V} : ∀ {t : List (K × V)}, (∃ p ∈ t, now p.1 ≠ p.2) →
    (replay a b t).answer now = b
  | [], h => by obtain ⟨_, hp, _⟩ := h; cases hp
  | (k, v) :: rest, h => by
    by_cases hk : now k = v
    · simp only [replay, answer, hk, ite_true]
      obtain ⟨p, hp, hne⟩ := h
      rcases List.mem_cons.mp hp with rfl | hp
      · exact absurd hk hne
      · exact replay_other ⟨p, hp, hne⟩
    · simp only [replay, answer, hk, ite_false]

theorem trace_found {look : K → V} : ∀ {q : Asks K V A}, ∀ p ∈ q.trace look, look p.1 = p.2
  | done _, _, h => by cases h
  | read k next, p, h => by
    rcases List.mem_cons.mp h with rfl | h
    · rfl
    · exact trace_found (q := next (look k)) p h

/-- **No wider rule from the same information.** As soon as one value that was read has changed, there
is a computation that read the same, gave the same answer, and gives another one now. -/
theorem kept_widest [DecidableEq V] {look now : K → V} (q : Asks K V A) {b : A} (hb : b ≠ q.answer look)
    (changed : ∃ p ∈ q.trace look, now p.1 ≠ p.2) :
    ∃ q' : Asks K V A, q'.trace look = q.trace look ∧ q'.answer look = q.answer look ∧
      q'.answer now ≠ q'.answer look := by
  obtain ⟨h1, h2⟩ := replay_same (a := q.answer look) (b := b) (trace_found (q := q))
  exact ⟨replay (q.answer look) b (q.trace look), h2, h1, by rw [h1, replay_other changed]; exact hb⟩

end Asks

/-! ### Constants, of which a check sees those before its own place -/

/-- The constant at a place, or none if the check may not see it. -/
def sees {D : Type} (decl : Nat → Option D) (n c : Nat) : Option D := if c < n then decl c else none

/-- An answer is kept with the highest place it read. It is given again where that place is visible, if
no constant was found to be absent and none that was read has been withdrawn or declared anew. -/
theorem kept_visible {D A : Type} {decl now : Nat → Option D} {n m top : Nat} (q : Asks Nat (Option D) A)
    (present : ∀ p ∈ q.trace (sees decl n), p.2 ≠ none)
    (highest : ∀ p ∈ q.trace (sees decl n), p.1 ≤ top) (visible : top < m)
    (stands : ∀ c, c < n → c ≤ top → now c = decl c) :
    q.answer (sees now m) = q.answer (sees decl n) := by
  refine (Asks.kept q fun p hp => ?_).1
  have hf := Asks.trace_found p hp
  have hs := present p hp
  have hn : p.1 < n := by
    apply Decidable.byContradiction; intro h
    rw [← hf] at hs; simp [sees, h] at hs
  have hm := highest p hp
  rw [← hf]
  simp only [sees, hn, ite_true, stands p.1 hn hm, show p.1 < m by omega]

/-- Without the first condition: a constant was absent and is there now. -/
theorem absent_matters : ∃ (decl : Nat → Option Unit) (q : Asks Nat (Option Unit) Bool),
    (∀ p ∈ q.trace (sees decl 0), p.1 ≤ 0) ∧ q.answer (sees decl 1) ≠ q.answer (sees decl 0) :=
  ⟨fun _ => some (), .read 0 fun v => .done v.isSome, by simp [Asks.trace], by simp [Asks.answer, sees]⟩

/-- Without the test of the highest place: a constant was there and is not visible now. -/
theorem place_matters : ∃ (decl : Nat → Option Unit) (q : Asks Nat (Option Unit) Bool),
    (∀ p ∈ q.trace (sees decl 1), p.2 ≠ none) ∧ q.answer (sees decl 0) ≠ q.answer (sees decl 1) :=
  ⟨fun _ => some (), .read 0 fun v => .done v.isSome, by simp [Asks.trace, sees], by simp [Asks.answer, sees]⟩

/-- Without the last condition: another constant has taken the place. -/
theorem withdrawal_matters : ∃ (decl now : Nat → Option Bool) (q : Asks Nat (Option Bool) Bool),
    (∀ p ∈ q.trace (sees decl 1), p.2 ≠ none ∧ p.1 ≤ 0) ∧ q.answer (sees now 1) ≠ q.answer (sees decl 1) :=
  ⟨fun _ => some true, fun _ => some false, .read 0 fun v => .done (v.getD true),
    by simp [Asks.trace, sees], by simp [Asks.answer, sees]⟩

/-! ### When no place needs to be compared

A run of checks keeps what it found. In file order each check sees all that the one before it saw, so an
answer without an absent constant holds from then on, whatever place it read. Out of file order the same
follows if every declaration names earlier constants only: then a check reads nothing past its own place. -/

/-- In file order. -/
theorem kept_in_order {D A : Type} {decl : Nat → Option D} {n m : Nat} (q : Asks Nat (Option D) A)
    (present : ∀ p ∈ q.trace (sees decl n), p.2 ≠ none) (order : n ≤ m) :
    q.answer (sees decl m) = q.answer (sees decl n) := by
  refine (Asks.kept q fun p hp => ?_).1
  have hf := Asks.trace_found p hp
  have hs := present p hp
  have hn : p.1 < n := by
    apply Decidable.byContradiction; intro h
    rw [← hf] at hs; simp [sees, h] at hs
  rw [← hf]; simp only [sees, hn, ite_true, show p.1 < m by omega]

/-- A computation that starts from some names and looks up only what it has met: a name it started from,
or one that a constant it found brings with it. -/
inductive Follows {D A : Type} (names : D → Nat → Prop) : (Nat → Prop) → Asks Nat (Option D) A → Prop where
  | done {known a} : Follows names known (.done a)
  | read {known : Nat → Prop} {k next} : known k → Follows names known (next none) →
      (∀ d, Follows names (fun c => known c ∨ names d c) (next (some d))) → Follows names known (.read k next)

/-- Out of file order. `m` is the place of the declaration checked now, whose terms the computation starts
from, and `n` any place at which the answer was found. -/
theorem follows_early {D A : Type} {decl : Nat → Option D} {names : D → Nat → Prop} {m : Nat}
    (earlier : ∀ c d, decl c = some d → ∀ b, names d b → b < c) :
    ∀ {known : Nat → Prop} {q : Asks Nat (Option D) A}, Follows names known q → (∀ c, known c → c < m) →
      ∀ n, ∀ p ∈ q.trace (sees decl n), p.1 < m := by
  intro known q h
  induction h with
  | done => intro _ _ _ hp; cases hp
  | @read known k next hk _ _ ihn ihs =>
    intro hm n p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hm k hk
    · cases hs : sees decl n k with
      | none => rw [hs] at hp; exact ihn hm n p hp
      | some d =>
        rw [hs] at hp
        refine ihs d (fun c hc => ?_) n p hp
        rcases hc with hc | hc
        · exact hm c hc
        · have hd : decl k = some d := by
            by_cases hkn : k < n
            · simpa [sees, hkn] using hs
            · simp [sees, hkn] at hs
          exact Nat.lt_trans (earlier k d hd c hc) (hm k hk)

/-- **The test of the highest place is idle there.** -/
theorem kept_any_place {D A : Type} {decl : Nat → Option D} {names : D → Nat → Prop} {n m : Nat}
    (earlier : ∀ c d, decl c = some d → ∀ b, names d b → b < c) {known : Nat → Prop} {q : Asks Nat (Option D) A}
    (follows : Follows names known q) (own : ∀ c, known c → c < m)
    (present : ∀ p ∈ q.trace (sees decl n), p.2 ≠ none) :
    q.answer (sees decl m) = q.answer (sees decl n) := by
  refine (Asks.kept q fun p hp => ?_).1
  have hf := Asks.trace_found p hp
  have hs := present p hp
  have hn : p.1 < n := by
    apply Decidable.byContradiction; intro h
    rw [← hf] at hs; simp [sees, h] at hs
  rw [← hf]; simp only [sees, hn, ite_true, follows_early earlier follows own n p hp]

/-- Not so where a declaration names a later constant: the condition is needed. -/
theorem earlier_matters : ∃ (decl : Nat → Option Unit) (names : Unit → Nat → Prop) (q : Asks Nat (Option Unit) Bool),
    Follows names (fun c => c = 0) q ∧ (∀ p ∈ q.trace (sees decl 1), p.2 ≠ none) ∧
      q.answer (sees decl 0) ≠ q.answer (sees decl 1) :=
  ⟨fun _ => some (), fun _ _ => False, .read 0 fun v => .done v.isSome,
    .read rfl .done fun _ => .done, by simp [Asks.trace, sees], by simp [Asks.answer, sees]⟩

end Reuse

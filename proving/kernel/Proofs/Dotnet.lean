-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

/-!
What the models of compiled C# methods are written with. Written by diesis; a change here is noticed
by every test that rests on it.
-/

namespace Dotnet

/-- The type of an exception. Its text and its other values are not part of a model. -/
inductive Exn where
  | overflow
  | divideByZero
  | indexOutOfRange
  | nullReference
  | argument
  | argumentNull
  | argumentOutOfRange
  | invalidOperation
  | notSupported
  | notImplemented
  | format
  | invalidCast
  /-- Any other type: the letters of its full name, read as one number. -/
  | other (name : Nat)
  deriving DecidableEq, Repr

/-- How a call ends. -/
inductive Outcome (α : Type) where
  /-- It returns a value. -/
  | value (result : α)
  /-- It throws an exception. -/
  | throws (exception : Exn)
  /-- It did not end within the steps that it was given. -/
  | unfinished
  deriving DecidableEq, Repr

namespace Outcome

/-- Goes on with the value. Without one, this is the end. -/
def bind {α β : Type} (first : Outcome α) (next : α → Outcome β) : Outcome β :=
  match first with
  | .value a => next a
  | .throws e => .throws e
  | .unfinished => .unfinished

@[simp] theorem value_bind {α β : Type} (a : α) (next : α → Outcome β) : (value a).bind next = next a := rfl
@[simp] theorem throws_bind {α β : Type} (e : Exn) (next : α → Outcome β) : (throws e).bind next = .throws e := rfl
@[simp] theorem unfinished_bind {α β : Type} (next : α → Outcome β) : (unfinished).bind next = .unfinished := rfl
@[simp] theorem bind_value {α : Type} (x : Outcome α) : x.bind value = x := by cases x <;> rfl

theorem bind_bind {α β γ : Type} (x : Outcome α) (f : α → Outcome β) (g : β → Outcome γ) :
    (x.bind f).bind g = x.bind fun a => (f a).bind g := by cases x <;> rfl

theorem bind_ite {α β : Type} (c : Prop) [Decidable c] (x y : Outcome α) (f : α → Outcome β) :
    (if c then x else y).bind f = if c then x.bind f else y.bind f := by split <;> rfl

/-- The call returns a value, and the claim holds of this value. -/
def returns {α : Type} (call : Outcome α) (claim : α → Prop) : Prop :=
  match call with
  | .value a => claim a
  | .throws _ => False
  | .unfinished => False

@[simp] theorem value_returns {α : Type} (a : α) (claim : α → Prop) : (value a).returns claim = claim a := rfl
@[simp] theorem throws_returns {α : Type} (e : Exn) (claim : α → Prop) : (throws e).returns claim = False := rfl
@[simp] theorem unfinished_returns {α : Type} (claim : α → Prop) : (unfinished).returns claim = False := rfl

theorem bind_returns {α β : Type} (x : Outcome α) (f : α → Outcome β) (claim : β → Prop) :
    (x.bind f).returns claim = x.returns fun a => (f a).returns claim := by cases x <;> rfl

theorem returns_ite {α : Type} (c : Prop) [Decidable c] (x y : Outcome α) (claim : α → Prop) :
    (if c then x else y).returns claim = if c then x.returns claim else y.returns claim := by split <;> rfl

theorem returns_iff {α : Type} (x : Outcome α) (claim : α → Prop) : x.returns claim ↔ ∃ a, x = .value a ∧ claim a := by
  cases x <;> simp

/-- If the call returns a value, the claim holds of this value. Nothing is said about a call that throws, or never ends. -/
def ifReturns {α : Type} (call : Outcome α) (claim : α → Prop) : Prop :=
  match call with
  | .value a => claim a
  | .throws _ => True
  | .unfinished => True

@[simp] theorem value_ifReturns {α : Type} (a : α) (claim : α → Prop) : (value a).ifReturns claim = claim a := rfl
@[simp] theorem throws_ifReturns {α : Type} (e : Exn) (claim : α → Prop) : (throws e).ifReturns claim = True := rfl
@[simp] theorem unfinished_ifReturns {α : Type} (claim : α → Prop) : (unfinished).ifReturns claim = True := rfl

theorem bind_ifReturns {α β : Type} (x : Outcome α) (f : α → Outcome β) (claim : β → Prop) :
    (x.bind f).ifReturns claim = x.ifReturns fun a => (f a).ifReturns claim := by cases x <;> rfl

theorem ifReturns_ite {α : Type} (c : Prop) [Decidable c] (x y : Outcome α) (claim : α → Prop) :
    (if c then x else y).ifReturns claim = if c then x.ifReturns claim else y.ifReturns claim := by split <;> rfl

theorem ifReturns_iff {α : Type} (x : Outcome α) (claim : α → Prop) : x.ifReturns claim ↔ ∀ a, x = .value a → claim a := by
  cases x <;> simp

/-- What is known of a result goes over to a weaker claim. -/
theorem returns_mono {α : Type} {x : Outcome α} {claim weaker : α → Prop} (h : x.returns claim) (w : ∀ a, claim a → weaker a) : x.returns weaker := by
  cases x <;> simp_all

theorem ifReturns_mono {α : Type} {x : Outcome α} {claim weaker : α → Prop} (h : x.ifReturns claim) (w : ∀ a, claim a → weaker a) : x.ifReturns weaker := by
  cases x <;> simp_all

end Outcome

/-! ### Numbers with a rounding of their own

Nothing is known here about what a calculation with these numbers gives, and not even that `a + b` is `b + a`. A theorem can say that two methods do the same
calculations in the same order, and so give the same number. It cannot say that the number is right, or near to anything.
-/

/-- A `double`. All bit patterns that stand for no number are one. -/
structure Double where
  bits : BitVec 64

/-- A `decimal`: its sign and its scale, then its digits as a number of 96 bits. `1.0` and `1.00` are two. -/
structure Decimal where
  bits : BitVec 128

/-- The number with these digits, of which the last `scale` stand behind the point: `Decimal.of 125 2` is `1.25m`. -/
def Decimal.of (digits scale : Nat) : Decimal := ⟨BitVec.ofNat 128 (scale * 2 ^ 112 + digits)⟩

/-- The same number below zero: `Decimal.negative 125 2` is `-1.25m`. -/
def Decimal.negative (digits scale : Nat) : Decimal := ⟨BitVec.ofNat 128 (2 ^ 127 + scale * 2 ^ 112 + digits)⟩

instance : Inhabited Double := ⟨⟨0#64⟩⟩
instance : Inhabited Decimal := ⟨⟨0#128⟩⟩
instance {α : Type} : Inhabited (Outcome α) := ⟨.unfinished⟩

namespace Double
opaque add (a b : Double) : Double
opaque sub (a b : Double) : Double
opaque mul (a b : Double) : Double
opaque div (a b : Double) : Double
opaque rem (a b : Double) : Double
opaque neg (a : Double) : Double
opaque eq (a b : Double) : Bool
opaque lt (a b : Double) : Bool
/-- Whether one of the two is not a number. -/
opaque unordered (a b : Double) : Bool
/-- Whether it is a number, and not without an end. -/
opaque isFinite (a : Double) : Bool
opaque ofInt64 (n : BitVec 64) : Double
opaque ofUInt64 (n : BitVec 64) : Double
opaque toInt32 (a : Double) : BitVec 32
opaque toInt64 (a : Double) : BitVec 64
opaque abs (a : Double) : Double
opaque sqrt (a : Double) : Double
opaque floor (a : Double) : Double
opaque ceiling (a : Double) : Double
opaque truncate (a : Double) : Double
opaque round (a : Double) : Double
opaque exp (a : Double) : Double
opaque log (a : Double) : Double
opaque log10 (a : Double) : Double
opaque pow (a b : Double) : Double
opaque roundTo (a : Double) (digits : BitVec 32) : Outcome Double
opaque max (a b : Double) : Double
opaque min (a b : Double) : Double
opaque sin (a : Double) : Double
opaque cos (a : Double) : Double
opaque tan (a : Double) : Double
opaque asin (a : Double) : Double
opaque acos (a : Double) : Double
opaque atan (a : Double) : Double
opaque sinh (a : Double) : Double
opaque cosh (a : Double) : Double
opaque tanh (a : Double) : Double
opaque cbrt (a : Double) : Double
opaque log2 (a : Double) : Double
opaque atan2 (a b : Double) : Double

/-- What `Array.Sort` makes of an array. Nothing is known of the order, only that the same array always gives the same, and that it has the same elements. -/
opaque sorted (a : Array Double) : { b : Array Double // b.toList.Perm a.toList } := ⟨a, .refl _⟩

/-- The elements of an array in the order in which `Array.Sort` puts them. -/
def sort (a : Array Double) : Array Double := (sorted a).val

theorem sort_perm (a : Array Double) : (sort a).toList.Perm a.toList := (sorted a).property

@[simp] theorem size_sort (a : Array Double) : (sort a).size = a.size := by simpa using (sort_perm a).length_eq

end Double

namespace Decimal
opaque add (a b : Decimal) : Outcome Decimal
opaque sub (a b : Decimal) : Outcome Decimal
opaque mul (a b : Decimal) : Outcome Decimal
opaque div (a b : Decimal) : Outcome Decimal
opaque rem (a b : Decimal) : Outcome Decimal
opaque neg (a : Decimal) : Decimal
opaque eq (a b : Decimal) : Bool
opaque lt (a b : Decimal) : Bool
opaque ofInt64 (n : BitVec 64) : Decimal
opaque ofUInt64 (n : BitVec 64) : Decimal
opaque toInt32 (a : Decimal) : Outcome (BitVec 32)
opaque toInt64 (a : Decimal) : Outcome (BitVec 64)
opaque abs (a : Decimal) : Decimal
opaque floor (a : Decimal) : Decimal
opaque ceiling (a : Decimal) : Decimal
opaque truncate (a : Decimal) : Decimal
opaque round (a : Decimal) : Decimal
opaque roundTo (a : Decimal) (digits : BitVec 32) : Outcome Decimal
end Decimal

/-! ### The processor -/

namespace Processor
/-- Whether it has the instructions of `Bmi2.X64`. Nothing more is known, so what is proved holds on a processor with them and on one without. -/
opaque bmi2X64 : Bool
end Processor

/-! ### Arrays -/

/-- What `into` has after `count` elements were copied from `source` to it. The numbers `start` and `place` are those of the first element in each. -/
def copy {α : Type} (source : Array α) (start : Nat) (into : Array α) (place count : Nat) : Array α :=
  (into.extract 0 place).append ((source.extract start (start + count)).append (into.extract (place + count) into.size))

@[simp] theorem size_copy {α : Type} (source : Array α) (start : Nat) (into : Array α) (place count : Nat)
    (h : start + count ≤ source.size) (h' : place + count ≤ into.size) : (copy source start into place count).size = into.size := by
  simp only [copy, Array.append_eq_append, Array.size_append, Array.size_extract]
  omega

/-- An element that was copied. -/
theorem getD_copy_inside {α : Type} (source : Array α) (start : Nat) (into : Array α) (place count i : Nat) (d : α)
    (h : start + count ≤ source.size) (h' : place + count ≤ into.size) (low : place ≤ i) (high : i < place + count) :
    (copy source start into place count).getD i d = source.getD (start + (i - place)) d := by
  simp only [copy, Array.append_eq_append, Array.getD_eq_getD_getElem?]
  rw [Array.getElem?_append_right (by simp; omega), Array.getElem?_append_left (by simp; omega)]
  simp only [Array.size_extract]
  rw [Array.getElem?_extract]
  split
  · congr 2
    omega
  · omega

/-- An element that was there before. -/
theorem getD_copy_outside {α : Type} (source : Array α) (start : Nat) (into : Array α) (place count i : Nat) (d : α)
    (h : start + count ≤ source.size) (h' : place + count ≤ into.size) (outside : i < place ∨ place + count ≤ i) :
    (copy source start into place count).getD i d = into.getD i d := by
  simp only [copy, Array.append_eq_append, Array.getD_eq_getD_getElem?]
  rcases outside with low | high
  · rw [Array.getElem?_append_left (by simp; omega), Array.getElem?_extract]
    split
    · simp
    · omega
  · rw [Array.getElem?_append_right (by simp; omega), Array.getElem?_append_right (by simp; omega)]
    simp only [Array.size_extract]
    by_cases inside : i < into.size
    · rw [Array.getElem?_extract]
      split
      · congr 2
        omega
      · omega
    · rw [Array.getElem?_eq_none (by simp; omega), Array.getElem?_eq_none (by omega)]

/-- All of a new array. -/
theorem copy_all {α : Type} (source : Array α) (start count : Nat) (into : Array α) (h : into.size = count) :
    copy source start into 0 count = source.extract start (start + count) := by
  subst h
  simp [copy]

/-! ### Loops -/

/-- What one round of a loop leads to. -/
inductive Step (σ α : Type) where
  /-- Another round, with these values of the variables. -/
  | next (state : σ)
  /-- The loop is left, and this is the result. -/
  | done (result : α)
  deriving DecidableEq, Repr

/-- At most so many rounds of a loop. -/
def rounds {σ α : Type} (most : Nat) (round : σ → Outcome (Step σ α)) (state : σ) : Outcome α :=
  match most with
  | 0 => .unfinished
  | most + 1 => (round state).bind fun step =>
    match step with
    | .next state => rounds most round state
    | .done a => .value a

namespace Outcome
/-- Whether a call ends, with a value or an exception. -/
def ended {α : Type} : Outcome α → Bool
  | .unfinished => false
  | _ => true
end Outcome

theorem rounds_more {σ α : Type} {round : σ → Outcome (Step σ α)} {n : Nat} {state : σ} (h : (rounds n round state).ended) (more : Nat) :
    rounds (n + more) round state = rounds n round state := by
  induction n generalizing state with
  | zero => simp [rounds, Outcome.ended] at h
  | succ n ih =>
    rw [Nat.add_right_comm]
    simp only [rounds] at h ⊢
    cases e : round state with
    | value step => cases step with
      | next s => simp only [e, Outcome.value_bind] at h ⊢; exact ih h
      | done a => rfl
    | throws x => rfl
    | unfinished => rfl

/-- The loop as a program, for `#eval`. No proof rests on it. -/
partial def run {σ α : Type} (round : σ → Outcome (Step σ α)) (state : σ) : Outcome α :=
  match round state with
  | .value (.next state) => run round state
  | .value (.done a) => .value a
  | .throws e => .throws e
  | .unfinished => .unfinished

open Classical in
/-- A loop: rounds until it is left. `unfinished` if that never happens. -/
@[implemented_by run]
def loop {σ α : Type} (round : σ → Outcome (Step σ α)) (state : σ) : Outcome α :=
  if h : ∃ n, (rounds n round state).ended then rounds (Classical.choose h) round state else .unfinished

theorem loop_forever {σ α : Type} {round : σ → Outcome (Step σ α)} {state : σ} (h : ¬∃ n, (rounds n round state).ended) :
    loop round state = .unfinished := by
  unfold loop
  split
  case isTrue some => exact absurd some h
  rfl

/-- What some number of rounds ends with is what the loop ends with. -/
theorem loop_of_rounds {σ α : Type} {round : σ → Outcome (Step σ α)} {state : σ} (n : Nat) (h : (rounds n round state).ended) :
    loop round state = rounds n round state := by
  have some : ∃ n, (rounds n round state).ended := ⟨n, h⟩
  unfold loop
  split
  case isFalse none => exact absurd some none
  have chosen := Classical.choose_spec some
  generalize Classical.choose some = m at chosen
  rw [← rounds_more chosen n, ← rounds_more h m, Nat.add_comm]

/-- One round of a loop, and then the rest of it. -/
theorem loop_eq {σ α : Type} (round : σ → Outcome (Step σ α)) (state : σ) :
    loop round state = (round state).bind fun step => match step with
      | .next state => loop round state
      | .done a => .value a := by
  cases e : round state with
  | throws x => rw [loop_of_rounds 1] <;> simp [rounds, e, Outcome.ended]
  | unfinished =>
    rw [loop_forever]; · rfl
    rintro ⟨n, h⟩
    cases n <;> simp [rounds, e, Outcome.ended] at h
  | value step => cases step with
    | done a => rw [loop_of_rounds 1] <;> simp [rounds, e, Outcome.ended]
    | next s =>
      simp only [Outcome.value_bind]
      by_cases h : ∃ n, (rounds n round s).ended
      · obtain ⟨n, h⟩ := h
        have one : rounds (n + 1) round state = rounds n round s := by simp [rounds, e]
        rw [loop_of_rounds n h, loop_of_rounds (n + 1) (by rw [one]; exact h), one]
      · rw [loop_forever h, loop_forever]
        rintro ⟨n, ended⟩
        cases n with
        | zero => simp [rounds, Outcome.ended] at ended
        | succ n => exact h ⟨n, by simpa [rounds, e] using ended⟩

/-- How to prove a loop: something is true before every round, some number gets smaller with every round, and the claim holds of what the loop is left with. -/
theorem loop_returns {σ α : Type} {round : σ → Outcome (Step σ α)} {start : σ} {claim : α → Prop}
    (always : σ → Prop) (left : σ → Nat) (before : always start)
    (each : ∀ s, always s → (round s).returns fun step => match step with
      | .next t => always t ∧ left t < left s
      | .done a => claim a) :
    (loop round start).returns claim := by
  generalize size : left start = n
  induction n using Nat.strongRecOn generalizing start with
  | ind n ih =>
    have now := each start before
    rw [loop_eq]
    cases e : round start with
    | throws x => simp [e] at now
    | unfinished => simp [e] at now
    | value step => cases step with
      | done a => simpa [e] using now
      | next t =>
        simp only [e, Outcome.value_returns] at now
        simp only [Outcome.value_bind]
        exact ih (left t) (size ▸ now.2) now.1 rfl

/-- What is true before every round is known of the loop, if it returns. That it ends is not asked, and not proved. -/
theorem loop_ifReturns {σ α : Type} {round : σ → Outcome (Step σ α)} {start : σ} {claim : α → Prop}
    (always : σ → Prop) (before : always start)
    (each : ∀ s, always s → (round s).ifReturns fun step => match step with
      | .next t => always t
      | .done a => claim a) :
    (loop round start).ifReturns claim := by
  have some : ∀ n s, always s → (rounds n round s).ifReturns claim := by
    intro n
    induction n with
    | zero => intros; trivial
    | succ n ih =>
      intro s h
      have now := each s h
      cases e : round s with
      | throws x => simp [rounds, e]
      | unfinished => simp [rounds, e]
      | value step => cases step with
        | done a => simpa [rounds, e] using now
        | next t => simp only [rounds, e, Outcome.value_bind]; exact ih t (by simpa [e] using now)
  by_cases h : ∃ n, (rounds n round start).ended
  · obtain ⟨n, h⟩ := h
    rw [loop_of_rounds n h]
    exact some n start before
  · rw [loop_forever h]
    trivial

/-- How to prove that two loops do the same: with states that belong together, a round of one does what a round of the other does. -/
theorem loop_same {σ τ α : Type} {one : σ → Outcome (Step σ α)} {two : τ → Outcome (Step τ α)} {s : σ} {t : τ}
    (belong : σ → τ → Prop) (before : belong s t)
    (each : ∀ s t, belong s t → match one s, two t with
      | .value (.next s), .value (.next t) => belong s t
      | .value (.done a), .value (.done b) => a = b
      | .throws x, .throws y => x = y
      | .unfinished, .unfinished => True
      | _, _ => False) :
    loop one s = loop two t := by
  have same : ∀ n s t, belong s t → rounds n one s = rounds n two t := by
    intro n
    induction n with
    | zero => intros; rfl
    | succ n ih =>
      intro s t h
      have now := each s t h
      simp only [rounds]
      split at now <;> simp_all
      exact ih _ _ now
  by_cases h : ∃ n, (rounds n one s).ended
  · obtain ⟨n, h⟩ := h
    rw [loop_of_rounds n h, loop_of_rounds n (same n s t before ▸ h), same n s t before]
  · rw [loop_forever h, loop_forever]
    rintro ⟨n, ended⟩
    exact h ⟨n, by rw [same n s t before]; exact ended⟩

/-! ### Methods that call themselves -/

/-- A method that calls itself, with at most so many calls inside each other. -/
def calls {α β : Type} (most : Nat) (body : (α → Outcome β) → α → Outcome β) (a : α) : Outcome β :=
  match most with
  | 0 => .unfinished
  | most + 1 => body (calls most body) a

/-- The method as a program, for `#eval`. No proof rests on it. -/
partial def runCalls {α β : Type} (body : (α → Outcome β) → α → Outcome β) (a : α) : Outcome β := body (runCalls body) a

open Classical in
/-- A method that calls itself: `body` is given what to call. `unfinished` if the calls never end. That the stack of a thread has an end is not in it. -/
@[implemented_by runCalls]
def recursion {α β : Type} (body : (α → Outcome β) → α → Outcome β) (a : α) : Outcome β :=
  if h : ∃ n, (calls n body a).ended then calls (Classical.choose h) body a else .unfinished

/-- Something that is calculated with a method: it does nothing with the method but call it, and only finitely often. That is so of every compiled method. -/
structure Calls {α β γ : Type} (e : (α → Outcome β) → Outcome γ) : Prop where
  /-- More of the method that ends changes nothing that has ended. -/
  grows : ∀ f g, (∀ a, f a = .unfinished ∨ f a = g a) → e f = .unfinished ∨ e f = e g
  /-- What it is given in the end, it is given after some number of steps. -/
  ends : ∀ (f : Nat → α → Outcome β) g, (∀ a, ∃ n, ∀ m, n ≤ m → f m a = g a) → ∃ n, ∀ m, n ≤ m → e (f m) = e g

namespace Calls
variable {α β γ δ : Type}

theorem of_const (x : Outcome γ) : Calls (fun _ : α → Outcome β => x) := ⟨fun _ _ _ => .inr rfl, fun _ _ _ => ⟨0, fun _ _ => rfl⟩⟩

theorem of_call (a : α) : Calls (fun f : α → Outcome β => f a) := ⟨fun _ _ h => h a, fun _ _ h => h a⟩

theorem of_bind {x : (α → Outcome β) → Outcome γ} {next : (α → Outcome β) → γ → Outcome δ} (hx : Calls x) (hn : ∀ r, Calls (fun f => next f r)) :
    Calls (fun f => (x f).bind (next f)) := by
  constructor
  · intro f g h
    rcases hx.grows f g h with e | e
    · simp [e]
    · simp only [e]
      cases x g with
      | value r => exact (hn r).grows f g h
      | throws _ => exact .inr rfl
      | unfinished => exact .inr rfl
  · intro f g h
    obtain ⟨n, e⟩ := hx.ends f g h
    cases v : x g with
    | value r =>
      obtain ⟨k, e'⟩ := (hn r).ends f g h
      exact ⟨max n k, fun m hm => by simp only [e m (by omega), v, Outcome.value_bind, e' m (by omega)]⟩
    | throws _ => exact ⟨n, fun m hm => by simp [e m hm, v]⟩
    | unfinished => exact ⟨n, fun m hm => by simp [e m hm, v]⟩

theorem of_ite {c : Prop} [Decidable c] {x y : (α → Outcome β) → Outcome γ} (hx : Calls x) (hy : Calls y) : Calls (fun f => if c then x f else y f) := by
  split <;> assumption

end Calls

theorem calls_more {α β : Type} {body : (α → Outcome β) → α → Outcome β} (h : ∀ a, Calls fun f => body f a) (n : Nat) :
    ∀ a, calls n body a = .unfinished ∨ calls n body a = calls (n + 1) body a := by
  induction n with
  | zero => intro a; exact .inl rfl
  | succ n ih => intro a; exact (h a).grows _ _ ih

theorem calls_ended {α β : Type} {body : (α → Outcome β) → α → Outcome β} (h : ∀ a, Calls fun f => body f a) {n m : Nat} (le : n ≤ m) {a : α}
    (e : (calls n body a).ended) : calls m body a = calls n body a := by
  induction le with
  | refl => rfl
  | step _ ih =>
    rcases calls_more h _ a with u | u
    · rw [ih] at u; simp [u, Outcome.ended] at e
    · rw [← u, ih]

/-- After some number of calls inside each other, a method has given what it gives. -/
theorem calls_reach {α β : Type} {body : (α → Outcome β) → α → Outcome β} (h : ∀ a, Calls fun f => body f a) (a : α) :
    ∃ n, ∀ m, n ≤ m → calls m body a = recursion body a := by
  unfold recursion
  split
  case isTrue some => exact ⟨Classical.choose some, fun m le => calls_ended h le (Classical.choose_spec some)⟩
  case isFalse some =>
    refine ⟨0, fun m _ => ?_⟩
    cases e : calls m body a with
    | unfinished => rfl
    | value _ => exact absurd ⟨m, by simp [e, Outcome.ended]⟩ some
    | throws _ => exact absurd ⟨m, by simp [e, Outcome.ended]⟩ some

/-- What some number of calls inside each other ends with is what the method ends with. -/
theorem recursion_of_calls {α β : Type} {body : (α → Outcome β) → α → Outcome β} (h : ∀ a, Calls fun f => body f a) {a : α} (n : Nat)
    (e : (calls n body a).ended) : recursion body a = calls n body a := by
  obtain ⟨k, reach⟩ := calls_reach h a
  rw [← reach (max n k) (by omega), calls_ended h (by omega) e]

/-- One call, and then the calls in it. -/
theorem recursion_eq {α β : Type} {body : (α → Outcome β) → α → Outcome β} (h : ∀ a, Calls fun f => body f a) (a : α) :
    recursion body a = body (recursion body) a := by
  obtain ⟨n, e⟩ := (h a).ends (fun n => calls n body) (recursion body) (calls_reach h)
  obtain ⟨k, reach⟩ := calls_reach h a
  rw [← reach (max n k + 1) (by omega), ← e (max n k) (by omega)]
  rfl

/-- How to prove something about a method that calls itself: some number gets smaller with every call, and the claim holds of a call when it holds of those in it. -/
theorem recursion_returns {α β : Type} {body : (α → Outcome β) → α → Outcome β} {claim : α → β → Prop} (h : ∀ a, Calls fun f => body f a)
    (always : α → Prop) (left : α → Nat)
    (each : ∀ self a, always a → (∀ b, always b → left b < left a → (self b).returns (claim b)) → (body self a).returns (claim a)) (a : α) (before : always a) :
    (recursion body a).returns (claim a) := by
  generalize size : left a = n
  induction n using Nat.strongRecOn generalizing a with
  | ind n ih =>
    rw [recursion_eq h]
    exact each _ a before fun b hb less => ih (left b) (size ▸ less) b hb rfl

/-- What a method gives, if it returns, when every call may rely on the claim for those in it. That it ends is not asked, and not proved. -/
theorem recursion_ifReturns {α β : Type} {body : (α → Outcome β) → α → Outcome β} {claim : α → β → Prop} (h : ∀ a, Calls fun f => body f a)
    (always : α → Prop) (each : ∀ self a, always a → (∀ b, always b → (self b).ifReturns (claim b)) → (body self a).ifReturns (claim a)) (a : α) (before : always a) :
    (recursion body a).ifReturns (claim a) := by
  obtain ⟨n, reach⟩ := calls_reach h a
  rw [← reach n (Nat.le_refl n)]
  clear reach
  induction n generalizing a with
  | zero => trivial
  | succ n ih => exact each _ a before fun b hb => ih b hb

/-- Two methods that call themselves do the same when one call of each does, whatever the calls in it give. -/
theorem recursion_same {α β : Type} {one two : (α → Outcome β) → α → Outcome β} (each : ∀ self a, one self a = two self a) (a : α) : recursion one a = recursion two a := by
  rw [show one = two from funext fun self => funext (each self)]

/-- A method that calls itself as its last step, and a loop: one call does what one round does. `to` says what the loop has in its variables where the method has these parameters. -/
theorem recursion_as_loop {α β σ : Type} {body : (α → Outcome β) → α → Outcome β} {round : σ → Outcome (Step σ β)} (to : α → σ)
    (each : ∀ (self : α → Outcome β) (next : σ → Outcome β), (∀ b, self b = next (to b)) → ∀ a, body self a = (round (to a)).bind fun step => match step with | .next t => next t | .done r => .value r) (a : α) :
    recursion body a = loop round (to a) := by
  have same : ∀ n a, calls n body a = rounds n round (to a) := by
    intro n
    induction n with
    | zero => intro a; rfl
    | succ n ih =>
      intro a
      refine (each _ _ ih a).trans ?_
      simp only [rounds]
      congr 1
      funext step
      cases step <;> rfl
  unfold recursion
  split
  case isTrue some =>
    have chosen := Classical.choose_spec some
    rw [same] at chosen ⊢
    exact (loop_of_rounds _ chosen).symm
  case isFalse none => exact (loop_forever fun ⟨n, e⟩ => none ⟨n, by rw [same]; exact e⟩).symm

/-- Shows that a method does nothing with itself but call it. -/
macro "only_calls" : tactic => `(tactic|
  (intros; dsimp only; repeat' first
    | exact Calls.of_const _
    | exact Calls.of_call _
    | refine Calls.of_ite ?_ ?_
    | refine Calls.of_bind ?_ (fun _ => ?_)
    | dsimp only))

end Dotnet

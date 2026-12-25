-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Rule

/-! Why the conditions are there. Each example drops one of them. The known judgment holds, and the
term has no type with the new values. That a term has no type is read off a model: terms are sets of
tokens, and terms that convert are the same set. A function keeps its domain in it, so the model has
no eta rule. It has no irrelevance of proofs either, and the world of the examples does without both. -/

namespace Reuse

open Term
open Statement (typed equal)

/-! ### The model -/

inductive Token where
  | loc (i : Nat)
  | sort
  | const (c : Nat)
  | dom (t : Token)
  | cod (l : List Token) (t : Token)
  | arr (l : List Token) (t : Token)

abbrev Den := Token → Prop

def listed (l : List Token) : Den := fun t => t ∈ l

def Den.app (F X : Den) : Den := fun t => ∃ l, (∀ s ∈ l, X s) ∧ F (.arr l t)

def Den.lam (A : Den) (f : Den → Den) : Den
  | .dom t => A t
  | .arr l t => f (listed l) t
  | _ => False

def Den.pi (A : Den) (f : Den → Den) : Den
  | .dom t => A t
  | .cod l t => f (listed l) t
  | _ => False

def push (X : Den) (e : Nat → Den) : Nat → Den
  | 0 => X
  | i + 1 => e i

/-- The constant 1 stands for the function that returns its argument, the constant 8 for the value it
has below, any other one for itself. -/
def constant (c : Nat) : Den :=
  if c = 1 then Den.lam (fun _ => False) id
  else if c = 8 then Den.lam (fun t => t = .const 0) fun X => Den.lam X id
  else fun t => t = .const c

def den (e : Nat → Den) : Term → Den
  | .bvar i => e i
  | .loc i _ => fun t => t = .loc i
  | .sort _ => fun t => t = .sort
  | .const c _ => constant c
  | .app f a => (den e f).app (den e a)
  | .lam A b => Den.lam (den e A) fun X => den (push X e) b
  | .pi A B => Den.pi (den e A) fun X => den (push X e) B
  | .letE _ v b => den (push (den e v) e) b

/-- A function that finds each token of its result from finitely many of its argument. -/
structure Continuous (f : Den → Den) : Prop where
  mono : ∀ X Y : Den, (∀ t, X t → Y t) → ∀ t, f X t → f Y t
  finite : ∀ X t, f X t → ∃ l, (∀ s ∈ l, X s) ∧ f (listed l) t

theorem Continuous.const (Y : Den) : Continuous fun _ => Y :=
  ⟨fun _ _ _ _ h => h, fun _ _ h => ⟨[], by simp, h⟩⟩

theorem Continuous.id : Continuous fun X => X :=
  ⟨fun _ _ h => h, fun _ t h => ⟨[t], by simpa using h, by simp [listed]⟩⟩

/-- Finitely many tokens need finitely many. -/
theorem Continuous.all {f : Den → Den} (hf : Continuous f) (X : Den) : ∀ l : List Token,
    (∀ s ∈ l, f X s) → ∃ m, (∀ s ∈ m, X s) ∧ ∀ s ∈ l, f (listed m) s
  | [], _ => ⟨[], by simp, by simp⟩
  | t :: l, h => by
    obtain ⟨m, hm, hl⟩ := hf.all X l fun s hs => h s (by simp [hs])
    obtain ⟨k, hk, ht⟩ := hf.finite X t (h t (by simp))
    refine ⟨k ++ m, ?_, ?_⟩
    · intro s hs; rcases List.mem_append.mp hs with hs | hs
      · exact hk s hs
      · exact hm s hs
    · intro s hs; rcases List.mem_cons.mp hs with rfl | hs
      · exact hf.mono _ _ (fun u hu => List.mem_append.mpr (.inl hu)) _ ht
      · exact hf.mono _ _ (fun u hu => List.mem_append.mpr (.inr hu)) _ (hl s hs)

theorem Continuous.pushed {g : Den → Den} {e : Den → Nat → Den} (hg : Continuous g)
    (he : ∀ i, Continuous fun X => e X i) : ∀ i, Continuous fun X => push (g X) (e X) i
  | 0 => hg
  | i + 1 => he i

theorem den_continuous : ∀ (t : Term) (e : Den → Nat → Den), (∀ i, Continuous fun X => e X i) →
    Continuous fun X => den (e X) t := by
  intro t
  induction t with
  | bvar i => intro e he; exact he i
  | loc i T _ => intro e _; exact .const _
  | sort l => intro e _; exact .const _
  | const c ls => intro e _; exact .const _
  | app f a hf ha =>
    intro e he
    have hf := hf e he
    have ha := ha e he
    constructor
    · rintro X Y h t ⟨l, hl, ht⟩
      exact ⟨l, fun s hs => ha.mono X Y h s (hl s hs), hf.mono X Y h _ ht⟩
    · rintro X t ⟨l, hl, ht⟩
      obtain ⟨m, hm, hm'⟩ := ha.all X l hl
      obtain ⟨k, hk, hk'⟩ := hf.finite X _ ht
      refine ⟨k ++ m, ?_, l, ?_, ?_⟩
      · intro s hs; rcases List.mem_append.mp hs with hs | hs
        · exact hk s hs
        · exact hm s hs
      · exact fun s hs => ha.mono _ _ (fun u hu => List.mem_append.mpr (.inr hu)) _ (hm' s hs)
      · exact hf.mono _ _ (fun u hu => List.mem_append.mpr (.inl hu)) _ hk'
  | lam A b hA hb =>
    intro e he
    have hA := hA e he
    have hb := fun l => hb (fun X => push (listed l) (e X)) (Continuous.pushed (.const _) he)
    constructor
    · intro X Y h t ht
      cases t <;> try exact ht.elim
      · exact hA.mono X Y h _ ht
      · exact (hb _).mono X Y h _ ht
    · intro X t ht
      cases t <;> try exact ht.elim
      · exact hA.finite X _ ht
      · exact (hb _).finite X _ ht
  | pi A b hA hb =>
    intro e he
    have hA := hA e he
    have hb := fun l => hb (fun X => push (listed l) (e X)) (Continuous.pushed (.const _) he)
    constructor
    · intro X Y h t ht
      cases t <;> try exact ht.elim
      · exact hA.mono X Y h _ ht
      · exact (hb _).mono X Y h _ ht
    · intro X t ht
      cases t <;> try exact ht.elim
      · exact hA.finite X _ ht
      · exact (hb _).finite X _ ht
  | letE A v b _ hv hb => intro e he; exact hb _ (Continuous.pushed (hv e he) he)

theorem body_continuous (e : Nat → Den) (b : Term) : Continuous fun X => den (push X e) b :=
  den_continuous b _ (Continuous.pushed .id fun _ => .const _)

theorem Continuous.beta {A : Den} {f : Den → Den} (hf : Continuous f) (X : Den) : (Den.lam A f).app X = f X := by
  funext t; apply propext; constructor
  · rintro ⟨l, hl, ht⟩; exact hf.mono _ _ hl _ ht
  · intro h; obtain ⟨l, hl, ht⟩ := hf.finite X t h; exact ⟨l, hl, ht⟩

/-- Functions from finitely many tokens fix a continuous one. -/
theorem Continuous.ext {f g : Den → Den} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ l t, f (listed l) t ↔ g (listed l) t) (X : Den) : f X = g X := by
  funext t; apply propext; constructor
  · intro ht; obtain ⟨l, hl, ht⟩ := hf.finite X t ht; exact hg.mono _ _ hl _ ((h l t).mp ht)
  · intro ht; obtain ⟨l, hl, ht⟩ := hg.finite X t ht; exact hf.mono _ _ hl _ ((h l t).mpr ht)

theorem den_up (n : Nat) : ∀ (t : Term) (c : Nat) (e : Nat → Den),
    den e (up n c t) = den (fun i => if i < c then e i else e (i + n)) t := by
  intro t
  have shift : ∀ (c : Nat) (X : Den) (e : Nat → Den),
      (fun i => if i < c + 1 then push X e i else push X e (i + n))
        = push X fun i => if i < c then e i else e (i + n) := by
    intro c X e; funext i
    cases i with
    | zero => simp [push]
    | succ i => simp only [push, Nat.succ_lt_succ_iff, Nat.add_right_comm i 1 n]
  induction t <;> intro c e <;> simp_all [den, up]
  case bvar i => split <;> simp [den]

theorem den_put (a : Term) : ∀ (t : Term) (k : Nat) (e : Nat → Den), den e (put a k t) =
    den (fun i => if i < k then e i else if i = k then den (fun j => e (j + k)) a else e (i - 1)) t := by
  intro t
  have shift : ∀ (k : Nat) (X : Den) (e : Nat → Den),
      (fun i => if i < k + 1 then push X e i else if i = k + 1 then den (fun j => push X e (j + (k + 1))) a
          else push X e (i - 1))
        = push X fun i => if i < k then e i else if i = k then den (fun j => e (j + k)) a else e (i - 1) := by
    intro k X e; funext i
    cases i with
    | zero => simp [push]
    | succ i =>
      simp only [push, Nat.succ_lt_succ_iff, Nat.add_right_cancel_iff, Nat.add_sub_cancel]
      split
      · rfl
      · split
        · rfl
        · cases i with
          | zero => omega
          | succ i => rfl
  induction t <;> intro k e <;> simp_all [den, put]
  case bvar i =>
    split
    · simp [den]
    · split
      · simp [den_up]
      · simp [den]

theorem den_put_zero (a t : Term) (e : Nat → Den) : den e (put a 0 t) = den (push (den e a) e) t := by
  rw [den_put]; congr 1; funext i; cases i <;> simp [push]

/-! ### The world of the examples -/

def T : Term := .const 0 []
def P (x : Term) : Term := .app (.const 1 []) x
def mk (x : Term) : Term := .app (.const 2 []) x
/-- `g x p` asks for a proof `p` about that very `x`. -/
def g (x p : Term) : Term := .app (.app (.const 3 []) x) p
def S : Term := .const 4 []
def a : Term := .const 5 []
def h : Term := .const 6 []

/-- `f x p` is `p`: it reads its second argument and not its first. -/
def f (x : Term) : Term := .app (.const 8 []) x

def plain (type : Term) : Option Decl := some ⟨[], type, none⟩

/-- `T S : Type`, `P : T → Type`, `mk : (x : T) → P x`, `g : (x : T) → P x → T`, `a : T`, `h : P a`,
`f : (x : T) → P x → P x` with the value `fun x p => p`,
and if asked for a constant that names a checker variable, which no real world may have. -/
def world (open_ : Bool) : World where
  decl c := match c with
    | 0 => plain (.sort (.succ .zero))
    | 1 => plain (.pi T (.sort (.succ .zero)))
    | 2 => plain (.pi T (P (.bvar 0)))
    | 3 => plain (.pi T (.pi (P (.bvar 0)) T))
    | 4 => plain (.sort (.succ .zero))
    | 5 => plain T
    | 6 => plain (P a)
    | 7 => if open_ then plain (P (.loc 0 T)) else none
    | 8 => some ⟨[], .pi T (.pi (P (.bvar 0)) (P (.bvar 1))), some (.lam T (.lam (P (.bvar 0)) (.bvar 0)))⟩
    | _ => none
  step _ _ _ := False
  trans := true
  eta := false
  irrel := false

theorem world_good : (world false).Good := by
  have hv : ∀ {c d}, (world false).decl c = some d → NoLocals d.type ∧ ∀ v, d.value = some v → NoLocals v := by
    intro c d h
    simp only [world] at h
    split at h <;> simp [plain] at h <;> subst h <;> simp [NoLocals, T, P, a]
  exact ⟨fun c d h => (hv h).1, fun c d v h hd => (hv h).2 v hd, by simp [world], by simp [world]⟩

/-- The only constant with a value. -/
theorem world_value {o c d v} (h : (world o).decl c = some d) (hv : d.value = some v) :
    c = 8 ∧ d.params = [] ∧ v = .lam T (.lam (P (.bvar 0)) (.bvar 0)) := by
  simp only [world, plain] at h
  split at h <;> first
    | (cases h; done)
    | (cases h; cases hv; done)
    | (cases h; cases hv; exact ⟨rfl, rfl, rfl⟩)
    | (split at h <;> cases h; cases hv)

/-- Terms that convert mean the same. -/
theorem equal_den {o U n Γ t s} (h : Equal (world o) U n Γ t s) : ∀ e, den e t = den e s := by
  change Holds _ _ _ _ at h
  generalize hJ : equal Γ t s = J at h
  induction h generalizing Γ t s <;> cases hJ
  case refl => intro e; rfl
  case symm ih => intro e; exact (ih rfl e).symm
  case trans h1 h2 => intro e; exact (h1 rfl e).trans (h2 rfl e)
  case sorts => intro e; rfl
  case consts => intro e; rfl
  case apps h1 h2 => intro e; simp [den, h1 rfl e, h2 rfl e]
  case lams h1 h2 => intro e; simp [den, h1 rfl e, h2 rfl]
  case pis h1 h2 => intro e; simp [den, h1 rfl e, h2 rfl]
  case beta A b x => intro e; rw [den_put_zero]; exact (body_continuous e b).beta _
  case zeta => intro e; rw [den_put_zero]; rfl
  case delta hd hv _ =>
    obtain ⟨rfl, _, rfl⟩ := world_value hd hv
    intro e
    have hP : ∀ X : Den, (Den.lam (fun _ => False) id).app X = X := fun X => Continuous.id.beta X
    simp only [den, instL, T, P, push, constant, ite_true, hP]; rfl
  case eta hw _ _ => cases hw
  case irrel hw _ _ _ _ _ _ _ => cases hw
  case step hs => exact hs.elim

section Inversion
variable {o : Bool} {U : Nat → Prop} {n : Nat} {Γ : List Term} {C : Term}

theorem typed_loc {i A} (h : Typed (world o) U n Γ (.loc i A) C) : ∀ e, den e C = den e A := by
  change Holds _ _ _ _ at h
  generalize hJ : typed Γ (.loc i A) C = J at h
  induction h generalizing Γ C with
  | loc _ _ => cases hJ; intro e; rfl
  | conv _ _ he ih _ _ => cases hJ; intro e; rw [← equal_den he e]; exact ih rfl e
  | _ => cases hJ

theorem typed_sort {l} (h : Typed (world o) U n Γ (.sort l) C) : l.Declared U := by
  change Holds _ _ _ _ at h
  generalize hJ : typed Γ (.sort l) C = J at h
  induction h generalizing Γ C with
  | sort h => cases hJ; exact h
  | conv _ _ _ ih _ _ => cases hJ; exact ih rfl
  | _ => cases hJ

theorem typed_const {c ls} (h : Typed (world o) U n Γ (.const c ls) C) :
    c < n ∧ ∃ d, (world o).decl c = some d ∧ ∀ e, den e C = den e (instL (assign d.params ls) d.type) := by
  change Holds _ _ _ _ at h
  generalize hJ : typed Γ (.const c ls) C = J at h
  induction h generalizing Γ C with
  | const hc hd _ _ => cases hJ; exact ⟨hc, _, hd, fun _ => rfl⟩
  | conv _ _ he ih _ _ =>
    cases hJ
    obtain ⟨hc, d, hd, ht⟩ := ih rfl
    exact ⟨hc, d, hd, fun e => (equal_den he e).symm.trans (ht e)⟩
  | _ => cases hJ

theorem typed_app {f x} (h : Typed (world o) U n Γ (.app f x) C) :
    ∃ A B, Typed (world o) U n Γ f (.pi A B) ∧ Typed (world o) U n Γ x A ∧
      ∀ e, den e C = den (push (den e x) e) B := by
  change Holds _ _ _ _ at h
  generalize hJ : typed Γ (.app f x) C = J at h
  induction h generalizing Γ C with
  | app hf ha _ _ => cases hJ; exact ⟨_, _, hf, ha, fun e => den_put_zero ..⟩
  | conv _ _ he ih _ _ =>
    cases hJ
    obtain ⟨A, B, hf, ha, ht⟩ := ih rfl
    exact ⟨A, B, hf, ha, fun e => (equal_den he e).symm.trans (ht e)⟩
  | _ => cases hJ

/-- Function types that mean the same agree in both parts. -/
theorem pi_den {e e' : Nat → Den} {A A' B B' : Term} (h : den e (.pi A B) = den e' (.pi A' B')) :
    den e A = den e' A' ∧ ∀ X, den (push X e) B = den (push X e') B' :=
  ⟨funext fun t => congrFun h (.dom t), (body_continuous e B).ext (body_continuous e' B') fun l t =>
    iff_of_eq (congrFun h (.cod l t))⟩

theorem den_P (e : Nat → Den) (x : Term) : den e (P x) = den e x := by
  simp only [P, den, constant, ite_true]; exact Continuous.id.beta _

theorem typed_mk {x} (h : Typed (world o) U n Γ (mk x) C) (e : Nat → Den) :
    den e C = den e x ∧ ∃ A, Typed (world o) U n Γ x A ∧ den e A = den e T := by
  obtain ⟨A, B, hf, hx, hC⟩ := typed_app h
  obtain ⟨_, d, hd, ht⟩ := typed_const hf
  simp only [world, plain, Option.some.injEq] at hd; subst hd
  have hp := pi_den (B' := P (.bvar 0)) (ht e)
  exact ⟨by rw [hC, hp.2, den_P]; rfl, A, hx, hp.1⟩

theorem typed_g {x p} (h : Typed (world o) U n Γ (g x p) C) (e : Nat → Den) :
    ∃ A, Typed (world o) U n Γ p A ∧ den e A = den e x := by
  obtain ⟨A, B, hf, hp, _⟩ := typed_app h
  obtain ⟨A', B', hg, hx, hC⟩ := typed_app hf
  obtain ⟨_, d, hd, ht⟩ := typed_const hg
  simp only [world, plain, Option.some.injEq] at hd; subst hd
  have h1 := pi_den (B' := .pi (P (.bvar 0)) T) (ht e)
  have h2 := pi_den ((hC e).trans (h1.2 _))
  exact ⟨A, hp, by rw [h2.1, den_P]; rfl⟩

end Inversion

def none_ : Nat → Den := fun _ _ => False

/-- The variables of the examples. -/
def y : Term := .loc 0 T
def z : Term := .loc 1 T

theorem den_loc_ne {i j A B} (h : i ≠ j) : den none_ (.loc i A) ≠ den none_ (.loc j B) := by
  intro he; have := congrFun he (.loc i); simp [den, h] at this

theorem den_const_ne_loc {i A} : den none_ a ≠ den none_ (.loc i A) := by
  intro he; have := congrFun he (.const 5); simp [den, a, constant] at this

theorem den_S_ne_T : den none_ S ≠ den none_ T := by
  intro he; have := congrFun he (.const 4); simp [den, S, T, constant] at this

/-! ### Judgments that do hold -/

section Known
variable {o : Bool} {U : Nat → Prop} {n : Nat} {Γ : List Term}

theorem has_T (hn : 0 < n) : Typed (world o) U n Γ T (.sort (.succ .zero)) :=
  .const (d := ⟨[], .sort (.succ .zero), none⟩) hn rfl rfl (by simp)

theorem has_S (hn : 4 < n) : Typed (world o) U n Γ S (.sort (.succ .zero)) :=
  .const (d := ⟨[], .sort (.succ .zero), none⟩) hn rfl rfl (by simp)

theorem has_loc (hn : 0 < n) (i : Nat) : Typed (world o) U n Γ (.loc i T) T := .loc (has_T hn)

theorem has_P (hn : 1 < n) {x} (hx : Typed (world o) U n Γ x T) :
    Typed (world o) U n Γ (P x) (.sort (.succ .zero)) :=
  .app (B := .sort (.succ .zero))
    (.const (d := ⟨[], .pi T (.sort (.succ .zero)), none⟩) hn rfl rfl (by simp)) hx

theorem has_mk (hn : 2 < n) {x} (hx : Typed (world o) U n Γ x T) : Typed (world o) U n Γ (mk x) (P x) := by
  have hf : Typed (world o) U n Γ (.const 2 []) (.pi T (P (.bvar 0))) :=
    .const (d := ⟨[], .pi T (P (.bvar 0)), none⟩) hn rfl rfl (by simp)
  have := hf.app hx
  simpa [put, P, mk, up_zero] using this
where
  up_zero : ∀ (t : Term) (c : Nat), up 0 c t = t := by
    intro t; induction t <;> intro c <;> simp_all [up]

theorem has_g (hn : 3 < n) {x p} (hx : Typed (world o) U n Γ x T) (hp : Typed (world o) U n Γ p (P x)) :
    Typed (world o) U n Γ (g x p) T := by
  have hf : Typed (world o) U n Γ (.const 3 []) (.pi T (.pi (P (.bvar 0)) T)) :=
    .const (d := ⟨[], .pi T (.pi (P (.bvar 0)) T), none⟩) hn rfl rfl (by simp)
  have h1 := hf.app hx
  have h2 : Typed (world o) U n Γ (.app (.const 3 []) x) (.pi (P x) T) := by
    simpa [put, P, T, has_mk.up_zero] using h1
  exact .app (B := T) h2 hp

theorem has_a (hn : 5 < n) : Typed (world o) U n Γ a T :=
  .const (d := ⟨[], T, none⟩) hn rfl rfl (by simp)

theorem has_h (hn : 6 < n) : Typed (world o) U n Γ h (P a) :=
  .const (d := ⟨[], P a, none⟩) hn rfl rfl (by simp)

end Known

/-! ### The examples -/

/-- The term holds with the old values and has no type with the new ones. -/
def Breaks (o : Bool) (e : Term) (now then_ : List Term) : Prop :=
  (∃ A, Typed (world o) (fun _ => True) 8 [] (fill then_ 0 e) A) ∧
    ∀ B, ¬ Typed (world o) (fun _ => True) 8 [] (fill now 0 e) B

/-- The part of the test that looks for renamed variables in what stays. -/
def staysClear (now then_ : List Term) : Bool :=
  match oldest .bySize (now.zip then_) with
  | none => false
  | some o => !mayName .bySize (now.zip then_) o 24 ((now.zip then_).map fun p => kept p.1)

/-- The rule does let something through: `mk y` answers for `mk z`. -/
theorem lets_through : accepts .bySize 24 [z] [y] = true := by
  simp [accepts, samePair, oneToOne, oldest, z, y, T, mayName, kept, Store.bySize, size, hasLocal]

/-- Both variables have to have the same type. -/
theorem needs_type : Breaks false (mk (.bvar 0)) [.loc 1 S] [y] ∧
    oneToOne [(.loc 1 S, y)] = true ∧ staysClear [.loc 1 S] [y] = true := by
  refine ⟨⟨⟨_, has_mk (by omega) (has_loc (by omega) 0)⟩, fun B hB => ?_⟩, by decide, ?_⟩
  · obtain ⟨_, A, hA, hT⟩ := typed_mk hB none_
    exact den_S_ne_T ((typed_loc hA none_).symm.trans hT)
  · simp [staysClear, oldest, y, S, T, mayName, kept, Store.bySize, size, hasLocal]

/-- The old value has to be a variable. -/
theorem needs_old_variable : Breaks false (g (.bvar 0) h) [z] [a] ∧
    oneToOne [(z, a)] = true ∧ staysClear [z] [a] = true := by
  refine ⟨⟨⟨_, has_g (by omega) (has_a (by omega)) (has_h (by omega))⟩, fun B hB => ?_⟩, by decide, ?_⟩
  · obtain ⟨A, hA, hz⟩ := typed_g hB none_
    obtain ⟨_, d, hd, ht⟩ := typed_const hA
    simp only [world, plain, Option.some.injEq] at hd; subst hd
    exact den_const_ne_loc ((den_P none_ a).symm.trans ((ht none_).symm.trans hz))
  · simp [staysClear, oldest, z, a, T, mayName, kept, Store.bySize, size, hasLocal]

/-- One old variable has to have one new value. -/
theorem needs_once : Breaks false (g (.bvar 0) (mk (.bvar 1))) [y, z] [y, y] ∧
    [(y, y), (z, y)].all samePair = true ∧ staysClear [y, z] [y, y] = true := by
  refine ⟨⟨⟨_, has_g (by omega) (has_loc (by omega) 0) (has_mk (by omega) (has_loc (by omega) 0))⟩,
    fun B hB => ?_⟩, by decide, ?_⟩
  · obtain ⟨A, hA, hy⟩ := typed_g hB none_
    exact den_loc_ne (by decide) ((typed_mk hA none_).1.symm.trans hy)
  · simp [staysClear, oldest, y, z, T, mayName, kept, Store.bySize, size, hasLocal]

/-- A value that stays must not name a variable that is replaced. -/
theorem needs_apart_value : Breaks false (g (.bvar 0) (.bvar 1)) [z, mk y] [y, mk y] ∧
    [(z, y), (mk y, mk y)].all samePair = true ∧ oneToOne [(z, y), (mk y, mk y)] = true := by
  refine ⟨⟨⟨_, has_g (by omega) (has_loc (by omega) 0) (has_mk (by omega) (has_loc (by omega) 0))⟩,
    fun B hB => ?_⟩, by decide, by decide⟩
  obtain ⟨A, hA, hz⟩ := typed_g hB none_
  exact den_loc_ne (by decide) ((typed_mk hA none_).1.symm.trans hz)

/-- Nor must the type of a variable that stays. -/
theorem needs_apart_type : Breaks false (g (.bvar 0) (.bvar 1)) [z, .loc 5 (P y)] [y, .loc 5 (P y)] ∧
    [(z, y), (.loc 5 (P y), .loc 5 (P y))].all samePair = true ∧
    oneToOne [(z, y), (.loc 5 (P y), .loc 5 (P y))] = true := by
  refine ⟨⟨⟨_, has_g (by omega) (has_loc (by omega) 0)
    (.loc (has_P (by omega) (has_loc (by omega) 0)))⟩, fun B hB => ?_⟩, by decide, by decide⟩
  obtain ⟨A, hA, hz⟩ := typed_g hB none_
  exact den_loc_ne (by decide) (((typed_loc hA none_).trans (den_P ..)).symm.trans hz)

/-- The term itself must not name a variable. The comparison does not see this one. -/
theorem needs_free : Breaks false (g (.bvar 0) (mk y)) [z] [y] ∧ accepts .bySize 24 [z] [y] = true := by
  refine ⟨⟨⟨_, has_g (by omega) (has_loc (by omega) 0) (has_mk (by omega) (has_loc (by omega) 0))⟩,
    fun B hB => ?_⟩, lets_through⟩
  obtain ⟨A, hA, hz⟩ := typed_g hB none_
  exact den_loc_ne (by decide) ((typed_mk hA none_).1.symm.trans hz)

/-- Nor must the type of a constant. -/
theorem needs_free_constants : Breaks true (g (.bvar 0) (.const 7 [])) [z] [y] ∧
    accepts .bySize 24 [z] [y] = true := by
  refine ⟨⟨⟨_, has_g (by omega) (has_loc (by omega) 0)
    (.const (d := ⟨[], P y, none⟩) (by omega) rfl rfl (by simp))⟩, fun B hB => ?_⟩, lets_through⟩
  obtain ⟨A, hA, hz⟩ := typed_g hB none_
  obtain ⟨_, d, hd, ht⟩ := typed_const hA
  simp only [world, plain, ite_true, Option.some.injEq] at hd; subst hd
  exact den_loc_ne (by decide) ((den_P none_ y).symm.trans ((ht none_).symm.trans hz))

/-- A type that names a replaced variable is not the type of the new term. -/
theorem needs_type_test : Typed (world false) (fun _ => True) 8 [] (fill [y] 0 (mk (.bvar 0))) (P y) ∧
    ¬ Typed (world false) (fun _ => True) 8 [] (fill [z] 0 (mk (.bvar 0))) (P y) ∧
    accepts .bySize 24 [z] [y] = true ∧ typeStays .bySize [z] [y] (P y) = false := by
  refine ⟨has_mk (by omega) (has_loc (by omega) 0), fun h => ?_, lets_through, ?_⟩
  · exact den_loc_ne (by decide) ((den_P none_ y).symm.trans (typed_mk h none_).1)
  · simp [typeStays, oldest, z, y, T, P, Store.bySize, size, hasLocal]

/-- The constants that were read have to be visible. -/
theorem needs_visible : Typed (world false) (fun _ => True) 6 [] a T ∧
    ∀ B, ¬ Typed (world false) (fun _ => True) 5 [] a B :=
  ⟨has_a (by omega), fun _ h => absurd (typed_const h).1 (by omega)⟩

/-- The parameters written in the term have to be declared. -/
theorem needs_levels : (∃ A, Typed (world false) (fun u => u = 0) 8 [] (.sort (.param 0)) A) ∧
    ∀ B, ¬ Typed (world false) (fun _ => False) 8 [] (.sort (.param 0)) B :=
  ⟨⟨_, .sort rfl⟩, fun _ h => typed_sort h⟩

/-- A term that never passed may have no type at all. -/
theorem needs_passed : ∀ B, ¬ Typed (world false) (fun _ => True) 8 [] (mk S) B := fun B h => by
  obtain ⟨_, A, hA, hT⟩ := typed_mk h none_
  obtain ⟨_, d, hd, ht⟩ := typed_const hA
  simp only [world, plain, Option.some.injEq] at hd; subst hd
  have := congrFun ((ht none_).symm.trans hT) .sort
  simp [den, T, constant, instL] at this

/-! ### What the wider rule adds -/

/-- Two old variables may become one, which the comparison refuses. -/
theorem may_merge : Replaced (world false) (fun _ => True) 8 [z, z] [y, z] ∧
    accepts .bySize 24 [z, z] [y, z] = false := by
  refine ⟨⟨rfl, ?_, ?_, ?_⟩, ?_⟩
  · simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl)
    · exact .inr ⟨0, T, rfl, trivial, has_loc (by omega) 1⟩
    · exact .inl rfl
  · simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl) q (rfl | rfl) <;> simp [y, z]
  · simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl) q (rfl | rfl) hne j A hq <;> simp_all [y, z, T, kept, Names]
  · simp [accepts, oneToOne, y, z, T]

/-- The new value may be any term of the type, which the comparison refuses too. -/
theorem may_be_value : Replaced (world false) (fun _ => True) 8 [a] [y] ∧
    accepts .bySize 24 [a] [y] = false := by
  refine ⟨⟨rfl, ?_, ?_, ?_⟩, ?_⟩
  · simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false]
    rintro p rfl
    exact .inr ⟨0, T, rfl, trivial, has_a (by omega)⟩
  · simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false]
    rintro p rfl q rfl; simp
  · simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false]
    rintro p rfl q rfl hne j A hq; simp_all [y, T, kept, Names]
  · simp [accepts, samePair, y, a, T]

/-- A value that stays may name a new variable, which the comparison refuses too. -/
theorem may_name_new : Replaced (world false) (fun _ => True) 8 [z, mk z] [y, mk z] ∧
    accepts .bySize 24 [z, mk z] [y, mk z] = false := by
  refine ⟨⟨rfl, ?_, ?_, ?_⟩, ?_⟩
  · simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl)
    · exact .inr ⟨0, T, rfl, trivial, has_loc (by omega) 1⟩
    · exact .inl rfl
  · simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl) q (rfl | rfl) <;> simp [y, z, mk]
  · simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl) q (rfl | rfl) hne j A hq <;> simp_all [y, z, mk, T, kept, Names]
    intro h1; omega
  · simp [accepts, samePair, oneToOne, oldest, y, z, mk, T, mayName, isRenamed, kept, Store.bySize, size, hasLocal]

/-- The walk lets a younger value through that names another variable. -/
theorem lets_through_walk : accepts .bySize 24 [z, mk (.loc 5 T)] [y, mk (.loc 5 T)] = true := by
  have h : oneToOne [(z, y), (mk (.loc 5 T), mk (.loc 5 T))] = true := by decide
  simp only [accepts, List.zip_cons_cons, List.zip_nil_left, h]
  simp [samePair, oldest, y, z, mk, T, mayName, isRenamed, kept, Store.bySize, size, hasLocal]

end Reuse

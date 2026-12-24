-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

/-! A small typed calculus with universe levels, constants, let and the variables of a checker. -/

namespace Reuse

inductive Level where
  | zero
  | succ (l : Level)
  | max (a b : Level)
  | imax (a b : Level)
  | param (u : Nat)
deriving DecidableEq

namespace Level

def eval (v : Nat → Nat) : Level → Nat
  | zero => 0
  | succ l => eval v l + 1
  | max a b => Nat.max (eval v a) (eval v b)
  | imax a b => if eval v b = 0 then 0 else Nat.max (eval v a) (eval v b)
  | param u => v u

def subst (f : Nat → Level) : Level → Level
  | zero => zero
  | succ l => succ (subst f l)
  | max a b => max (subst f a) (subst f b)
  | imax a b => imax (subst f a) (subst f b)
  | param u => f u

/-- Every parameter written in the level is in the list. -/
def Declared (U : Nat → Prop) : Level → Prop
  | zero => True
  | succ l => Declared U l
  | max a b => Declared U a ∧ Declared U b
  | imax a b => Declared U a ∧ Declared U b
  | param u => U u

/-- Two levels are the same if they agree for all values of their parameters. -/
def Same (a b : Level) : Prop := ∀ v, eval v a = eval v b

end Level

/-- `loc i T` is a variable of the checker. It is the pair of a number and its type, so two are
the same one exactly if both agree. `bvar` is a variable bound inside the term. -/
inductive Term where
  | bvar (i : Nat)
  | loc (i : Nat) (type : Term)
  | sort (l : Level)
  | const (c : Nat) (ls : List Level)
  | app (f a : Term)
  | lam (A b : Term)
  | pi (A B : Term)
  | letE (A v b : Term)
deriving DecidableEq

namespace Term

/-- Raises the bound variables from `c` on by `n`. The type of a checker variable is closed. -/
def up (n : Nat) : Nat → Term → Term
  | c, bvar i => if i < c then bvar i else bvar (i + n)
  | _, loc i T => loc i T
  | _, sort l => sort l
  | _, const k ls => const k ls
  | c, app f a => app (up n c f) (up n c a)
  | c, lam A b => lam (up n c A) (up n (c + 1) b)
  | c, pi A B => pi (up n c A) (up n (c + 1) B)
  | c, letE A v b => letE (up n c A) (up n c v) (up n (c + 1) b)

/-- Puts `a` for the bound variable `k`. -/
def put (a : Term) : Nat → Term → Term
  | k, bvar i => if i < k then bvar i else if i = k then up k 0 a else bvar (i - 1)
  | _, loc i T => loc i T
  | _, sort l => sort l
  | _, const c ls => const c ls
  | k, app f b => app (put a k f) (put a k b)
  | k, lam A b => lam (put a k A) (put a (k + 1) b)
  | k, pi A B => pi (put a k A) (put a (k + 1) B)
  | k, letE A v b => letE (put a k A) (put a k v) (put a (k + 1) b)

/-- A closure: the term with the captured values for its loose variables. The values are closed. -/
def fill (vs : List Term) : Nat → Term → Term
  | k, bvar i => if i < k then bvar i else (vs[i - k]?).getD (bvar i)
  | _, loc i T => loc i T
  | _, sort l => sort l
  | _, const c ls => const c ls
  | k, app f b => app (fill vs k f) (fill vs k b)
  | k, lam A b => lam (fill vs k A) (fill vs (k + 1) b)
  | k, pi A B => pi (fill vs k A) (fill vs (k + 1) B)
  | k, letE A v b => letE (fill vs k A) (fill vs k v) (fill vs (k + 1) b)

def instL (f : Nat → Level) : Term → Term
  | bvar i => bvar i
  | loc i T => loc i (instL f T)
  | sort l => sort (l.subst f)
  | const c ls => const c (ls.map (·.subst f))
  | app g a => app (instL f g) (instL f a)
  | lam A b => lam (instL f A) (instL f b)
  | pi A B => pi (instL f A) (instL f B)
  | letE A v b => letE (instL f A) (instL f v) (instL f b)

/-- Bound variables below `k` only. -/
def Below : Nat → Term → Prop
  | k, bvar i => i < k
  | _, loc _ _ => True
  | _, sort _ => True
  | _, const _ _ => True
  | k, app f a => Below k f ∧ Below k a
  | k, lam A b => Below k A ∧ Below (k + 1) b
  | k, pi A B => Below k A ∧ Below (k + 1) B
  | k, letE A v b => Below k A ∧ Below k v ∧ Below (k + 1) b

/-- The term names no variable of the checker. -/
def NoLocals : Term → Prop
  | bvar _ => True
  | loc _ _ => False
  | sort _ => True
  | const _ _ => True
  | app f a => NoLocals f ∧ NoLocals a
  | lam A b => NoLocals A ∧ NoLocals b
  | pi A B => NoLocals A ∧ NoLocals B
  | letE A v b => NoLocals A ∧ NoLocals v ∧ NoLocals b

/-- The variable `loc i T` stands in the term, or in the type of a variable that stands in it. -/
def Names (i : Nat) (T : Term) : Term → Prop
  | bvar _ => False
  | loc j S => (j = i ∧ S = T) ∨ Names i T S
  | sort _ => False
  | const _ _ => False
  | app f a => Names i T f ∨ Names i T a
  | lam A b => Names i T A ∨ Names i T b
  | pi A B => Names i T A ∨ Names i T B
  | letE A v b => Names i T A ∨ Names i T v ∨ Names i T b

/-- Every universe parameter written in the term is in the list. -/
def LevelsIn (U : Nat → Prop) : Term → Prop
  | bvar _ => True
  | loc _ T => LevelsIn U T
  | sort l => l.Declared U
  | const _ ls => ∀ l ∈ ls, l.Declared U
  | app f a => LevelsIn U f ∧ LevelsIn U a
  | lam A b => LevelsIn U A ∧ LevelsIn U b
  | pi A B => LevelsIn U A ∧ LevelsIn U B
  | letE A v b => LevelsIn U A ∧ LevelsIn U v ∧ LevelsIn U b

/-- Replaces variables of the checker, also in the types of those that stay. -/
def ren (r : Nat → Term → Option Term) : Term → Term
  | bvar i => bvar i
  | loc i T => (r i T).getD (loc i (ren r T))
  | sort l => sort l
  | const c ls => const c ls
  | app f a => app (ren r f) (ren r a)
  | lam A b => lam (ren r A) (ren r b)
  | pi A B => pi (ren r A) (ren r B)
  | letE A v b => letE (ren r A) (ren r v) (ren r b)

end Term

open Term

/-- What the parameters of a constant stand for in one use of it. -/
def assign : List Nat → List Level → Nat → Level
  | p :: ps, l :: ls, u => if u = p then l else assign ps ls u
  | _, _, _ => .zero

structure Decl where
  params : List Nat
  type : Term
  value : Option Term

/-- The constants, each named by its place in the file, and the rules of conversion in use.
`step c` holds further computation rules that belong to the constant `c`. -/
structure World where
  decl : Nat → Option Decl
  step : Nat → Term → Term → Prop
  trans : Bool
  eta : Bool
  irrel : Bool

inductive Statement where
  | typed (Γ : List Term) (t A : Term)
  | equal (Γ : List Term) (t s : Term)

open Statement

/-- What can be judged with the parameters `U` and the constants before the place `n`. -/
inductive Holds (W : World) (U : Nat → Prop) (n : Nat) : Statement → Prop where
  | sort {Γ l} : l.Declared U → Holds W U n (typed Γ (.sort l) (.sort l.succ))
  | bvar {Γ : List Term} {i A} : Γ[i]? = some A → Holds W U n (typed Γ (.bvar i) (A.up (i + 1) 0))
  | loc {Γ i T l} : Holds W U n (typed [] T (.sort l)) → Holds W U n (typed Γ (.loc i T) T)
  | const {Γ c d ls} : c < n → W.decl c = some d → ls.length = d.params.length →
      (∀ l ∈ ls, l.Declared U) →
      Holds W U n (typed Γ (.const c ls) (d.type.instL (assign d.params ls)))
  | app {Γ f a A B} : Holds W U n (typed Γ f (.pi A B)) → Holds W U n (typed Γ a A) →
      Holds W U n (typed Γ (.app f a) (put a 0 B))
  | lam {Γ A b B l} : Holds W U n (typed Γ A (.sort l)) → Holds W U n (typed (A :: Γ) b B) →
      Holds W U n (typed Γ (.lam A b) (.pi A B))
  | pi {Γ A B l m} : Holds W U n (typed Γ A (.sort l)) → Holds W U n (typed (A :: Γ) B (.sort m)) →
      Holds W U n (typed Γ (.pi A B) (.sort (.imax l m)))
  | letE {Γ A v b B l} : Holds W U n (typed Γ A (.sort l)) → Holds W U n (typed Γ v A) →
      Holds W U n (typed Γ (put v 0 b) B) → Holds W U n (typed Γ (.letE A v b) B)
  | conv {Γ t A B l} : Holds W U n (typed Γ t A) → Holds W U n (typed Γ B (.sort l)) →
      Holds W U n (equal Γ A B) → Holds W U n (typed Γ t B)
  | refl {Γ t} : Holds W U n (equal Γ t t)
  | symm {Γ t s} : Holds W U n (equal Γ t s) → Holds W U n (equal Γ s t)
  | trans {Γ t s r} : W.trans = true → Holds W U n (equal Γ t s) → Holds W U n (equal Γ s r) →
      Holds W U n (equal Γ t r)
  | sorts {Γ l m} : l.Same m → Holds W U n (equal Γ (.sort l) (.sort m))
  | consts {Γ c ls ms} : (∀ v, ls.map (Level.eval v) = ms.map (Level.eval v)) →
      Holds W U n (equal Γ (.const c ls) (.const c ms))
  | apps {Γ f g a b} : Holds W U n (equal Γ f g) → Holds W U n (equal Γ a b) →
      Holds W U n (equal Γ (.app f a) (.app g b))
  | lams {Γ A B a b} : Holds W U n (equal Γ A B) → Holds W U n (equal (A :: Γ) a b) →
      Holds W U n (equal Γ (.lam A a) (.lam B b))
  | pis {Γ A B a b} : Holds W U n (equal Γ A B) → Holds W U n (equal (A :: Γ) a b) →
      Holds W U n (equal Γ (.pi A a) (.pi B b))
  | beta {Γ A b a} : Holds W U n (equal Γ (.app (.lam A b) a) (put a 0 b))
  | zeta {Γ A v b} : Holds W U n (equal Γ (.letE A v b) (put v 0 b))
  | delta {Γ c d v ls} : c < n → W.decl c = some d → d.value = some v →
      ls.length = d.params.length →
      Holds W U n (equal Γ (.const c ls) (v.instL (assign d.params ls)))
  | eta {Γ f A B} : W.eta = true → Holds W U n (typed Γ f (.pi A B)) →
      Holds W U n (equal Γ f (.lam A (.app (f.up 1 0) (.bvar 0))))
  | irrel {Γ P p q l} : W.irrel = true → l.Same .zero → Holds W U n (typed Γ P (.sort l)) →
      Holds W U n (typed Γ p P) → Holds W U n (typed Γ q P) → Holds W U n (equal Γ p q)
  | step {Γ c t s} : c < n → W.step c t s → Holds W U n (equal Γ t s)

abbrev Typed (W : World) (U : Nat → Prop) (n : Nat) (Γ : List Term) (t A : Term) : Prop :=
  Holds W U n (typed Γ t A)

abbrev Equal (W : World) (U : Nat → Prop) (n : Nat) (Γ : List Term) (t s : Term) : Prop :=
  Holds W U n (equal Γ t s)

end Reuse

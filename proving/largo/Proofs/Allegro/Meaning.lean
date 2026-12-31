-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Compiled
import DotnetProofs
import Allegro.Derived
import ConLeche.Verify.Level
import ConLeche.Verify.InstList
open Dotnet ConLeche ConLeche.Rules ConLeche.Expr Depth

/-!
What the numbers in the tables of `Rules` stand for, and what a fact says. Everything here is a relation between a number and a term of con-leche.
A number that was never given stands for nothing, so nothing has to be said about nonsense.
-/

namespace Allegro
abbrev M := Compiled.Diesis.Rules.Rules
abbrev N := Compiled.Diesis.Rules.Node
abbrev F := Compiled.Diesis.Rules.Fact
abbrev W := BitVec 32

def kind (x : N) : W := x.Info &&& 31#32
def loose (x : N) : W := x.Info.sshiftRight' 6#32
def marked (x : N) : W := x.Info &&& 32#32
def says (f : F) : W := f.Info &&& 31#32
def number (f : F) : W := f.Info.sshiftRight' 5#32

def nothing : N := ⟨0#32, 0#32, 0#32, 0#32, 0#32⟩
def noFact : F := ⟨0#32, 0#32, 0#32, 0#32⟩

/-- What a table says of each number: its node, and which natural number it is, if it is one. -/
structure Table where
  node : W → N
  value : W → Nat

/-- The second table has what the first one has. -/
def Table.Le (a b : Table) : Prop := ∀ t, kind (a.node t) ≠ 0#32 → b.node t = a.node t ∧ b.value t = a.value t

theorem Table.Le.refl (a : Table) : a.Le a := fun _ _ => ⟨rfl, rfl⟩
theorem Table.Le.trans {a b c : Table} (h : a.Le b) (g : b.Le c) : a.Le c := fun t k => by
  obtain ⟨n, v⟩ := h t k
  obtain ⟨n', v'⟩ := g t (by rw [n]; exact k)
  exact ⟨n'.trans n, v'.trans v⟩

variable (T : Table) (nm : W → Name)

/-- The level with this number. -/
inductive Lv : W → Level → Prop
  | zero {t} : kind (T.node t) = 16#32 → Lv t .zero
  | succ {t l} : kind (T.node t) = 17#32 → Lv (T.node t).First l → Lv t (.succ l)
  | max {t l r} : kind (T.node t) = 18#32 → Lv (T.node t).First l → Lv (T.node t).Second r → Lv t (.max l r)
  | imax {t l r} : kind (T.node t) = 19#32 → Lv (T.node t).First l → Lv (T.node t).Second r → Lv t (.imax l r)
  | param {t} : kind (T.node t) = 20#32 → Lv t (.param (nm (T.node t).First))

/-- The list of levels with this number. -/
inductive Lvs : W → List Level → Prop
  | nil {t} : kind (T.node t) = 21#32 → Lvs t []
  | cons {t l ls} : kind (T.node t) = 22#32 → Lv T nm (T.node t).First l → Lvs (T.node t).Second ls → Lvs t (l :: ls)

/-- The term with this number. -/
inductive Ex : W → Expr → Prop
  | bvar {t} : kind (T.node t) = 1#32 → Ex t (.bvar (T.node t).First.toNat)
  | fvar {t ty} : kind (T.node t) = 2#32 → Ex (T.node t).Second ty → Ex t (.fvar (T.node t).First.toNat ty)
  | sort {t u} : kind (T.node t) = 3#32 → Lv T nm (T.node t).First u → Ex t (.sort u)
  | const {t us} : kind (T.node t) = 4#32 → Lvs T nm (T.node t).Second us → Ex t (.const (nm (T.node t).First) us)
  | app {t f a} : kind (T.node t) = 5#32 → Ex (T.node t).First f → Ex (T.node t).Second a → Ex t (.app f a)
  | lam {t ty b} : kind (T.node t) = 6#32 → Ex (T.node t).First ty → Ex (T.node t).Second b → Ex t (.lam ty b)
  | pi {t ty b} : kind (T.node t) = 7#32 → Ex (T.node t).First ty → Ex (T.node t).Second b → Ex t (.forallE ty b)
  | letE {t ty v b} : kind (T.node t) = 8#32 → Ex (T.node t).First ty → Ex (T.node t).Second v → Ex (T.node t).Third b → Ex t (.letE ty v b)
  | nat {t} : kind (T.node t) = 9#32 → Ex t (.lit (.natVal (T.value t)))
  /-- A text is there as the name that has only this text in it. -/
  | text {t s} : kind (T.node t) = 10#32 → nm (T.node t).First = .str .anonymous s → Ex t (.lit (.strVal s))
  | proj {t e} : kind (T.node t) = 11#32 → Ex (T.node t).Third e → Ex t (.proj (nm (T.node t).First) (T.node t).Second.toNat e)

/-- The values of a list with this number, the last one first. -/
inductive Vals : W → List Expr → Prop
  | nil {t} : kind (T.node t) = 13#32 → Vals t []
  | cons {t v vs} : kind (T.node t) = 12#32 → Vals (T.node t).First vs → Ex T nm (T.node t).Second v → Vals t (v :: vs)

/-- The last so many values of a list, or arguments of an application, the last one first. -/
inductive Last : Nat → W → List Expr → Prop
  | zero {t} : Last 0 t []
  | succ {k t v vs} : kind (T.node t) = 5#32 ∨ kind (T.node t) = 12#32 → Ex T nm (T.node t).Second v → Last k (T.node t).First vs → Last (k + 1) t (v :: vs)

/-- What is assumed of the parameters: `true` for one that is zero. -/
inductive Assumes : W → List (Bool × Name) → Prop
  | nil {t} : kind (T.node t) = 21#32 → Assumes t []
  | zero {t hs} : kind (T.node t) = 23#32 → kind (T.node (T.node t).First) = 20#32 → Assumes (T.node t).Second hs → Assumes t ((true, nm (T.node (T.node t).First).First) :: hs)
  | positive {t hs} : kind (T.node t) = 24#32 → kind (T.node (T.node t).First) = 20#32 → Assumes (T.node t).Second hs → Assumes t ((false, nm (T.node (T.node t).First).First) :: hs)

/-- A term, a level or a list of levels: what a level can be put into. -/
inductive Thing
  | term (e : Expr)
  | level (l : Level)
  | levels (ls : List Level)

/-- The thing with these levels for the parameters. -/
def Thing.withLevels (ks : List Name) (us : List Level) : Thing → Thing
  | .term e => .term (e.instantiateLevelParams ks us)
  | .level l => .level (l.subst ks us)
  | .levels ls => .levels (ls.map (Level.subst ks us))

def Is (t : W) : Thing → Prop
  | .term e => Ex T nm t e
  | .level l => Lv T nm t l
  | .levels ls => Lvs T nm t ls

def Meets (φ : Name → Nat) (hs : List (Bool × Name)) : Prop := ∀ h ∈ hs, (φ h.2 = 0 ↔ h.1 = true)

variable {T nm}

/-! ### A number stands for one thing -/

theorem Lv.one {t : W} {a b : Level} (h : Lv T nm t a) (g : Lv T nm t b) : a = b := by
  induction h generalizing b with
  | zero k => cases g <;> simp_all
  | succ k _ i => cases g with
    | succ _ g => rw [i g]
    | _ => simp_all
  | max k _ _ i j => cases g with
    | max _ g g' => rw [i g, j g']
    | _ => simp_all
  | imax k _ _ i j => cases g with
    | imax _ g g' => rw [i g, j g']
    | _ => simp_all
  | param k => cases g <;> simp_all

theorem Lvs.one {t : W} {a b : List Level} (h : Lvs T nm t a) (g : Lvs T nm t b) : a = b := by
  induction h generalizing b with
  | nil k => cases g <;> simp_all
  | cons k h _ ih => cases g with
    | nil k' => simp_all
    | cons _ g g' => rw [h.one g, ih g']

theorem Ex.one {t : W} {a b : Expr} (h : Ex T nm t a) (g : Ex T nm t b) : a = b := by
  induction h generalizing b with
  | bvar k => cases g <;> simp_all
  | fvar k _ ih => cases g with
    | fvar _ g => rw [ih g]
    | _ => simp_all
  | sort k h => cases g with
    | sort _ g => rw [h.one g]
    | _ => simp_all
  | const k h => cases g with
    | const _ g => rw [h.one g]
    | _ => simp_all
  | app k _ _ i j => cases g with
    | app _ g g' => rw [i g, j g']
    | _ => simp_all
  | lam k _ _ i j => cases g with
    | lam _ g g' => rw [i g, j g']
    | _ => simp_all
  | pi k _ _ i j => cases g with
    | pi _ g g' => rw [i g, j g']
    | _ => simp_all
  | letE k _ _ _ i j l => cases g with
    | letE _ g g' g'' => rw [i g, j g', l g'']
    | _ => simp_all
  | nat k => cases g <;> simp_all
  | text k h => cases g with
    | text _ g => rw [h] at g; cases g; rfl
    | _ => simp_all
  | proj k _ i => cases g with
    | proj _ g => rw [i g]
    | _ => simp_all

theorem Vals.one {t : W} {a b : List Expr} (h : Vals T nm t a) (g : Vals T nm t b) : a = b := by
  induction h generalizing b with
  | nil k => cases g <;> simp_all
  | cons k _ h ih => cases g with
    | nil k' => simp_all
    | cons _ g g' => rw [h.one g', ih g]

theorem Last.one {k : Nat} {t : W} {a b : List Expr} (h : Last T nm k t a) (g : Last T nm k t b) : a = b := by
  induction h generalizing b with
  | zero => cases g; rfl
  | succ _ h _ ih => cases g with
    | succ _ g g' => rw [h.one g, ih g']

theorem Assumes.one {t : W} {a b : List (Bool × Name)} (h : Assumes T nm t a) (g : Assumes T nm t b) : a = b := by
  induction h generalizing b with
  | nil k => cases g <;> simp_all
  | zero k _ _ ih => cases g with
    | zero _ _ g => rw [ih g]
    | _ => simp_all
  | positive k _ _ ih => cases g with
    | positive _ _ g => rw [ih g]
    | _ => simp_all

theorem Last.length {k : Nat} {t : W} {vs : List Expr} (h : Last T nm k t vs) : vs.length = k := by
  induction h <;> simp_all

theorem Vals.last {t : W} {vs : List Expr} (h : Vals T nm t vs) : Last T nm vs.length t vs := by
  induction h with
  | nil => exact .zero
  | cons k _ h ih => exact .succ (.inr k) h ih

/-! ### It stands for it in every larger table -/

section Grow
variable {T' : Table} (le : T.Le T')
include le

theorem Table.Le.at {t : W} {k : W} (h : kind (T.node t) = k) (n : k ≠ 0#32) : T'.node t = T.node t := (le t (h ▸ n)).1

theorem Lv.grow {t : W} {l : Level} (h : Lv T nm t l) : Lv T' nm t l := by
  induction h with
  | zero k => exact .zero (by rw [le.at k (by decide)]; exact k)
  | succ k _ ih => have e := le.at k (by decide); exact .succ (e ▸ k) (e ▸ ih)
  | max k _ _ i j => have e := le.at k (by decide); exact .max (e ▸ k) (e ▸ i) (e ▸ j)
  | imax k _ _ i j => have e := le.at k (by decide); exact .imax (e ▸ k) (e ▸ i) (e ▸ j)
  | @param t k => have e := le.at k (by decide); rw [← e]; exact .param (e ▸ k)

theorem Lvs.grow {t : W} {l : List Level} (h : Lvs T nm t l) : Lvs T' nm t l := by
  induction h with
  | nil k => exact .nil (by rw [le.at k (by decide)]; exact k)
  | cons k h _ ih => have e := le.at k (by decide); exact .cons (e ▸ k) (e ▸ h.grow le) (e ▸ ih)

theorem Ex.grow {t : W} {x : Expr} (h : Ex T nm t x) : Ex T' nm t x := by
  induction h with
  | bvar k => have e := le.at k (by decide); rw [← e]; exact .bvar (e ▸ k)
  | fvar k _ ih => have e := le.at k (by decide); rw [← e]; exact .fvar (e ▸ k) (e ▸ ih)
  | sort k h => have e := le.at k (by decide); exact .sort (e ▸ k) (e ▸ h.grow le)
  | const k h => have e := le.at k (by decide); rw [← e]; exact .const (e ▸ k) (e ▸ h.grow le)
  | app k _ _ i j => have e := le.at k (by decide); exact .app (e ▸ k) (e ▸ i) (e ▸ j)
  | lam k _ _ i j => have e := le.at k (by decide); exact .lam (e ▸ k) (e ▸ i) (e ▸ j)
  | pi k _ _ i j => have e := le.at k (by decide); exact .pi (e ▸ k) (e ▸ i) (e ▸ j)
  | letE k _ _ _ i j l => have e := le.at k (by decide); exact .letE (e ▸ k) (e ▸ i) (e ▸ j) (e ▸ l)
  | @nat t k => obtain ⟨e, v⟩ := le t (by rw [k]; decide); rw [← v]; exact .nat (e ▸ k)
  | text k h => have e := le.at k (by decide); exact .text (e ▸ k) (e ▸ h)
  | proj k _ i => have e := le.at k (by decide); rw [← e]; exact .proj (e ▸ k) (e ▸ i)

theorem Vals.grow {t : W} {x : List Expr} (h : Vals T nm t x) : Vals T' nm t x := by
  induction h with
  | nil k => exact .nil (by rw [le.at k (by decide)]; exact k)
  | cons k _ h ih => have e := le.at k (by decide); exact .cons (e ▸ k) (e ▸ ih) (e ▸ h.grow le)

theorem Last.grow {k : Nat} {t : W} {x : List Expr} (h : Last T nm k t x) : Last T' nm k t x := by
  induction h with
  | zero => exact .zero
  | succ k h _ ih =>
    have e : T'.node _ = T.node _ := k.elim (fun k => le.at k (by decide)) (fun k => le.at k (by decide))
    exact .succ (e ▸ k) (e ▸ h.grow le) (e ▸ ih)

theorem Assumes.grow {t : W} {x : List (Bool × Name)} (h : Assumes T nm t x) : Assumes T' nm t x := by
  induction h with
  | nil k => exact .nil (by rw [le.at k (by decide)]; exact k)
  | zero k p _ ih =>
    have e := le.at k (by decide); have q := le.at p (by decide)
    have := Assumes.zero (T := T') (nm := nm) (e ▸ k) (by rw [e, q]; exact p) (e ▸ ih)
    rwa [e, q] at this
  | positive k p _ ih =>
    have e := le.at k (by decide); have q := le.at p (by decide)
    have := Assumes.positive (T := T') (nm := nm) (e ▸ k) (by rw [e, q]; exact p) (e ▸ ih)
    rwa [e, q] at this

theorem Is.grow {t : W} {x : Thing} (h : Is T nm t x) : Is T' nm t x := by
  cases x with
  | term => exact Ex.grow le h
  | level => exact Lv.grow le h
  | levels => exact Lvs.grow le h
end Grow

/-! ### What a fact says -/

/-- The parameters and the levels of the constant with this number. -/
structure Declares where
  /-- The names of the level parameters of a constant, by the number of its name. -/
  parameters : W → List Name

def grade (all : Bool) : Grade := if all then .full else .io

/-! What the environment says of recursors, constructors and structures. -/

section Shapes
variable (env : Env)

/-- A recursor that looks at the argument with the number `major`, and whose rules take the first `leading` ones. -/
def RecursorAt (n : Name) (major leading : Nat) : Prop := ∃ cv isK rules, env.find? n = some (.recInfo cv major leading isK rules) ∧ (peelPis (major + 1) cv.type).isSome = true

def ConstructorAt (n : Name) (parameters fields : Nat) (family : Name) : Prop :=
  ∃ cv cvT caps, env.find? n = some (.ctorInfo cv parameters fields family) ∧ (peelPis (parameters + fields) cv.type).isSome = true ∧ env.find? family = some (.indInfo cvT caps)

/-- The first rule that a recursor has for a constructor, and what is marked about it. -/
def RuleAt (n c : Name) (plain only single free : Bool) (fields : Nat) (body : Expr) : Prop :=
  ∃ cv mI rP isK rules rl cvj cnP cnF T, env.find? n = some (.recInfo cv mI rP isK rules) ∧ rules.find? (fun r => r.ctor == c) = some rl ∧ env.find? c = some (.ctorInfo cvj cnP cnF T) ∧
    rl.nfields = fields ∧ body = rl.rhs.lamBody (rP + fields) ∧ (plain = true → rl.fire = .plain) ∧ (only = true → rules = [rl]) ∧ (single = true → isK = true) ∧
    (free = true → iotaNoCert env.find? isK T (recFireLevelCount rl cvj.levelParams) = true)

/-- The rule has these levels for the constructor. -/
def RuleLevelsAt (n c : Name) (ls : List Level) : Prop := ∃ cv mI rP isK rules rl, env.find? n = some (.recInfo cv mI rP isK rules) ∧ rules.find? (fun r => r.ctor == c) = some rl ∧ rl.fire = .levels ls

/-- The projections of a structure, and whether a value of it is the constructor with its projections. -/
def ProjectionsAt (n c : Name) (ps : List Name) (parameters fields : Nat) (eta : Bool) : Prop :=
  ∃ tbl cvT caps, env.findTable? n = some tbl ∧ env.find? n = some (.indInfo cvT caps) ∧ cvT.levelParams = ps ∧ tbl.ctor = c ∧ tbl.levelParams = ps ∧ tbl.numParams = parameters ∧ tbl.numFields = fields ∧
    (eta = true → caps.eta = true ∧ ∃ ci, env.find? c = some ci ∧ ci.toConstantVal.levelParams = ps)

def FieldAt (n : Name) (i : Nat) (body : Expr) : Prop := ∃ tbl, env.findTable? n = some tbl ∧ body = tbl.bodies.getD i default

/-- The constructor that the recursor meets has its levels, parameters and indices, and belongs into its type: what con-leche asks in the third case of its rule. -/
def FitsAt (d : Nat) (e major : Expr) : Prop :=
  ∀ {c us cv mI rP isK rules cj usj cvj cnP cnF T rl}, e.getAppFn = .const c us → env.find? c = some (.recInfo cv mI rP isK rules) → major.getAppFn = .const cj usj → env.find? cj = some (.ctorInfo cvj cnP cnF T) →
    rules.find? (fun r => r.ctor == cj) = some rl →
    Level.isEquivList usj (recFireComparands rl cnP cv.levelParams us cvj.levelParams e.getAppArgs rP).1 = true ∧
    DefEqList env d (major.getAppArgs.take cnP) (recFireComparands rl cnP cv.levelParams us cvj.levelParams e.getAppArgs rP).2 ∧
    CertsF env d (cvj.type.instantiateLevelParams cvj.levelParams usj) major.getAppArgs ∧
    (mI ≠ rP → ∃ residual, ConLeche.piResidual (cvj.type.instantiateLevelParams cvj.levelParams usj) major.getAppArgs = some residual ∧
      DefEqList env d (residual.getAppArgs.drop cnP) ((e.getAppArgs.take mI).drop rP))

/-- The constant with these levels has this type, after so many binders have been opened. -/
def OpenedAt (c : Name) (us : List Level) (n : Nat) (r : Expr) : Prop :=
  ∃ ci fvs, env.find? c = some ci ∧ openPisAtFvars n (ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us) 0 = some (fvs, r)

/-- After so many parameters and fields this is what stands behind them: whatever has to be proved about the rest, nothing more has to be proved about the ones before. -/
def PassedAt (c : Name) (us : List Level) (nP n : Nat) (b : Expr) : Prop :=
  ∃ r, OpenedAt env c us nP r ∧ ∀ k rows, projGuardRowsGo k (nP + n) b = some rows → GuardRows env .zero rows → ∃ rows', projGuardRowsGo (n + k) nP r = some rows' ∧ GuardRows env .zero rows'

/-- The field with this number is a proof, and so are the fields that it needs. -/
def GivesProofAt (c : Name) (us : List Level) (nP n : Nat) : Prop := ∃ r rows, OpenedAt env c us nP r ∧ projGuardRowsGo n nP r = some rows ∧ GuardRows env .zero rows
end Shapes

/-- Whether a mark is there. -/
def has (x k : W) : Bool := !decide (x &&& k = 0#32)

variable (T nm) (D : Declares) (env : Env)

inductive Says (f : F) : Prop
  | reduces {a b} : says f = 1#32 → Ex T nm f.Left a → Ex T nm f.Right b → (∀ d, WS d a → Red env d a b) → Says f
  | equal {a b} : says f = 2#32 → Ex T nm f.Left a → Ex T nm f.Right b → (∀ d, WS d a → WS d b → DefEq env d a b) → Says f
  | typed (all : Bool) {e t} : says f = (if all then 3#32 else 4#32) → Ex T nm f.Left e → Ex T nm f.Right t → (∀ d, WS d e → Infer env (grade all) d e t) → Says f
  | isType (all : Bool) {e u} : says f = (if all then 5#32 else 6#32) → Ex T nm f.Left e → Lv T nm f.Right u →
      (∀ d, WS d e → ∃ s, Infer env (grade all) d e s ∧ Red env d s (.sort u)) → Says f
  /-- The function has got so many arguments. They belong into its type. -/
  | spine (all : Bool) {e b vs} : says f = (if all then 7#32 else 8#32) → Ex T nm f.Left e → Ex T nm f.Right b → Last T nm (number f).toNat f.Left vs →
      (∀ d, WS d e → ∃ t, Infer env (grade all) d e t ∧ Red env d t (b.instantiateList vs) ∧ (number f ≠ 0#32 → t = b.instantiateList vs)) → Says f
  | withValues {a b vs} : says f = 9#32 → Ex T nm f.Left a → Ex T nm f.Right b → Last T nm (number f).toNat f.Subject vs → b = a.instantiateList vs → Says f
  | withLevels {us x} : says f = 10#32 → kind (T.node f.Subject) = 4#32 → Lvs T nm (T.node f.Subject).Second us → us.length = (D.parameters (T.node f.Subject).First).length →
      Is T nm f.Left x → Is T nm f.Right (x.withLevels (D.parameters (T.node f.Subject).First) us) → Says f
  | openTyped (all : Bool) {e t vs} : says f = (if all then 11#32 else 12#32) → Ex T nm f.Left e → Ex T nm f.Right t → Vals T nm f.Subject vs →
      (∀ d, WS d e → (∀ v ∈ vs, WS d v) → Infer env (grade all) d (e.instantiateList vs) (t.instantiateList vs)) → Says f
  | openType (all : Bool) {e u vs} : says f = (if all then 13#32 else 14#32) → Ex T nm f.Left e → Lv T nm f.Right u → Vals T nm f.Subject vs →
      (∀ d, WS d e → (∀ v ∈ vs, WS d v) → ∃ s, Infer env (grade all) d (e.instantiateList vs) s ∧ Red env d s (.sort u)) → Says f
  | openEqual {a b vs} : says f = 15#32 → Ex T nm f.Left a → Ex T nm f.Right b → Vals T nm f.Subject vs →
      (∀ d, WS d a → WS d b → (∀ v ∈ vs, WS d v) → DefEq env d (a.instantiateList vs) (b.instantiateList vs)) → Says f
  | openLambdas {a b vs} : says f = 16#32 → Ex T nm f.Left a → Ex T nm f.Right b → Vals T nm f.Subject vs →
      (∀ d, WS d a → WS d b → (∀ v ∈ vs, WS d v) → DefEqLams env d (a.instantiateList vs) (b.instantiateList vs) ∨
        DefEq env d (a.instantiateList vs) (b.instantiateList vs) ∧ ∃ t t', Infer env .full d (a.instantiateList vs) t ∧ Infer env .full d (b.instantiateList vs) t' ∧ DefEq env d t t') → Says f
  | atMost {l r hs} : says f = 17#32 → Lv T nm f.Left l → Lv T nm f.Right r → Assumes T nm f.Subject hs →
      (∀ φ, Meets φ hs → (l.eval φ : Int) ≤ r.eval φ + (number f).toInt) → Says f
  | sameLevels {us vs} : says f = 18#32 → Lvs T nm f.Left us → Lvs T nm f.Right vs → Level.isEquivList us vs = true → Says f
  | recursor : says f = 19#32 → f.Right.toNat < 2 ^ 24 → f.Subject.toNat < 2 ^ 24 → RecursorAt env (nm f.Left) f.Right.toNat f.Subject.toNat → Says f
  | constructor : says f = 20#32 → f.Right.toNat < 2 ^ 24 → (number f).toNat < 2 ^ 20 → ConstructorAt env (nm f.Left) f.Right.toNat (number f).toNat (nm f.Subject) → Says f
  | rule {b} : says f = 21#32 → ((number f).sshiftRight' 4#32).toNat < 2 ^ 20 → Ex T nm f.Right b →
      RuleAt env (nm f.Left) (nm f.Subject) (has (number f) 1#32) (has (number f) 4#32) (has (number f) 8#32) (has (number f) 2#32) ((number f).sshiftRight' 4#32).toNat b → Says f
  | projections : says f = 22#32 → f.Right.toNat < 2 ^ 24 → ((number f).sshiftRight' 1#32).toNat < 2 ^ 20 → ProjectionsAt env (nm f.Left) (nm f.Subject) (D.parameters f.Left) f.Right.toNat ((number f).sshiftRight' 1#32).toNat (has (number f) 1#32) → Says f
  | field {b} : says f = 23#32 → Ex T nm f.Right b → FieldAt env (nm f.Left) (number f).toNat b → Says f
  /-- The last arguments, the last one first. -/
  | equalLast {a b as bs} : says f = 24#32 → Ex T nm f.Left a → Ex T nm f.Right b → Last T nm (number f).toNat f.Left as → Last T nm (number f).toNat f.Right bs →
      (∀ d, WS d a → WS d b → DefEqList env d as bs) → Says f
  | fits {e major} : says f = 25#32 → Ex T nm f.Left e → Ex T nm f.Right major → (∀ d, WS d e → WS d major → FitsAt env d e major) → Says f
  | ruleLevels {ls} : says f = 26#32 → Lvs T nm f.Right ls → RuleLevelsAt env (nm f.Left) (nm f.Subject) ls → Says f
  | openParameters {us r} : says f = 27#32 → kind (T.node f.Left) = 4#32 → (number f).toNat ≤ 2 ^ 24 → Lvs T nm (T.node f.Left).Second us → Ex T nm f.Right r → WS (number f).toNat r →
      OpenedAt env (nm (T.node f.Left).First) us (number f).toNat r → Says f
  | openFields {us r nP nF F} : says f = 28#32 → kind (T.node f.Left) = 4#32 → (number f).toNat ≤ 2 ^ 24 → f.Subject.toNat ≤ 2 ^ 24 → Lvs T nm (T.node f.Left).Second us → Ex T nm f.Right r → WS f.Subject.toNat r →
      ConstructorAt env (nm (T.node f.Left).First) nP nF F → f.Subject.toNat = nP + (number f).toNat → PassedAt env (nm (T.node f.Left).First) us nP (number f).toNat r → Says f
  | givesProof {us} : says f = 29#32 → kind (T.node f.Left) = 4#32 → Lvs T nm (T.node f.Left).Second us → GivesProofAt env (nm (T.node f.Left).First) us f.Right.toNat (number f).toNat → Says f

variable {T nm D env}

theorem Says.grow {T' : Table} (le : T.Le T') {f : F} (h : Says T nm D env f) : Says T' nm D env f := by
  cases h with
  | reduces k a b p => exact .reduces k (a.grow le) (b.grow le) p
  | equal k a b p => exact .equal k (a.grow le) (b.grow le) p
  | typed all k a b p => exact .typed all k (a.grow le) (b.grow le) p
  | isType all k a b p => exact .isType all k (a.grow le) (b.grow le) p
  | spine all k a b v p => exact .spine all k (a.grow le) (b.grow le) (v.grow le) p
  | withValues k a b v p => exact .withValues k (a.grow le) (b.grow le) (v.grow le) p
  | withLevels k c l n p q =>
    have e := le.at c (by decide)
    exact .withLevels k (e ▸ c) (e ▸ l.grow le) (by rw [e]; exact n) (p.grow le) (by rw [e]; exact q.grow le)
  | openTyped all k a b v p => exact .openTyped all k (a.grow le) (b.grow le) (v.grow le) p
  | openType all k a b v p => exact .openType all k (a.grow le) (b.grow le) (v.grow le) p
  | openEqual k a b v p => exact .openEqual k (a.grow le) (b.grow le) (v.grow le) p
  | openLambdas k a b v p => exact .openLambdas k (a.grow le) (b.grow le) (v.grow le) p
  | atMost k a b v p => exact .atMost k (a.grow le) (b.grow le) (v.grow le) p
  | sameLevels k a b p => exact .sameLevels k (a.grow le) (b.grow le) p
  | recursor k s s' p => exact .recursor k s s' p
  | constructor k s s' p => exact .constructor k s s' p
  | rule k s b p => exact .rule k s (b.grow le) p
  | projections k s s' p => exact .projections k s s' p
  | field k b p => exact .field k (b.grow le) p
  | equalLast k a b v w p => exact .equalLast k (a.grow le) (b.grow le) (v.grow le) (w.grow le) p
  | fits k a b p => exact .fits k (a.grow le) (b.grow le) p
  | ruleLevels k l p => exact .ruleLevels k (l.grow le) p
  | openParameters k c b l r w p => have e := le.at c (by decide); exact .openParameters k (e ▸ c) b (e ▸ l.grow le) (r.grow le) w (e ▸ p)
  | openFields k c b b' l r w p s q => have e := le.at c (by decide); exact .openFields k (e ▸ c) b b' (e ▸ l.grow le) (r.grow le) w (e ▸ p) s (e ▸ q)
  | givesProof k c l p => have e := le.at c (by decide); exact .givesProof k (e ▸ c) (e ▸ l.grow le) (e ▸ p)

end Allegro

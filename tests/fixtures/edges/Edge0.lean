/- The constants of the exhaustive edge comparison (Pairs.lean, Calls.lean). -/
import Lean.Meta.Basic
import Lean.Elab.Command
set_option linter.all false
noncomputable section
namespace E
universe u v
axiom A : Type
axiom B : Type
axiom a : A
axiom a' : A
axiom P : Prop
axiom Q : Prop
axiom p : P
axiom p' : P
axiom q : Q
axiom f : A → A
axiom U : Type 1
axiom pr : A → Prop
axiom px : (x : A) → pr x

-- structures whose parameters a projection function does not read
structure S (t : Type u) where
  le : t → t → Prop
  z : t
structure K (t : Type u) where
  get : A
  act : A → A
structure W (t s : Type) (n : A) where
  one : A
  two : t → s
structure Dep (t : Type) where
  car : A → Type
  val : car a
axiom sA : S A
axiom sB : S B
axiom kA : K A
axiom kA' : K A
axiom kB : K B
axiom wA : W A A a
axiom wB : W A B a'
axiom dA : Dep A
axiom dB : Dep B
@[reducible] def kget1 (t : Type) (k : K t) : A := k.get
def kget2 (t : Type) (k : K t) (_ : A) : A := k.get
def kget0 (_ : A) (t : Type) (k : K t) : A := k.get
@[irreducible] def kact3 (t : Type) (k : K t) : A → A := k.act
def kpar (_h : P) (t : Type) (k : K t) : A := k.get
def kfirst (k : K A) (_t : Type) (_ : A) : A := k.get
opaque kopq (t : Type) (k : K t) : A := k.get
theorem kthm (t : Type) (k : K t) : k.get = k.get := rfl
def kalias (t : Type) : K t → A := kget1 t
def ktag (_ : Type) (x : A) : A := x
axiom tagged : Type → A → A

-- arguments that are proofs, by declaration or only at some instances
axiom hA : (h : P) → A
axiom hB : (h : P) → A → A
axiom hC : (r : Prop) → r → A
axiom hD : (s : Sort u) → s → A
axiom hE : (x : A) → pr x → A
axiom hF : (g : Prop → Prop) → (r : Prop) → g r → A
axiom hG : (h : P) → pr (hA h) → A
axiom FamA : (h : P) → Type
axiom FamB : (h : P) → A → Type
axiom famA : FamA p
axiom famB : FamB p a
inductive FamI (h : P) (x : A) : Type | mk : FamI h x
inductive FamJ (r : Prop) (h : r) : Type | mk : A → FamJ r h
inductive FamS (s : Sort u) (x : s) : Type | mk : FamS s x
inductive FamN : P → A → Type | mk : (h : P) → (x : A) → FamN h x
def dA' (h : P) : A := hA h
def dB' (h : P) (x : A) : A := hB h x
def dC' (_h : P) (x : A) : A := x
def dD' (h : P) : A → A := hB h
opaque oA (h : P) : A := hA h
theorem tA (h : P) : P := h
theorem tB (x : A) (h : pr x) : pr x := h

-- propositions and small types
structure Both (r s : Prop) : Prop where
  l : r
  r : s
structure Sub2 (r : A → Prop) where
  val : A
  prop : r val
inductive KK (t : Type) : Prop | mk : KK t
inductive KI (t : Type) : A → Prop | mk : KI t a
inductive Or2 (r s : Prop) : Prop | inl : r → Or2 r s | inr : s → Or2 r s
inductive Nil1 (t : Type) : Type
inductive Un (t : Type) : Type | mk : Un t
structure Un2 (t : Type) where
  x : PUnit.{1}
  y : KK t
structure Un3 (t : Type) (h : P) : Type where
  x : Un t
axiom un : Un A
axiom un' : Un A
axiom unB : Un B
axiom un2 : Un2 A
axiom un2' : Un2 A
axiom un3 : Un3 A p
axiom un3' : Un3 A p'
axiom kk : KK A
axiom ki : KI A a
axiom ki' : KI A a'
axiom bo : Both P Q
axiom pu : PUnit.{u}
axiom sb : Sub2 pr
axiom sb' : Sub2 pr
axiom o2 : Or2 P Q
axiom nl : Nil1 A
axiom nl' : Nil1 A
axiom fu : A → Un A
axiom fu' : A → Un A
axiom cK : KK A → A
axiom cU : (t : Type) → Un t → A
def kkr (h : KK A) (x : A) : A := KK.rec (motive := fun _ => A) x h
def kir (y : A) (h : KI A y) (x : A) : A := KI.rec (motive := fun _ _ => A) x h
def bor (h : Both P Q) (x : A) : A := Both.rec (motive := fun _ => A) (fun _ _ => x) h
def bol (h : Both P Q) : A := Both.rec (motive := fun _ => A) (fun l _ => hA l) h
def unr (h : Un A) (x : A) : A := Un.rec (motive := fun _ => A) x h
def sbr (h : Sub2 pr) : A := Sub2.rec (motive := fun _ => A) (fun v _ => v) h
def orr (h : Or2 P Q) : P := Or2.rec (fun l => l) (fun _ => p) h
def eqr (x y : A) (h : x = y) (z : FamB p x) : FamB p y := Eq.rec (motive := fun w _ => FamB p w) z h
axiom heq : a = a
axiom heq' : a = a'
axiom zB : FamB p a

-- universes
axiom L1 : Sort u → Type
axiom L2 : Type
axiom l1 : (s : Sort u) → s → A
axiom lc : A → (n : PUnit.{u}) → A
def ld (_ : PUnit.{u}) (x : A) : A := x
axiom lx : Sort u
structure Lv (t : Type u) : Type (max u v) where
  fld : ULift.{v} t
axiom LL : Type (max u v) → Type
axiom ps : PUnit.{u} → PUnit.{v} → A

-- names that a definition hides
def syn : Type := A
@[irreducible] def isyn : Type := A
def fsyn (t : Type) : Type := t
def outP (t : Type) : Type := t
def psyn : Prop := P
def arr : Type := A → A
axiom syna : syn
axiom isyna : isyn
axiom gsyn : syn → A
axiom gisyn : isyn → A
axiom gopt : (t : Type) → (d : t) → (x : optParam t d) → A
axiom gout : (t : outParam Type) → outParam t → A

-- data
axiom nA : Nat → A
axiom bA : Bool → A
axiom sT : String → A
axiom n0 : Nat
def two : Nat := 2
def rn (n : Nat) (x : A) : A := Nat.rec x (fun _ y => f y) n
axiom R : A → A → Prop
axiom R' : A → A → Prop
axiom fr : (x y : A) → R x y → f x = f y
def ql (x : Quot R) : A := Quot.lift f fr x
axiom qx : Quot R
end E
end
-- calls with 63 to 66 arguments: a proof, or the structure of a projection function, around the last place a word can mark
open Lean Meta Elab in
run_meta
  let A := mkConst ``E.A; let P := mkConst ``E.P; let K := mkApp (mkConst ``E.K [.zero]) A
  let as := fun (n : Nat) (t : Expr) => (List.range n).foldl (fun t _ => .forallE `x A t .default) t
  let fs := fun (n : Nat) (t : Expr) => (List.range n).foldl (fun t _ => .lam `x A t .default) t
  for n in [62, 63, 64, 65] do
    addDecl (.axiomDecl { name := .str `E s!"wp{n}", levelParams := [], type := as n (.forallE `h P (.forallE `y A A .default) .default), isUnsafe := false })
    addDecl (.axiomDecl { name := .str `E s!"wT{n}", levelParams := [], type := as n (.forallE `h P (mkSort (.succ .zero)) .default), isUnsafe := false })
    addDecl (.defnDecl { name := .str `E s!"wk{n}", levelParams := [], type := as n (.forallE `k K A .default), value := fs n (.lam `k K (.proj ``E.K 0 (.bvar 0)) .default), hints := .abbrev, safety := .safe })
    addDecl (.defnDecl { name := .str `E s!"we{n}", levelParams := [], type := .forallE `k K (as n A) .default, value := .lam `k K (fs n (.proj ``E.K 0 (.bvar n))) .default, hints := .regular 3, safety := .safe })
  -- a proof first and many arguments after it: the 65th must not be taken for the first
  for n in [62, 63, 64, 65] do
    addDecl (.axiomDecl { name := .str `E s!"wq{n}", levelParams := [], type := .forallE `h P (as n A) .default, isUnsafe := false })
    addDecl (.axiomDecl { name := .str `E s!"wR{n}", levelParams := [], type := .forallE `h P (as n (mkSort (.succ .zero))) .default, isUnsafe := false })
    addDecl (.defnDecl { name := .str `E s!"wd{n}", levelParams := [], type := .forallE `h P (as n A) .default, value := .lam `h P (fs n (.app (mkConst ``E.f) (.bvar 0))) .default, hints := .regular 3, safety := .safe })
    addDecl (.defnDecl { name := .str `E s!"wn{n}", levelParams := [], type := .forallE `x A (as n (.forallE `k K A .default)) .default, value := .lam `x A (fs n (.lam `k K (.proj ``E.K 0 (.bvar 0)) .default)) .default, hints := .abbrev, safety := .safe })

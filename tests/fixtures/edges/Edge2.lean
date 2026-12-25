/- Families of types over a proof and other arguments, for Domains.lean: they are the type of a binder that names earlier binders. -/
import Edge1
set_option linter.all false
noncomputable section
namespace E
universe u v
inductive T1 (h : P) (x : A) : Type | mk : T1 h x
inductive T2 : P → A → Type | mk : (h : P) → (x : A) → T2 h x
inductive T3 (x : A) (h : P) (y : A) : Type | mk : T3 x h y
inductive T4 (r : Prop) (h : r) (x : A) : Type | mk : T4 r h x
inductive T5 (t : Type) (x : t) (h : P) (y : A) : Type | mk : T5 t x h y
inductive T6 (x : A) (h : pr x) (y : A) : Type | mk : T6 x h y
structure T7 (h : P) (x : A) : Type where
  v : A
inductive T8 (h : P) (s : Sort u) (x : s) : Type | mk : T8 h s x
inductive T9 (h : P) (x : A) : Prop | mk : T9 h x
axiom TX : P → A → Type
opaque TO : P → A → Type := fun h x => T1 h x
def TD (h : P) (x : A) : Type := T1 h x
def TE (h : P) (x : A) : Type := T1 h a
@[reducible] def TG (h : P) (x : A) : Type := T1 h x
def TK (h : P) (x : A) : Type := TX h x
open Lean in
run_cmd Elab.Command.liftTermElabM do
  let A := mkConst ``E.A; let P := mkConst ``E.P; let ty := mkSort (.succ .zero)
  let as := fun (n : Nat) (r : Expr) => (List.range n).foldl (fun e _ => .forallE `x A e .default) r
  for n in [62, 63, 64, 65] do
    for (nm, t) in [("TP", Expr.forallE `h P (as n ty) .default), ("TQ", as n (.forallE `h P (.forallE `y A ty .default) .default))] do
      addDecl (.axiomDecl { name := .str `E s!"{nm}x{n}", levelParams := [], type := t, isUnsafe := false })
open Lean in
run_cmd do
  for n in [62, 63, 64, 65] do
    let xs := String.join ((List.range n).map fun i => s!" (x{i} : A)")
    for (nm, bs) in [("TP", " (h : P)" ++ xs), ("TQ", xs ++ " (h : P) (y : A)")] do
      match Parser.runParserCategory (← getEnv) `command s!"inductive {nm}i{n}{bs} : Type | mk" with
      | .ok stx => Elab.Command.elabCommand stx
      | .error e => throwError e
end E
end

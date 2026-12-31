-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Allegro.Judge
open Lean Meta Elab Command

namespace Transport
def root : Name := `Judged
def twin (n : Name) : Name := root ++ n
def deps (c : ConstantInfo) : Array Name := Id.run do
  let mut r := c.type.getUsedConstants
  if let some v := c.value? (allowOpaque := true) then r := r ++ v.getUsedConstants
  if let .inductInfo i := c then r := r ++ i.ctors.toArray
  if let .ctorInfo i := c then r := r.push i.induct
  if let .recInfo i := c then r := r ++ i.all.toArray
  return r
def core : List Name := [`ConLeche.inferTypeCore,`ConLeche.whnf,`ConLeche.isDefEqCore,`ConLeche.ensureSortCore,`ConLeche.whnfCore,`ConLeche.inferTypeIO]
/-- Files whose statements are laws of the core itself: their twins are written by hand. -/
def lawFile (m : Name) : Bool :=
  [`ConLeche.Kernel.TypeChecker, `ConLeche.Verify.BinderLoop, `ConLeche.Verify.InferLeaves, `ConLeche.Verify.InferLemmas,
   `ConLeche.Verify.Knot, `ConLeche.Verify.KnotInduct, `ConLeche.Verify.KnotPres, `ConLeche.Verify.Rules.Bridge,
   `ConLeche.Verify.Rules.InferBridge, `ConLeche.Model.Rules.Recompose].contains m

partial def closure (env : Environment) (x : Name) : StateM (NameSet × Array Name) Unit := do
  if (← get).1.contains x then return
  modify fun s => (s.1.insert x, s.2)
  let some i := env.getModuleIdxFor? x | return
  unless (`ConLeche).isPrefixOf env.header.moduleNames[i.toNat]! do return
  if let some c := env.find? x then for d in deps c do closure env d
  modify fun s => (s.1, s.2.push x)

def tainted (env : Environment) (order : Array Name) : NameSet := Id.run do
  let mut t : NameSet := {}
  for c in core do t := t.insert c
  let mut changed := true
  while changed do
    changed := false
    for x in order do
      if t.contains x then continue
      if let some c := env.find? x then if (deps c).any t.contains then t := t.insert x; changed := true
  return t

def move (t : NameSet) (j : Expr) (e : Expr) : Expr :=
  e.replace fun
    | .const n ls => if t.contains n then some (mkApp (.const (twin n) ls) j) else none
    | _ => none
/- projections `.proj S i x` name their structure -/
partial def moveProj (t : NameSet) (e : Expr) : Expr :=
  if (e.find? fun | .proj s .. => t.contains s | _ => false).isNone then e else
  Core.transform' e
where Core.transform' (e : Expr) : Expr := match e with
  | .proj s i x => .proj (if t.contains s then twin s else s) i (Core.transform' x)
  | .app f a => .app (Core.transform' f) (Core.transform' a)
  | .lam n d b i => .lam n (Core.transform' d) (Core.transform' b) i
  | .forallE n d b i => .forallE n (Core.transform' d) (Core.transform' b) i
  | .letE n d v b i => .letE n (Core.transform' d) (Core.transform' v) (Core.transform' b) i
  | .mdata m x => .mdata m (Core.transform' x)
  | e => e

def close (lam : Bool) (t : NameSet) (e : Expr) : Expr :=
  let j : Expr := .fvar ⟨`theJudge⟩
  let b := (moveProj t (move t j e)).abstract #[j]
  if lam then .lam `J (.const `Judge []) b .default else .forallE `J (.const `Judge []) b .default

elab "transport " ids:ident+ : command => do
  let mut made := 0; let mut byHand := 0
  for id in ids do
    let env ← getEnv
    let (_, (_, order)) := (closure env id.getId).run ({}, #[])
    let t := tainted env order
    for x in order do
      if !t.contains x then continue
      let env ← getEnv
      let some c := env.find? x | continue
      if let some h := env.find? (twin x) then
        -- written by hand (or made before): its statement must be the one the proofs expect
        unless c matches .ctorInfo _ | .recInfo _ do
          unless ← liftTermElabM (withDefault <| isDefEq h.type (close false t c.type)) do
            throwError "{twin x} does not say what is expected: {close false t c.type}"
        byHand := byHand + 1; continue
      let m := env.header.moduleNames[(env.getModuleIdxFor? x).get!.toNat]!
      if lawFile m then
        -- only wanted if something outside of these files uses it
        continue
      let decl? : Option Declaration := match c with
        | .thmInfo v => some <| .thmDecl { v with name := twin x, type := close false t v.type, value := close true t v.value, all := [twin x] }
        | .defnInfo v => some <| .defnDecl { v with name := twin x, type := close false t v.type, value := close true t v.value, all := [twin x] }
        | .opaqueInfo v => some <| .opaqueDecl { v with name := twin x, type := close false t v.type, value := close true t v.value, all := [twin x] }
        | .inductInfo v => some <| .inductDecl v.levelParams (v.numParams + 1)
            [{ name := twin x, type := close false t v.type, ctors := v.ctors.map fun k =>
                { name := twin k, type := close false t (env.find? k).get!.type } }] v.isUnsafe
        | _ => none
      let some d := decl? | continue
      try liftCoreM <| addDecl d
      catch ex => throwError "{x} (in {m}): {ex.toMessageData}"
      if let some e := (← getEnv).find? (twin x) then
        if e.isTheorem || e.isDefinition then made := made + 1
      made := made
  logInfo m!"{made} made, {byHand} there already"
end Transport

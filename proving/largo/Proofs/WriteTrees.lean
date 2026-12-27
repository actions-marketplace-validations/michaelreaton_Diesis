-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import ConLeche.Frontend.ExportC
import ConLeche.Frontend.Prepare
import ConLeche.Frontend.Prelude
import ConLeche.Kernel.NatOpPins
/-!
# Test files as trees

con-leche's own reader reads a file, and this writes its declarations as trees, each tree once: `n5` a number, `t2 7 8` a tree with
tag 2 and the trees of lines 7 and 8, `d 9` the tree of line 9 is a declaration.  For tests only.
-/
open ConLeche
namespace Dump
structure St where
  out : IO.FS.Handle
  next : Nat := 0
  seen : Std.HashMap String Nat := {}
  names : Std.HashMap Name Nat := {}
  exprs : Std.HashMap ConLeche.Expr Nat := {}
abbrev D := StateRefT St IO
def line (s : String) : D Nat := do
  let st ← get
  match st.seen[s]? with
  | some i => return i
  | none =>
    st.out.putStrLn s
    set { st with next := st.next + 1, seen := st.seen.insert s st.next }
    return st.next
def num (n : Nat) : D Nat := line s!"n{n}"
def tree (t : Nat) (xs : List Nat) : D Nat := line (xs.foldl (fun s x => s!"{s} {x}") s!"t{t}")
def list (f : α → D Nat) (xs : List α) : D Nat := do
  let mut l ← tree 0 []
  for x in xs.reverse do l ← tree 1 [← f x, l]
  return l
def boxed (k : Nat) (n : Nat) : D Nat := do
  let mut i ← num n
  for _ in [0:k] do i ← tree 0 [i]
  return i
def bool (b : Bool) : D Nat := tree (if b then 1 else 0) []
def text (s : String) : D Nat := list (fun c : Char => boxed 4 c.toNat) s.toList
partial def name (n : Name) : D Nat := do
  if let some i := (← get).names[n]? then return i
  let i ← match n with
    | .anonymous => tree 0 []
    | .str p s => do tree 1 [← name p, ← text s]
    | .num p k => do tree 2 [← name p, ← num k]
  modify fun s => { s with names := s.names.insert n i }
  return i
partial def level (l : Level) : D Nat := do
  match l with
  | .zero => tree 0 []
  | .succ u => tree 1 [← level u]
  | .max u v => tree 2 [← level u, ← level v]
  | .imax u v => tree 3 [← level u, ← level v]
  | .param n => tree 4 [← name n]
partial def expr (e : ConLeche.Expr) : D Nat := do
  if let some i := (← get).exprs[e]? then return i
  let i ← match e with
    | .bvar i => do tree 0 [← num i]
    | .fvar i t => do tree 1 [← num i, ← expr t]
    | .sort u => do tree 2 [← level u]
    | .const n us => do tree 3 [← name n, ← list level us]
    | .app f a => do tree 4 [← expr f, ← expr a]
    | .lam t b => do tree 5 [← expr t, ← expr b]
    | .forallE t b => do tree 6 [← expr t, ← expr b]
    | .letE t v b => do tree 7 [← expr t, ← expr v, ← expr b]
    | .lit (.natVal n) => do tree 8 [← tree 0 [← num n]]
    | .lit (.strVal s) => do tree 8 [← tree 1 [← text s]]
    | .lit (.byteArrayVal b) => do tree 8 [← tree 2 [← tree 0 [← tree 0 [← list (fun c : UInt8 => boxed 3 c.toNat) b.data.toList]]]]
    | .proj s i e => do tree 9 [← name s, ← num i, ← expr e]
  modify fun s => { s with exprs := s.exprs.insert e i }
  return i
def cval (v : ConstantVal) : D Nat := do tree 0 [← name v.name, ← list name v.levelParams, ← expr v.type]
def hint : ReducibilityHint → D Nat
  | .opaque => tree 0 []
  | .abbrev => tree 1 []
  | .regular h => do tree 2 [← num h]
def option (f : α → D Nat) : Option α → D Nat
  | none => tree 0 []
  | some a => do tree 1 [← f a]
def rule (r : RecRule) : D Nat := do
  let fire ← match r.fire with
    | .plain => tree 0 []
    | .nested l p => do tree 1 [← list level l, ← list expr p]
    | .levels l => do tree 2 [← list level l]
  tree 0 [← name r.ctor, ← num r.nfields, fire, ← expr r.rhs]
def info : ConstantInfo → D Nat
  | .axiomInfo v => do tree 0 [← cval v]
  | .defnInfo v e h => do tree 1 [← cval v, ← expr e, ← hint h]
  | .thmInfo v => do tree 2 [← cval v]
  | .indInfo v c => do
    let flags ← option (fun f : IndFlags => do tree 0 [← bool f.isImpredicative, ← bool f.isK, ← bool f.hasProjections, ← bool f.hasEta, ← bool f.hasLargeElim]) c.flags
    let caps ← tree 0 [← bool c.eta, ← list name c.all, ← num c.nparams, ← num c.nIdx, ← list name c.ctors, ← bool c.neverZero, flags]
    tree 3 [← cval v, caps]
  | .ctorInfo v p f i => do tree 4 [← cval v, ← num p, ← num f, ← name i]
  | .recInfo v m p k rs => do tree 5 [← cval v, ← num m, ← num p, ← bool k, ← list rule rs]
def declaration : Declaration → D Nat
  | .axiomDecl v => do tree 0 [← cval v]
  | .defnDecl v e h => do tree 1 [← cval v, ← expr e, ← hint h]
  | .thmDecl v e => do tree 2 [← cval v, ← expr e]
  | .opaqueDecl v e => do tree 3 [← cval v, ← expr e]
  | .indDecl b n => do tree 4 [← list info b, ← num n]
  | .quotDecl k v => do tree 5 [← tree (match k with | .type => 0 | .ctor => 1 | .lift => 2 | .ind => 3 | .sound => 4) [], ← cval v]
def pins (p : NatOpPinSet) : D Nat := do
  let e := list expr
  let t := list (fun (x : Name × ConLeche.Expr) => do tree 0 [← name x.1, ← expr x.2])
  tree 0 [← text p.toolchain, ← expr p.divPin, ← expr p.modPin, ← expr p.gcdPin, ← expr p.landPin, ← expr p.lorPin, ← expr p.xorPin, ← expr p.shiftLeftPin, ← expr p.shiftRightPin,
    ← expr p.stringPin, ← expr p.ofListPin, ← e p.divProofs, ← e p.modProofs, ← e p.gcdProofs, ← e p.landProofs, ← e p.lorProofs, ← e p.xorProofs, ← e p.shiftLeftProofs, ← e p.shiftRightProofs,
    ← e p.stringProofs, ← e p.ofListProofs, ← e p.charOfNatProofs, ← t p.divTypePins, ← t p.modTypePins, ← t p.gcdTypePins, ← t p.landTypePins, ← t p.lorTypePins, ← t p.xorTypePins,
    ← t p.shiftLeftTypePins, ← t p.shiftRightTypePins, ← t p.stringTypePins, ← t p.ofListTypePins, ← t p.charOfNatTypePins]

/-- One file.  With `whole`, prepared as con-leche does it, with its prelude and its pins. -/
def file (source target : String) (whole : Bool) : IO Unit := do
  match Frontend.parseExportD (← IO.FS.readFile source) with
  | .error _ => IO.FS.writeFile target "e\n"
  | .ok r =>
    let out ← IO.FS.Handle.mk target .write
    let mut ds := r.decls
    if whole then
      match Frontend.builtinPreludeE with
      | .ok p => ds := Frontend.preparePrelude p ds
      | .error _ => throw (.userError "prelude")
    discard <| (do
      if whole then
        let p ← list pins natOpPinSets
        out.putStrLn s!"p {p}"
      for d in ds do
        let i ← declaration d
        out.putStrLn s!"d {i}" : D Unit).run { out }
end Dump

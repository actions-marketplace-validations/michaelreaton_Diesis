-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Translator
open Lean Meta Elab Command
set_option linter.unusedVariables false
namespace Machine

/-- `encode T` makes the trees of a type of data, one branch for each constructor, and shows that they are different. -/
elab "encode " ids:ident* : command => do
  for id in ids do
    let T ← liftCoreM <| realizeGlobalConstNoOverload id
    let .inductInfo info ← getConstInfo T | throwError "{T}"
    unless info.numParams == 0 && info.numIndices == 0 do throwError "{T} has parameters"
    let f := s!"{T}".replace "." "_"
    let mut alts := ""
    for k in info.ctors do
      let n ← liftTermElabM <| forallTelescope (← getConstInfo k).type fun xs _ => pure xs.size
      let ci ← getConstInfoCtor k
      let xs := (List.range n).map fun i => s!"x{i}"
      let ts ← liftTermElabM <| forallTelescope ci.type fun xs _ => xs.toList.mapM fun x => do return (← inferType x).isConstOf T
      let vs := (xs.zip ts).map fun (x, self) => if self then s!"enc_{f} {x}" else s!"enc {x}"
      alts := alts ++ s!"\n  | @{k} {" ".intercalate xs} => .con {ci.cidx} [{", ".intercalate vs}]"
    let run (s : String) : CommandElabM Unit := do
      match Parser.runParserCategory (← getEnv) `command s with
      | .ok stx => elabCommand stx
      | .error e => throwError "{e}\n{s}"
    run s!"def Machine.enc_{f} : {T} → Machine.Val{alts}"
    run s!"instance Machine.inst_{f} : Machine.Enc {T} := ⟨Machine.enc_{f}⟩"
    let close := s!"first | (exfalso; simp [Machine.enc_{f}] at h; done) | rfl | (simp only [Machine.enc_{f}, Machine.Val.con.injEq, List.cons.injEq, and_true, true_and, Machine.enc_inj] at h; grind)"
    let start := if info.isRec then "intro a\n  induction a <;> intro b h <;> cases b" else "intro a b h\n  cases a <;> cases b"
    try
     run s!"theorem Machine.inj_{f} : ∀ a b : {T}, Machine.enc_{f} a = Machine.enc_{f} b → a = b := by\n  {start} <;> {close}"
     if (← getEnv).contains (.str `Machine s!"inj_{f}") then
      run s!"instance Machine.instInj_{f} : Machine.EncInj {T} := ⟨fun h => Machine.inj_{f} _ _ h⟩"
     else logInfo m!"no injectivity: {T}"
    catch _ => logInfo m!"no injectivity: {T}"

/-- Values from trees. Nothing is proved about this: what it gives is compared with the tree. -/
class Dec (α : Type) where
  dec : Val → Option α
export Dec (dec)
def decList (f : Val → Option α) (v : Val) : Option (List α) :=
  if v.tag = 1 then some [] else if v.tag = 2 then do
    let a ← f (v.part 0)
    let l ← decList f (v.part 1)
    some (a :: l)
  else none
partial_fixpoint
instance : Dec Bool := ⟨fun v => if v.tag = 1 then some false else some true⟩
instance : Dec Nat := ⟨fun v => some v.asNumber⟩
instance [Dec α] : Dec (List α) := ⟨decList dec⟩
instance [Dec α] : Dec (Array α) := ⟨fun v => do let l : List α ← dec (v.part 0); some l.toArray⟩
instance [Dec α] : Dec (Option α) := ⟨fun v => if v.tag = 1 then some none else do let a : α ← dec (v.part 0); some (some a)⟩
instance [Dec α] [Dec β] : Dec (α × β) := ⟨fun v => do let a : α ← dec (v.part 0); let b : β ← dec (v.part 1); some (a, b)⟩
def numberIn (depth : Nat) (v : Val) : Nat := match depth with
  | 0 => v.asNumber
  | d + 1 => numberIn d (v.part 0)
instance : Dec Char := ⟨fun v => some (Char.ofNat (numberIn 4 v))⟩
instance : Dec UInt8 := ⟨fun v => some ⟨BitVec.ofNat 8 (numberIn 3 v)⟩⟩
instance : Dec String := ⟨fun v => do let l : List Char ← dec v; some (String.ofList l)⟩
instance : Dec ByteArray := ⟨fun v => do let a : Array UInt8 ← dec (v.part 0); some ⟨a⟩⟩

/-- `decode T` makes a function that reads trees as values of a type. -/
elab "decode " ids:ident* : command => do
  for id in ids do
    let T ← liftCoreM <| realizeGlobalConstNoOverload id
    let .inductInfo info ← getConstInfo T | throwError "{T}"
    let f := s!"{T}".replace "." "_"
    let mut body := "none"
    for k in info.ctors.reverse do
      let ci ← getConstInfoCtor k
      let ts ← liftTermElabM <| forallTelescope ci.type fun xs _ => xs.toList.mapM fun x => do return (← inferType x).isConstOf T
      let mut reads := ""
      for t in ts, i in [0:ts.length] do
        reads := reads ++ s!"let x{i} ← {if t then s!"Machine.dec_{f}" else "Machine.dec"} (v.part {i}); "
      let xs := " ".intercalate ((List.range ts.length).map fun i => s!"x{i}")
      body := s!"if v.tag = {ci.cidx + 1} then (do {reads}some (@{k} {xs})) else {body}"
    let run (s : String) : CommandElabM Unit := do
      match Parser.runParserCategory (← getEnv) `command s with
      | .ok stx => elabCommand stx
      | .error e => throwError "{e}\n{s}"
    run s!"def Machine.dec_{f} (v : Machine.Val) : Option {T} := {body}{if info.isRec then "\npartial_fixpoint" else ""}"
    run s!"instance Machine.instDec_{f} : Machine.Dec {T} := ⟨Machine.dec_{f}⟩"

namespace Compile
/-- strongly connected parts, callees first -/
partial def components (calls : Array (Array Nat)) : Array (Array Nat) := Id.run do
  let n := calls.size
  let mut st : (Array (Option Nat) × Array Nat × Array Bool × Array Nat × Nat × Array (Array Nat)) :=
    (Array.replicate n none, Array.replicate n 0, Array.replicate n false, #[], 0, #[])
  let rec visit (v : Nat) (st : (Array (Option Nat) × Array Nat × Array Bool × Array Nat × Nat × Array (Array Nat))) :
      (Array (Option Nat) × Array Nat × Array Bool × Array Nat × Nat × Array (Array Nat)) := Id.run do
    let (num, low, on, stack, k, out) := st
    let mut s := (num.set! v (some k), low.set! v k, on.set! v true, stack.push v, k + 1, out)
    for w in calls[v]! do
      match s.1[w]! with
      | none =>
        s := visit w s
        s := { s with 2 := { s.2 with 1 := s.2.1.set! v (min s.2.1[v]! s.2.1[w]!) } }
      | some nw => if s.2.2.1[w]! then s := { s with 2 := { s.2 with 1 := s.2.1.set! v (min s.2.1[v]! nw) } }
    let (num, low, on, stack, k, out) := s
    if low[v]! == num[v]!.get! then
      let i := stack.findIdx? (· == v) |>.get!
      let part := stack.extract i stack.size
      let mut on := on
      for w in part do on := on.set! w false
      return (num, low, on, stack.extract 0 i, k, out.push part)
    return s
  for v in [0:n] do if st.1[v]!.isNone then st := visit v st
  return st.2.2.2.2.2

def andList (xs : List Expr) : Expr := match xs with
  | [] => mkConst ``True
  | [x] => x
  | x :: xs => mkApp2 (mkConst ``And) x (andList xs)
def andMk (ts : List Expr) (ps : List Expr) : Expr := match ts, ps with
  | _ :: [], p :: _ => p
  | t :: ts, p :: ps => mkApp4 (mkConst ``And.intro) t (andList ts) p (andMk ts ps)
  | _, _ => mkConst ``True.intro
def andGet (ts : List Expr) (k : Nat) (h : Expr) : Expr := match ts, k with
  | [_], _ => h
  | t :: ts, 0 => mkApp3 (mkConst ``And.left) t (andList ts) h
  | t :: ts, k + 1 => andGet ts k (mkApp3 (mkConst ``And.right) t (andList ts) h)
  | [], _ => h

def below (n : Expr) (k : Expr → Expr → MetaM Expr) : MetaM Expr :=
  withLocalDeclD `m (mkConst ``Nat) fun m => do
    withLocalDeclD `h (← mkAppM ``LT.lt #[m, n]) fun h => do mkLambdaFVars #[m, h] (← k m h)
def below' (n : Expr) (k : Expr → MetaM Expr) : MetaM Expr :=
  withLocalDeclD `m (mkConst ``Nat) fun m => do
    withLocalDeclD `h (← mkAppM ``LT.lt #[m, n]) fun h => do mkForallFVars #[m, h] (← k m)
def callOut (O ops ans n : Expr) (j : Nat) : MetaM Expr :=
  below n fun m _ => return mkAppN (mkConst (nm "ok" j)) #[O, ops, ans, m]
def callIn (n ih : Expr) (stmts : List Expr) (k : Nat) : MetaM Expr :=
  below n fun m h => return andGet (stmts.map fun s => s.replaceFVar n m) k (mkApp2 ih m h)

/-- The kernel says yes at once, or this is an error here. -/
def add (d : Declaration) : MetaM Unit := do
  match (← getEnv).addDeclCore 0 0 d none with
  | .ok env => setEnv env
  | .error e => throwError (e.toMessageData {})

/-- `target` is a function of the operations of the judge. Makes `Machine.code.i`, `Machine.program` and `Machine.ok.i`. -/
def translate (targets : Array (Expr × Array Bool)) (prove : Bool) : MetaM Unit := do
  let opsTy := mkApp (mkConst ``ConLeche.CheckerOps) (.const ``ConLeche.CheckM [.zero])
  withLocalDeclD `O (mkConst ``Oracle) fun O => withLocalDeclD `ops opsTy fun ops => do
  withLocalDeclD `answers (← mkAppOptM ``Answers #[O, ops, none, none, none, none]) fun ans => withLocalDeclD `n (mkConst ``Nat) fun n => do
    let mut st : State := {}
    for (target, kinds) in targets do
      let f := target.beta #[ops]
      let key ← forallBoundedTelescope (← inferType f) kinds.size fun xs _ => mkLambdaFVars xs (mkAppN f xs).headBeta
      st := { st with specs := st.specs.push { key, kinds }, index := st.index.insert key st.specs.size }
    let env' : Env' := { prove := false, ops, answers := ans, oracle := O, n, callee := fun _ => none }
    let mut codes := #[]
    let mut calls := #[]
    while codes.size < st.specs.size do
      let ((code, _), st') ← try ((body codes.size).run env').run st
        catch ex => do
          let s ← ex.toMessageData.toString
          pure ((mkConst ``Code.stuck, O), { st with calls := #[], holes := st.holes.push (codes.size, s!"WHOLE: {s}") })
      codes := codes.push code; calls := calls.push st'.calls; st := st'
    let name (i : Nat) : MessageData := m!"{i} {(st.specs[i]!.key)}"
    logInfo m!"{st.specs.size} functions, {st.holes.size} stuck places{st.holes.map fun (i, s) => m!"\n{i}: {s}"}"
    for i in [0:codes.size] do
      add <| .defnDecl { name := nm "code" i, levelParams := [], type := codeTy, value := codes[i]!, hints := .abbrev, safety := .safe }
    let all := Compile.codes ((Array.range codes.size).map fun i => mkConst (nm "code" i))
    let v ← withLocalDeclD `i (mkConst ``Nat) fun i => do mkLambdaFVars #[i] (← mkAppM ``GetElem?.getElem? #[all, i])
    add <| .defnDecl { name := `Machine.program, levelParams := [], type := ← inferType v, value := v, hints := .abbrev, safety := .safe }
    unless prove do return
    let parts := components calls
    let mut good := 0
    let mut bad : Array Nat := #[]
    let outs ← (Array.range codes.size).mapM fun j => return some (← callOut O ops ans n j)
    for part in parts do
      let own := part.toList
      let recursive := own.length > 1 || calls[own.head!]!.contains own.head!
      let (stmts, _) ← ((own.mapM fun i => statement i n).run env').run st
      let proofs (callee : Nat → Option Expr) : MetaM (List Expr) := do
        let ((ps), _) ← ((own.mapM fun i => do return (← body i).2).run { env' with prove := true, callee }).run st
        return ps
      try
        if !recursive then
          let ps ← proofs fun j => outs[j]!
          add <| .thmDecl { name := nm "ok" own.head!, levelParams := [], type := ← mkForallFVars #[O, ops, ans, n] stmts.head!, value := ← mkLambdaFVars #[O, ops, ans, n] ps.head! }
        else
          -- all statements of the group under one name, and one theorem for the step of each function
          let common := #[O, ops, ans]
          let g := own.head!
          let P := .str `Machine s!"all_{g}"
          add <| .defnDecl { name := P, levelParams := [], type := ← mkForallFVars (common.push n) (mkSort .zero), value := ← mkLambdaFVars (common.push n) (andList stmts), hints := .abbrev, safety := .safe }
          let PA := mkAppN (mkConst P) common
          let get (k : Nat) : Name := .str `Machine s!"get_{g}_{k}"
          for i in own, k in [0:own.length] do
            withLocalDeclD `h (.app PA n) fun h => do
              add <| .thmDecl { name := get k, levelParams := [], type := ← mkForallFVars (common ++ #[n, h]) stmts[k]!, value := ← mkLambdaFVars (common ++ #[n, h]) (andGet stmts k h) }
          let ihTy ← below' n fun m => return .app PA m
          for i in own, k in [0:own.length] do
            withLocalDeclD `ih ihTy fun ih => do
              let ins ← (Array.range own.length).mapM fun k' => return some (← below n fun m h => return mkAppN (mkConst (get k')) (common ++ #[m, mkApp2 ih m h]))
              let callee := fun j => match own.findIdx? (· == j) with
                | none => outs[j]!
                | some k => ins[k]!
              let ((_, p), _) ← ((body i).run { env' with prove := true, callee }).run st
              add <| .thmDecl { name := .str `Machine s!"step_{i}", levelParams := [], type := ← mkForallFVars (common ++ #[n, ih]) stmts[k]!, value := ← mkLambdaFVars (common ++ #[n, ih]) p }
          let step ← withLocalDeclD `ih ihTy fun ih => do
            mkLambdaFVars #[n, ih] (andMk stmts (own.map fun i => mkAppN (mkConst (.str `Machine s!"step_{i}")) (common ++ #[n, ih])))
          let whole := mkApp3 (.const ``Nat.strongRecOn [.zero]) PA n step
          for i in own, k in [0:own.length] do
            add <| .thmDecl { name := nm "ok" i, levelParams := [], type := ← mkForallFVars #[O, ops, ans, n] stmts[k]!, value := ← mkLambdaFVars #[O, ops, ans, n] (mkAppN (mkConst (get k)) (common ++ #[n, whole])) }
        good := good + own.length
      catch ex =>
        bad := bad ++ part
        -- the rest is tried all the same: what is missing shows as an axiom
        for i in own, s in stmts do
          add <| .axiomDecl { name := nm "ok" i, levelParams := [], type := ← mkForallFVars #[O, ops, ans, n] s, isUnsafe := false }
        logInfo m!"not proved: {own.map fun i => name i}\n{← (do let s ← ex.toMessageData.toString; return (s.take 1500).toString : MetaM String)}"
    logInfo m!"{good} functions proved, {bad.size} not"
end Compile
end Machine

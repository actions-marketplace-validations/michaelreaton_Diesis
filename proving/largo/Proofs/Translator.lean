-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Language
import ConLeche.Kernel.CheckerBase
import LevelsAsLists
open Lean Meta
set_option linter.unusedVariables false
set_option linter.deprecated false
/-!
# From functions of Lean to programs of the small language, each with its proof

`compile` walks through the body of a function and gives the code together with a proof that the code, if it gives anything,
gives the value of the function.  What it does not know becomes `stuck`, which gives nothing.
-/
namespace Machine

/-- What the judge answers is what the operations give. -/
structure Answers (O : Oracle) (ops : ConLeche.CheckerOps ConLeche.CheckM) [Enc ConLeche.CheckError] [Enc ConLeche.Env] [Enc ConLeche.Expr]
    [Enc ConLeche.Level] : Prop where
  infer : ∀ {e d x w}, O 0 [enc e, enc d, enc x] w → w = enc (ops.inferType e d x)
  equal : ∀ {e d x y w}, O 1 [enc e, enc d, enc x, enc y] w → w = enc (ops.isDefEq e d x y)
  sort : ∀ {e d x w}, O 2 [enc e, enc d, enc x] w → w = enc (ops.ensureSort e d x)
  whnf : ∀ {e d x w}, O 3 [enc e, enc d, enc x] w → w = enc (ops.whnf e d x)

/-- No element twice. -/
def distinct [DecidableEq α] : List α → Bool
  | [] => true
  | a :: as => !as.contains a && distinct as
theorem distinct_iff [DecidableEq α] (l : List α) : distinct l = true ↔ l.Nodup := by
  induction l with
  | nil => simp [distinct]
  | cons a as ih => simp [distinct, ih]

/-- What the machine knows of the tree of a value. -/
def looseOf [Enc α] (a : α) : Nat := (enc a).loose
def freeOf [Enc α] (a : α) : Nat := (enc a).free
def paramOf [Enc α] (a : α) : Nat := (enc a).param

namespace Den
variable {T : Nat → Option Code} {O : Oracle} {n : Nat} {ρ : List Val}
theorem ite [Enc α] {p : Prop} [i : Decidable p] {j : Decidable p} {a b : α} {c ca cb : Code}
    (h : Den T O n ρ c (enc (@decide p j))) (ha : p → Den T O n ρ ca (enc a)) (hb : ¬p → Den T O n ρ cb (enc b)) :
    Den T O n ρ (.case c [cb, ca]) (enc (if p then a else b)) := by
  by_cases hp : p
  · rw [if_pos hp]; rw [@decide_eq_true p j hp] at h; exact case (t := 1) (vs := []) h rfl (ha hp)
  · rw [if_neg hp]; rw [@decide_eq_false p j hp] at h; exact case (t := 0) (vs := []) h rfl (hb hp)
theorem dite [Enc α] {p : Prop} [i : Decidable p] {j : Decidable p} {a : p → α} {b : ¬p → α} {c ca cb : Code}
    (h : Den T O n ρ c (enc (@decide p j))) (ha : ∀ h : p, Den T O n ρ ca (enc (a h)))
    (hb : ∀ h : ¬p, Den T O n ρ cb (enc (b h))) :
    Den T O n ρ (.case c [cb, ca]) (enc (if h : p then a h else b h)) := by
  by_cases hp : p
  · rw [dif_pos hp]; rw [@decide_eq_true p j hp] at h; exact case (t := 1) (vs := []) h rfl (ha hp)
  · rw [dif_neg hp]; rw [@decide_eq_false p j hp] at h; exact case (t := 0) (vs := []) h rfl (hb hp)
theorem deq [Enc α] [EncInj α] {a b : α} {i : Decidable (a = b)} {x y : Code}
    (ha : Den T O n ρ x (enc a)) (hb : Den T O n ρ y (enc b)) :
    Den T O n ρ (.prim .eq [x, y]) (enc (@decide (a = b) i)) :=
  prim2 ha hb fun w h => gives_eq (p := a = b) Iff.rfl w h
theorem beq [Enc α] [EncInj α] [BEq α] [LawfulBEq α] {a b : α} {x y : Code}
    (ha : Den T O n ρ x (enc a)) (hb : Den T O n ρ y (enc b)) :
    Den T O n ρ (.prim .eq [x, y]) (enc (a == b)) := by
  have := prim2 (T := T) (O := O) ha hb fun w h => gives_eq (p := (a == b) = true) beq_iff_eq w h
  rwa [show decide ((a == b) = true) = (a == b) by cases a == b <;> rfl] at this
theorem isTrue {b : Bool} {i : Decidable (b = true)} {x : Code} (h : Den T O n ρ x (enc b)) :
    Den T O n ρ x (enc (@decide (b = true) i)) := by cases b <;> simpa using h
theorem not {p : Prop} {i : Decidable p} {j : Decidable (¬p)} {x : Code} (h : Den T O n ρ x (enc (@decide p i))) :
    Den T O n ρ (.case x [.quote (.bool true), .quote (.bool false)]) (enc (@decide (¬p) j)) := by
  by_cases hp : p
  · rw [@decide_eq_true p i hp] at h; rw [decide_eq_false (by simpa using hp)]
    exact case (t := 1) (vs := []) h rfl quote
  · rw [@decide_eq_false p i hp] at h; rw [decide_eq_true hp]
    exact case (t := 0) (vs := []) h rfl quote
theorem bnot {b : Bool} {x : Code} (h : Den T O n ρ x (enc b)) :
    Den T O n ρ (.case x [.quote (.bool true), .quote (.bool false)]) (enc (!b)) := by
  cases b
  · exact case (t := 0) (vs := []) h rfl quote
  · exact case (t := 1) (vs := []) h rfl quote
theorem and {p q : Prop} {i : Decidable p} {j : Decidable q} {k : Decidable (p ∧ q)} {x y : Code}
    (h : Den T O n ρ x (enc (@decide p i))) (h' : Den T O n ρ y (enc (@decide q j))) :
    Den T O n ρ (.case x [.quote (.bool false), y]) (enc (@decide (p ∧ q) k)) := by
  by_cases hp : p
  · rw [@decide_eq_true p i hp] at h
    rw [show @decide (p ∧ q) k = @decide q j by simp [hp]]
    exact case (t := 1) (vs := []) h rfl h'
  · rw [@decide_eq_false p i hp] at h; rw [show @decide (p ∧ q) k = false by simp [hp]]
    exact case (t := 0) (vs := []) h rfl quote
theorem or {p q : Prop} {i : Decidable p} {j : Decidable q} {k : Decidable (p ∨ q)} {x y : Code}
    (h : Den T O n ρ x (enc (@decide p i))) (h' : Den T O n ρ y (enc (@decide q j))) :
    Den T O n ρ (.case x [y, .quote (.bool true)]) (enc (@decide (p ∨ q) k)) := by
  by_cases hp : p
  · rw [@decide_eq_true p i hp] at h; rw [show @decide (p ∨ q) k = true by simp [hp]]
    exact case (t := 1) (vs := []) h rfl quote
  · rw [@decide_eq_false p i hp] at h; rw [show @decide (p ∨ q) k = @decide q j by simp [hp]]
    exact case (t := 0) (vs := []) h rfl h'
theorem mem [BEq α] [LawfulBEq α] {a : α} {l : List α} {i : Decidable (a ∈ l)} {x : Code}
    (h : Den T O n ρ x (enc (l.contains a))) : Den T O n ρ x (enc (@decide (a ∈ l) i)) := by
  rwa [show @decide (a ∈ l) i = l.contains a by rw [Bool.eq_iff_iff]; simp]
theorem nodup [DecidableEq α] {l : List α} {i : Decidable l.Nodup} {x : Code}
    (h : Den T O n ρ x (enc (distinct l))) : Den T O n ρ x (enc (@decide l.Nodup i)) := by
  rwa [show @decide l.Nodup i = distinct l by rw [Bool.eq_iff_iff]; simp [distinct_iff]]
theorem lt {a b : Nat} {i : Decidable (a < b)} {x y : Code} (ha : Den T O n ρ x (enc a)) (hb : Den T O n ρ y (enc b)) :
    Den T O n ρ (.prim .lt [x, y]) (enc (@decide (a < b) i)) :=
  prim2 ha hb fun w h => by cases h; exact congrArg Val.bool (by congr)
theorem le {a b : Nat} {i : Decidable (a ≤ b)} {x y : Code} (ha : Den T O n ρ x (enc a)) (hb : Den T O n ρ y (enc b)) :
    Den T O n ρ (.prim .le [x, y]) (enc (@decide (a ≤ b) i)) :=
  prim2 ha hb fun w h => by cases h; exact congrArg Val.bool (by congr)
theorem ble {a b : Nat} {x y : Code} (ha : Den T O n ρ x (enc a)) (hb : Den T O n ρ y (enc b)) :
    Den T O n ρ (.prim .le [x, y]) (enc (Nat.ble a b)) :=
  prim2 ha hb fun w h => by cases h; rw [show Nat.ble a b = decide (a ≤ b) by rw [Bool.eq_iff_iff]; simp]; rfl
theorem add {a b : Nat} {x y : Code} (ha : Den T O n ρ x (enc a)) (hb : Den T O n ρ y (enc b)) :
    Den T O n ρ (.prim .add [x, y]) (enc (Nat.add a b)) := prim2 ha hb fun w h => by cases h; rfl
theorem sub {a b : Nat} {x y : Code} (ha : Den T O n ρ x (enc a)) (hb : Den T O n ρ y (enc b)) :
    Den T O n ρ (.prim .sub [x, y]) (enc (Nat.sub a b)) := prim2 ha hb fun w h => by cases h; rfl
theorem mul {a b : Nat} {x y : Code} (ha : Den T O n ρ x (enc a)) (hb : Den T O n ρ y (enc b)) :
    Den T O n ρ (.prim .mul [x, y]) (enc (Nat.mul a b)) := prim2 ha hb fun w h => by cases h; rfl
theorem div {a b : Nat} {x y : Code} (ha : Den T O n ρ x (enc a)) (hb : Den T O n ρ y (enc b)) :
    Den T O n ρ (.prim .div [x, y]) (enc (Nat.div a b)) := prim2 ha hb fun w h => by cases h; rfl
theorem mod {a b : Nat} {x y : Code} (ha : Den T O n ρ x (enc a)) (hb : Den T O n ρ y (enc b)) :
    Den T O n ρ (.prim .mod [x, y]) (enc (Nat.mod a b)) := prim2 ha hb fun w h => by cases h; rfl
theorem max {a b : Nat} {x y : Code} (ha : Den T O n ρ x (enc a)) (hb : Den T O n ρ y (enc b)) :
    Den T O n ρ (.prim .max [x, y]) (enc (Nat.max a b)) := prim2 ha hb fun w h => by cases h; rfl
theorem min {a b : Nat} {x y : Code} (ha : Den T O n ρ x (enc a)) (hb : Den T O n ρ y (enc b)) :
    Den T O n ρ (.prim .min [x, y]) (enc (Nat.min a b)) := prim2 ha hb fun w h => by cases h; rfl
theorem pow {a b : Nat} {x y : Code} (ha : Den T O n ρ x (enc a)) (hb : Den T O n ρ y (enc b)) :
    Den T O n ρ (.prim .pow [x, y]) (enc (Nat.pow a b)) := prim2 ha hb fun w h => by cases h; rfl
theorem gcd {a b : Nat} {x y : Code} (ha : Den T O n ρ x (enc a)) (hb : Den T O n ρ y (enc b)) :
    Den T O n ρ (.prim .gcd [x, y]) (enc (Nat.gcd a b)) := prim2 ha hb fun w h => by cases h; rfl
theorem land {a b : Nat} {x y : Code} (ha : Den T O n ρ x (enc a)) (hb : Den T O n ρ y (enc b)) :
    Den T O n ρ (.prim .land [x, y]) (enc (Nat.land a b)) := prim2 ha hb fun w h => by cases h; rfl
theorem lor {a b : Nat} {x y : Code} (ha : Den T O n ρ x (enc a)) (hb : Den T O n ρ y (enc b)) :
    Den T O n ρ (.prim .lor [x, y]) (enc (Nat.lor a b)) := prim2 ha hb fun w h => by cases h; rfl
theorem xor {a b : Nat} {x y : Code} (ha : Den T O n ρ x (enc a)) (hb : Den T O n ρ y (enc b)) :
    Den T O n ρ (.prim .xor [x, y]) (enc (Nat.xor a b)) := prim2 ha hb fun w h => by cases h; rfl
theorem shl {a b : Nat} {x y : Code} (ha : Den T O n ρ x (enc a)) (hb : Den T O n ρ y (enc b)) :
    Den T O n ρ (.prim .shl [x, y]) (enc (Nat.shiftLeft a b)) := prim2 ha hb fun w h => by cases h; rfl
theorem shr {a b : Nat} {x y : Code} (ha : Den T O n ρ x (enc a)) (hb : Den T O n ρ y (enc b)) :
    Den T O n ρ (.prim .shr [x, y]) (enc (Nat.shiftRight a b)) := prim2 ha hb fun w h => by cases h; rfl
theorem tag {v : Val} {x : Code} (h : Den T O n ρ x (enc v)) : Den T O n ρ (.prim .tag [x]) (enc (Val.tag v)) :=
  prim1 h fun w h => by cases h; rfl
theorem asNumber {v : Val} {x : Code} (h : Den T O n ρ x (enc v)) : Den T O n ρ (.prim .asNumber [x]) (enc (Val.asNumber v)) :=
  prim1 h fun w h => by
    show w = .num (Val.asNumber v)
    generalize hv : enc v = u at h
    cases h; have : v = _ := hv; subst this; rfl
theorem loose [Enc α] {a : α} {x : Code} (h : Den T O n ρ x (enc a)) : Den T O n ρ (.prim .loose [x]) (enc (looseOf a)) := prim1 h fun w h => by cases h; rfl
theorem free [Enc α] {a : α} {x : Code} (h : Den T O n ρ x (enc a)) : Den T O n ρ (.prim .free [x]) (enc (freeOf a)) := prim1 h fun w h => by cases h; rfl
theorem param [Enc α] {a : α} {x : Code} (h : Den T O n ρ x (enc a)) : Den T O n ρ (.prim .param [x]) (enc (paramOf a)) := prim1 h fun w h => by cases h; rfl
theorem part {v : Val} {i : Nat} {x y : Code} (h : Den T O n ρ x (enc v)) (h' : Den T O n ρ y (enc i)) : Den T O n ρ (.prim .part [x, y]) (enc (Val.part v i)) :=
  prim2 h h' fun w h => by cases h; rfl
theorem log {a : Nat} {x : Code} (ha : Den T O n ρ x (enc a)) :
    Den T O n ρ (.prim .log [x]) (enc (Nat.log2 a)) := prim1 ha fun w h => by cases h; rfl
end Den

theorem enc_append (s t : String) : enc (s ++ t) = enc (s.toList ++ t.toList) := by simp [enc]
theorem enc_repr (n : Nat) : enc (Nat.repr n) = enc (Nat.toDigits 10 n) := by simp [enc, Nat.repr]
theorem enc_toList (s : String) : enc s.toList = enc s := rfl
/-- The bytes of a text. -/
def bytesOf (s : String) : ByteArray := ⟨⟨s.toList.flatMap String.utf8EncodeChar⟩⟩
theorem bytesOf_eq (s : String) : bytesOf s = s.toByteArray := by
  apply ByteArray.ext; apply Array.ext'
  rw [← String.utf8Encode_toList]; simp [bytesOf, List.utf8Encode]
theorem enc_bytes (s : String) : enc s.toByteArray = enc (bytesOf s) := by rw [bytesOf_eq]
theorem enc_enc [Enc α] (a : α) : enc (enc a) = enc a := rfl
theorem enc_ofList (l : List Char) : enc (String.ofList l) = enc l := by simp [enc]
theorem Den.castSymm {T O n ρ c v w} (h : Den T O n ρ c v) (e : w = v) : Den T O n ρ c w := e ▸ h

/-- A loop over a list. -/
def each (f : α → β → Except ε (ForInStep β)) : List α → β → Except ε β
  | [], b => .ok b
  | a :: l, b => match f a b with
    | .error e => .error e
    | .ok (.done b) => .ok b
    | .ok (.yield b) => each f l b
theorem forIn_eq_each (l : List α) (b : β) (f : α → β → Except ε (ForInStep β)) : forIn l b f = each f l b := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih =>
    rw [List.forIn_cons, each]
    show Except.bind _ _ = _
    cases f a b with
    | error => rfl
    | ok s => cases s <;> simp [Except.bind, ih] <;> rfl

/-- An element of a list at a place that is in it. -/
def nth : (l : List α) → (n : Nat) → n < l.length → α
  | a :: _, 0, _ => a
  | _ :: l, n + 1, h => nth l n (Nat.lt_of_succ_lt_succ h)
theorem get_eq_nth (l : List α) (i : Fin l.length) : l.get i = nth l i.val i.isLt := by
  obtain ⟨n, h⟩ := i
  induction l generalizing n with
  | nil => cases h
  | cons a l ih => cases n with
    | zero => rfl
    | succ n => exact ih n (Nat.lt_of_succ_lt_succ h)

namespace Compile

/-- One function of the program: a closed function `key` of `kinds.size` arguments, `true` for a value, `false` for a proof. -/
structure Spec where
  key : Expr
  kinds : Array Bool
  /-- the body itself is compiled, not what a definition stands for -/
  direct : Bool := false
  deriving Inhabited

structure State where
  specs : Array Spec := #[]
  index : Std.HashMap Expr Nat := {}
  calls : Array Nat := #[]          -- callees of the body that is being compiled
  holes : Array (Nat × String) := #[]
  current : Nat := 0

structure Env' where
  prove : Bool
  ops : Expr                          -- the operations of the judge, a free variable
  answers : Expr                      -- `Answers O ops`
  oracle : Expr
  n : Expr
  callee : Nat → Option Expr          -- the statement about a function, for every m < n

abbrev M := ReaderT Env' (StateRefT State MetaM)

/-- the values in the environment, the deepest first, and which variable is where -/
structure Ctx where
  vals : Array Expr := #[]
  pos : Std.HashMap FVarId Nat := {}
  /-- functions that are named inside of a body and used more than once: name, type, value; the outermost first -/
  named : Array (FVarId × Expr × Expr) := #[]
  deriving Inhabited

def nm (s : String) (i : Nat) : Name := .str `Machine s!"{s}_{i}"
def program := mkConst `Machine.program
def valTy := mkConst ``Val
def codeTy := mkConst ``Code
def mkList (t : Expr) (xs : Array Expr) : Expr :=
  xs.foldr (fun x l => mkApp3 (.const ``List.cons [.zero]) t x l) (mkApp (.const ``List.nil [.zero]) t)
def codes (xs : Array Expr) := mkList codeTy xs
def Ctx.rho (c : Ctx) : Expr := mkList valTy c.vals.reverse
def nat (k : Nat) := mkRawNatLit k

def encOf (e : Expr) : MetaM Expr := do
  let t ← instantiateMVars (← inferType e)
  let t ← whnfR t
  let u ← getDecLevel t
  let i ← synthInstance (mkApp (.const ``Enc [u]) t)
  return mkApp3 (.const ``Enc.enc [u]) t i e

def hole (s : String) : M (Expr × Expr) := do
  modify fun st => { st with holes := st.holes.push (st.current, s) }
  return (mkConst ``Code.stuck, mkConst ``Unit)

/-- the program in a statement `∀ …, Den … code value` -/
partial def codeOf? : Expr → Option Expr
  | .forallE _ _ b _ => codeOf? b
  | e => if e.isAppOfArity ``Den 6 then some (e.getArg! 4) else none

/-- a proof by a rule: arguments are found by unification with the type that is wanted -/
def rule (goal : Expr) (f : Name) (hs : Array Expr) : M Expr := do
  unless (← read).prove do return mkConst ``Unit
  let c ← mkConstWithFreshMVarLevels f
  let (ms, bs, t) ← forallMetaTelescope (← inferType c)
  unless ← isDefEq t goal do throwError "rule {f}: {t} is not {goal}"
  let mut k := 0
  for m in ms, b in bs do
    if b.isInstImplicit && (← instantiateMVars m).isMVar then
      if let some v ← (try synthInstance? (← instantiateMVars (← inferType m)) catch _ => pure none) then discard <| isDefEq m v
  for m in ms, b in bs do
    if b.isExplicit then
      let h := hs[k]!; k := k + 1
      unless ← isDefEq m h do
        -- the kernel decides; here only what is still open is read off
        let a ← instantiateMVars (← inferType m)
        let b ← instantiateMVars (← inferType h)
        if let (some x, some y) := (codeOf? a, codeOf? b) then discard <| isDefEq x y
        let a ← instantiateMVars a
        if a.hasExprMVar || !m.isMVar then throwError "rule {f}, argument {k}: {a} is not {b}"
        m.mvarId!.assign h
  for m in ms, b in bs do
    if b.isInstImplicit then
      let m' ← instantiateMVars m
      if m'.isMVar then
        let v ← synthInstance (← inferType m')
        unless ← isDefEq m' v do throwError "instance"
  return ← instantiateMVars (mkAppN c ms)

def den (c : Ctx) (code v : Expr) : M Expr := do
  let r ← read
  return mkAppN (.const ``Den []) #[program, r.oracle, r.n, c.rho, code, v]

def stuckProof (c : Ctx) (v : Expr) : M Expr := do
  let r ← read
  return mkAppN (.const ``Den.stuck []) #[program, r.oracle, r.n, c.rho, v]

def Ctx.push (c : Ctx) (x : Expr) : MetaM Ctx := do
  return { c with vals := c.vals.push (← encOf x), pos := c.pos.insert x.fvarId! c.vals.size }

/-- Types whose values stay in the function, like functions do: they have no trees. -/
def statics : List Name := [`ConLeche.FEnv, `ConLeche.NestCtx, `ConLeche.CoreFns, `ConLeche.CoreConfig, `ConLeche.CheckConfig, `ConLeche.CheckerOps]
/-- Equations that are used from left to right before anything else. -/
def equations : List Name := [`ConLeche.mkFEnv_find?, `ConLeche.mkFEnv_findTable?, `ConLeche.mkFEnv_findProj?, `ConLeche.mkFEnv_env,
  `ConLeche.mkFEnv_natLit, `ConLeche.mkFEnv_strLit, `ConLeche.mkFEnv_byteLit, `ConLeche.strTableOkF_eq, `ConLeche.strGateOkF_eq,
  `ConLeche.byteTableOkF_eq, `ConLeche.Expr.bvarB_eq, `ConLeche.bvarB_eq, `ConLeche.fvarB_eq, `ConLeche.Expr.fvarB_eq, `Machine.nestContext_eq, `Machine.get_eq_nth, `Machine.forIn_eq_each, `Machine.leq_eq, `Machine.isEquiv_eq]
/-- Equations between values that stay in the function. -/
def staticEquations : List Name := [`ConLeche.push_mkFEnv, `ConLeche.classFeR_mkFEnv, `ConLeche.Cached.classFeR_mkFEnv, `ConLeche.mkFEnv_find?_fun]

/-- Equations between trees of different types. -/
def treeEquations : List Name := [``enc_append, ``enc_repr, ``enc_toList, ``enc_bytes, ``enc_enc, ``enc_ofList]
/-- `e = e'` by one of the equations -/
def rewriteWith (ls : List Name) (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let .const fn _ := e.getAppFn | return none
  let env ← getEnv
  for l in ls do
    if (env.find? l).isNone then continue
    let lc ← mkConstWithFreshMVarLevels l
    let (ms, _, t) ← forallMetaTelescope (← inferType lc)
    let some (_, a, b) := t.eq? | continue
    if a.getAppFn.constName? != some fn || a.getAppNumArgs != e.getAppNumArgs then continue
    if ← withReducible (isDefEq a e) then
      return some ((← instantiateMVars b).headBeta, ← instantiateMVars (mkAppN lc ms))
  return none

inductive ArgKind | data | proof | static
  deriving Inhabited
def argKind (ops : Expr) (a : Expr) : MetaM ArgKind := do
  let t ← inferType a
  if ← isProp t then return .proof
  if a == ops then return .static
  let t ← whnf t
  if t.isSort || t.isForall then return .static
  if t.getAppFn.isConst && statics.contains t.getAppFn.constName! then return .static
  if (← isClass? t).isSome && !t.isAppOf ``Decidable then return .static
  return .data

def isNatLit? (e : Expr) : MetaM (Option Nat) := do
  match e with
  | .lit (.natVal n) => return some n
  | .const ``Nat.zero _ => return some 0
  | .app (.app (.app (.const ``OfNat.ofNat _) (.const ``Nat _)) (.lit (.natVal n))) _ => return some n
  | _ => return none

def natOps : List (Name × Name × Name) :=
  [(``Nat.add, ``Prim.add, ``Den.add), (``Nat.sub, ``Prim.sub, ``Den.sub), (``Nat.mul, ``Prim.mul, ``Den.mul),
   (``Nat.div, ``Prim.div, ``Den.div), (``Nat.mod, ``Prim.mod, ``Den.mod), (``Nat.max, ``Prim.max, ``Den.max),
   (``Nat.min, ``Prim.min, ``Den.min), (``Nat.pow, ``Prim.pow, ``Den.pow), (``Nat.gcd, ``Prim.gcd, ``Den.gcd), (``Nat.land, ``Prim.land, ``Den.land), (``Nat.lor, ``Prim.lor, ``Den.lor), (``Nat.xor, ``Prim.xor, ``Den.xor), (``Nat.shiftLeft, ``Prim.shl, ``Den.shl), (``Nat.shiftRight, ``Prim.shr, ``Den.shr), (``Val.part, ``Prim.part, ``Den.part), (``Nat.ble, ``Prim.le, ``Den.ble)]

def boolQuote (b : Bool) : Expr := .app (mkConst ``Code.quote) (.app (mkConst ``Val.bool) (toExpr b))

/-- An instance that is looked into: the field of the structure behind it. -/
def unfoldProjInst (e : Expr) : MetaM (Option Expr) := do
  let some e' ← unfoldDefinition? e | return none
  let f := e'.getAppFn
  match f with
  | .proj _ i s =>
    let s ← whnfD s
    let some (c, args) := (← constructorApp? s) | return none
    return some (mkAppN args[c.numParams + i]! e'.getAppArgs).headBeta
  | _ => return none

/-- Functions that go through a whole term, and the equations by which they stop where nothing changes. Cutoffs.lean proves them. -/
def cutoffs : List (Name × Name) := [(`ConLeche.Expr.instantiate1, `Machine.instantiate1_cutoff), (`ConLeche.Expr.instantiateList, `Machine.instantiateList_cutoff), (`ConLeche.Expr.abstract1, `Machine.abstract1_cutoff),
  (`ConLeche.Expr.instantiateLevelParams, `Machine.instantiateLevelParams_cutoff), (`ConLeche.Expr.looseBVarsBounded, `Machine.looseBVarsBounded_cutoff), (`ConLeche.Expr.hasFvar, `Machine.hasFvar_cutoff),
  (`ConLeche.Expr.bvarBound, `Machine.bvarBound_cutoff), (`ConLeche.Expr.fvarRange, `Machine.fvarRange_cutoff), (`ConLeche.Expr.hasLevelParam, `Machine.hasLevelParam_cutoff)]
/-- Recursive, or by a fixed point: the equation is needed. -/
def unfoldEq (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let some (r, pf) ← go e | return none
  -- a function that can answer sooner: `f … = if … then … else r`, for any proof of `f … = r`
  let some cutoff := cutoffs.lookup (e.getAppFn.constName?.getD .anonymous) | return some (r, pf)
  let pf := mkAppN (mkConst cutoff) (e.getAppArgs ++ #[r, pf])
  let some (_, _, r) := (← inferType pf).eq? | throwError "no equation: {cutoff}"
  return some (r.headBeta, pf)
where
 go (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let .const f us := e.getAppFn | return none
  let some eq ← (try getUnfoldEqnFor? f catch _ => pure none) | return none
  let pf := mkAppN (.const eq us) e.getAppArgs
  let t ← inferType pf
  let some (_, _, r) := t.eq? | do
    -- fewer arguments in the equation than in the use
    let (k) ← forallTelescope (← inferType (.const eq us)) fun xs _ => pure xs.size
    let pf := mkAppN (.const eq us) (e.getAppArgs.extract 0 k)
    let some (_, _, _) := (← inferType pf).eq? | return none
    let mut pf := pf
    for a in e.getAppArgs.extract k e.getAppNumArgs do pf ← mkCongrFun pf a
    let some (_, _, r) := (← instantiateMVars (← inferType pf)).eq? | return none
    return some (r.headBeta, pf)
  return some (r.headBeta, pf)

/-- A branch that takes a proof about the value `major`: the same branch about `x`. -/
partial def about (major x a : Expr) : Expr :=
  let r (t : Expr) := t.replace fun s => if s == major then some x else none
  match a with
  | .lam n d b i =>
    if r d == d then .lam n d (about major x b) i
    else .lam n (r d) (if b.hasLooseBVar 0 then r b else about major x b) i
  | _ => a

/-- the data inside of `a`, each piece replaced by a variable -/
partial def abstractData (ops a : Expr) (acc : Array (Expr × Expr)) : MetaM (Expr × Array (Expr × Expr)) := do
  if a == ops || !a.hasFVar then return (a, acc)
  match a.getAppFn with
  | .const .. =>
    let mut acc := acc
    let mut args := a.getAppArgs
    for i in [0:args.size] do
      let x := args[i]!
      if !x.hasFVar || x == ops then continue
      match ← argKind ops x with
      | .static => let (x', acc') ← abstractData ops x acc; args := args.set! i x'; acc := acc'
      | .data =>
        if x.isFVar then continue
        match acc.find? (·.2 == x) with
        | some (v, _) => args := args.set! i v
        | none =>
          let v := .fvar (← mkFreshFVarId)
          acc := acc.push (v, x); args := args.set! i v
      | .proof => pure ()
    return (mkAppN a.getAppFn args, acc)
  | _ => return (a, acc)

/-- one variable for each piece -/
def withPlaceholders (inner : Array (Expr × Expr)) (k : Array Expr → M α) : M α :=
  let rec go (i : Nat) (xs : Array Expr) : M α := do
    if h : i < inner.size then withLocalDeclD `p (← inferType inner[i].2) fun x => go (i + 1) (xs.push x) else k xs
  go 0 #[]

/-- how often a variable is used -/
partial def uses (e : Expr) (i : Nat) : Nat :=
  if !e.hasLooseBVar i then 0 else
  match e with
  | .bvar j => if i == j then 1 else 0
  | .app f a => uses f i + uses a i
  | .lam _ d b _ | .forallE _ d b _ => uses d i + uses b (i + 1)
  | .letE _ t v b _ => uses t i + uses v i + uses b (i + 1)
  | .mdata _ e | .proj _ _ e => uses e i
  | _ => 0

/-- a function from data to data -/
def namesData (v : Expr) : MetaM Bool :=
  lambdaTelescope v fun xs b => do
    for x in xs do
      let t ← inferType x
      if (← isProp t) || (← inferType t).isProp || (← whnf t).isForall || (← whnf t).isSort then return false
    try discard <| encOf b; return true catch _ => return false

/-- the named functions put back in their places -/
def Ctx.unname (c : Ctx) (e : Expr) : Expr :=
  c.named.foldr (fun (x, _, v) e => if e.containsFVar x then e.replaceFVar (.fvar x) v else e) e

/-- The kind of a written error. Its message is left out. -/
def errorKind? (e : Expr) : MetaM (Option Nat) := do
  let t ← inferType e
  unless (← whnfR t).isConstOf `ConLeche.CheckError do return none
  match (← whnfR e).getAppFn with
  | .const k _ => match (← getEnv).find? k with
    | some (.ctorInfo k) => return some k.cidx
    | _ => return none
  | _ => return none

/-- con-leche's error for a projection that the environment has no entry for -/
def isMissed (e : Expr) : Bool := e matches .app (.const `ConLeche.CheckError.notImplemented _) (.lit (.strVal "projection without a native entry"))
/-- The same error, said by `missedProjection` with everything that decides what is wrong. It has no program, so that the machine stops there and who has asked it can look.
con-leche's fast program finds the exact reason at this place (`projMissError`), and the program that its theorem is about does not. -/
def missed? (c : Ctx) : MetaM (Option Expr) := do
  let mut all := #[]
  for d in ← getLCtx do if c.pos.contains d.fvarId then all := all.push d
  let some env := (all.filter (·.type.isConstOf `ConLeche.Env)).back? | return none
  -- The projection is the first one that has been taken apart (the type can be one as well): its name, its number, and what it takes the field from. Then come the type of that, and its normal form.
  let some at' := all.zipIdx.find? fun (d, _) => d.userName == `structName && d.type.isConstOf `ConLeche.Name | return none
  let after := all.extract (at'.2 + 1) all.size
  let some index := after.find? (·.type.isConstOf ``Nat) | return none
  let #[_, _, type] := (after.filter (·.type.isConstOf `ConLeche.Expr)).extract 0 3 | return none
  return some (mkAppN (mkConst `Machine.missedProjection) #[mkRawNatLit 0, index.toExpr, at'.1.toExpr, type.toExpr, env.toExpr])

mutual
/-- a use of a named function: a function of the program, with the variables it needs as arguments -/
partial def callNamed (c : Ctx) (x : FVarId) (v : Expr) (e : Expr) : M (Expr × Expr) := do
  let r ← read
  let args := e.getAppArgs
  let (key, ks, caps) ← lambdaBoundedTelescope v args.size fun xs b => do
    let mut b := b
    for (y, t, w) in c.named.reverse do
      if b.containsFVar y then b := .letE `next t w (b.abstract #[.fvar y]) false
    let mut caps := #[]
    for y in (collectFVars {} b).fvarIds do
      if .fvar y != r.ops && !xs.contains (.fvar y) then caps := caps.push (.fvar y)
    let mut ks := #[]
    for y in caps do ks := ks.push (!(← isProof y))
    return (← mkLambdaFVars (caps ++ xs) b, ks ++ xs.map fun _ => true, caps)
  let st ← get
  let idx ← match st.index[key]? with
    | some i => pure i
    | none => do
      let i := st.specs.size
      modify fun s => { s with specs := s.specs.push { key, kinds := ks, direct := true }, index := s.index.insert key i }
      pure i
  finishCall c e idx (caps ++ args) ks

/-- code for `e`, and a proof of `Den … code (enc e)` -/
partial def comp (c : Ctx) (e : Expr) : M (Expr × Expr) := do
  let e := (← instantiateMVars e).headBeta
  if isMissed e then
    if let some e' ← missed? c then return ← call c e'
    let r ← hole "a projection without an entry"
    if (← read).prove then return (r.1, ← stuckProof c (← encOf e))
    return r
  if let some k ← errorKind? e then
    let r ← read
    let v := mkApp2 (mkConst ``Val.con) (nat k) (mkList valTy #[])
    return (.app (mkConst ``Code.quote) v, mkAppN (.const ``Den.quote []) #[program, r.oracle, r.n, c.rho, v])
  -- con-leche asks this only to choose between two errors, and its function has no equations
  let asked := match e with
    | .proj ``Prod 0 s => some s
    | _ => if e.isAppOfArity ``Prod.fst 3 then some e.appArg! else none
  if let some s := asked then
    if s.getAppFn.isConstOf `ConLeche.Expr.hasStrLitGo then
      let r ← hole "a question about texts"
      if (← read).prove then return (r.1, ← stuckProof c (← encOf e))
      return r
  -- a function that makes an error is written out, so that the texts it is given drop out
  if (← whnfR (← inferType e)).isConstOf `ConLeche.CheckError then
    if let .const fn _ := e.getAppFn then
      if (`ConLeche).isPrefixOf fn && !(← isMatcher fn) && !(fn.isStr && fn.getString! == "casesOn") then
        if let some e' ← unfoldDefinition? e then return ← comp c e'.headBeta
  let r ← if (← read).prove then compCore c e else try compCore c e catch ex => do
    hole s!"{(← ex.toMessageData.toString).take 300}"
  if r.1.isConstOf ``Code.stuck && (← read).prove then return (r.1, ← stuckProof c (← encOf e))
  return r

partial def compCore (c : Ctx) (e : Expr) : M (Expr × Expr) := do
  match e with
  | .mdata _ e => comp c e
  | .fvar id =>
    let some k := c.pos[id]? | hole s!"variable without a value"
    let code := .app (mkConst ``Code.var) (nat (c.vals.size - 1 - k))
    if !(← read).prove then return (code, e)
    let v ← encOf e
    let r ← read
    let h := mkApp2 (.const ``Eq.refl [.succ .zero]) (.app (.const ``Option [.zero]) valTy) (mkApp2 (.const ``Option.some [.zero]) valTy v)
    return (code, mkAppN (.const ``Den.var []) #[program, r.oracle, r.n, c.rho, nat (c.vals.size - 1 - k), v, h])
  | .lit _ => quoted c e
  | .letE n t v b _ =>
    let k ← argKind (← read).ops v
    match k with
    | .data =>
      let (cv, pv) ← comp c v
      let pair? ← try
          withLocalDeclD n t fun x => do
            let (cb, pb) ← comp (← c.push x) (b.instantiate1 x)
            return some (cb, ← mkLambdaFVars #[x] pb)
        catch _ => pure none
      let some (cb, pb) := pair? | comp c (b.instantiate1 v)
      let code := mkApp2 (mkConst ``Code.lete) cv cb
      return (code, ← rule (← den c code (← encOf (b.instantiate1 v))) ``Den.lete #[pv, (mkApp pb v).headBeta])
    | _ =>
      if v.isLambda && uses b 0 > 1 && (← namesData v) then
        withLocalDeclD n t fun x => do
          let (cb, pb) ← comp { c with named := c.named.push (x.fvarId!, t, v) } (b.instantiate1 x)
          return (cb, if (← read).prove then pb.replaceFVar x v else pb)
      else comp c (b.instantiate1 v)
  | .proj S i s => project c e S i s #[]
  | .app .. | .const .. => compApp c e
  | _ => hole s!"expression {e.ctorName}"

partial def quoted (c : Ctx) (e : Expr) : M (Expr × Expr) := do
  let v ← encOf e
  let r ← read
  return (.app (mkConst ``Code.quote) v, mkAppN (.const ``Den.quote []) #[program, r.oracle, r.n, c.rho, v])

partial def project (c : Ctx) (_e : Expr) (S : Name) (i : Nat) (s : Expr) (extra : Array Expr) : M (Expr × Expr) := do
  let sw ← if S != `ConLeche.FEnv && statics.contains S then whnfD s else whnfR s
  if let some (k, args) := (← constructorApp? sw) then
    return ← comp c (mkAppN args[k.numParams + i]! extra)
  cases c s (fun x => return .proj S i x) extra

/-- `E x` is a function that looks at `x : T …` first -/
partial def cases (c : Ctx) (major : Expr) (E : Expr → MetaM Expr) (extra : Array Expr) : M (Expr × Expr) := do
  let t ← whnf (← inferType major)
  let .const T us := t.getAppFn | hole s!"cases on {t}"
  let some (.inductInfo info) := (← getEnv).find? T | hole s!"cases on {T}"
  if info.numIndices != 0 || [``String, ``UInt64].contains T then return ← hole s!"cases on {T}"
  if ← isProp t then return (mkConst ``Code.stuck, .const ``Unit [])
  let r ← read
  let (cm, pm) ← comp c major
  if cm.isConstOf ``Code.stuck then return (cm, pm)
  let params := t.getAppArgs
  let mut alts := #[]
  let mut proofs := #[]
  -- proofs about the value that is looked at are arguments of the branches
  let isPf ← extra.mapM fun a => isProof a
  let more (x : Expr) (k : Array Expr → Expr → M Expr) : M Expr := do
    let rec go (i : Nat) (hs : Array Expr) (e : Expr) : M Expr := do
      if h : i < extra.size then
        if isPf[i]! then
          let .forallE _ d _ _ ← whnf (← inferType e) | throwError "too many arguments"
          withLocalDeclD `h d fun h => go (i + 1) (hs.push h) (.app e h)
        else go (i + 1) hs (.app e (about major x extra[i]))
      else k hs e
    go 0 #[] (← E x)
  let goalAt (code x : Expr) : M Expr := do
    let g ← more x fun hs e => do mkForallFVars hs (← den c code (← encOf e))
    mkArrow (← den c cm (← encOf x)) g
  -- the branches first, then the code of the whole
  let mut bodies : Array (Array Expr × Expr × Expr × Ctx) := #[]
  let natural := T == ``Nat
  for k in info.ctors do
    let ctor := mkAppN (.const k us) params
    let b ← forallTelescopeReducing (← inferType ctor) fun xs _ => do
      let x := mkAppN ctor xs
      let mut data := #[]
      for a in xs do
        unless ← isProof a do data := data.push a
      let dropped := T == `ConLeche.CheckError
      let mut c' := c
      unless dropped do for a in data.reverse do c' ← c'.push a
      let slot ← IO.mkRef (mkConst ``Code.stuck)
      let pb ← more x fun hs body => do
        let (cb, pb) ← comp c' (← whnfCore body)
        if cb.hasAnyFVar fun f => hs.any (·.fvarId! == f) then throwError "code with variables"
        slot.set cb
        mkLambdaFVars hs pb
      return (← mkLambdaFVars xs (← slot.get), ← mkLambdaFVars xs pb, xs.size)
    -- the code must not mention the fields
    let cb ← lambdaBoundedTelescope b.1 b.2.2 fun xs cb => do
      if cb.hasAnyFVar fun f => xs.any (·.fvarId! == f) then throwError "code with variables"
      return cb
    alts := alts.push cb
    proofs := proofs.push b.2.1
    bodies := bodies.push (#[], cb, b.2.1, c)
  let code := if natural then mkApp3 (mkConst ``Code.natCase) cm alts[0]! alts[1]!
    else mkApp2 (mkConst ``Code.case) cm (codes alts)
  if !r.prove then return (code, cm)
  -- the proof: a `casesOn` into propositions
  let motive ← withLocalDeclD `x t fun x => do mkLambdaFVars #[x] (← goalAt code x)
  let mut minors := #[]
  for k in info.ctors, j in [0:info.ctors.length] do
    let ctor := mkAppN (.const k us) params
    let m ← forallTelescopeReducing (← inferType ctor) fun xs _ => do
      let x := mkAppN ctor xs
      let .forallE _ hty _ _ ← goalAt code x | unreachable!
      withLocalDeclD `h hty fun h => do
        let mut data := #[]
        unless T == `ConLeche.CheckError do
          for a in xs do unless ← isProof a do data := data.push (← encOf a)
        let common := #[program, r.oracle, r.n, c.rho]
        let values := mkList valTy data
        let p ← more x fun hs e => do
          let v ← encOf e
          let pb := (mkAppN proofs[j]! (xs ++ hs)).headBeta
          let p ←
            if natural then
              if j == 0 then pure <| mkAppN (.const ``Den.zero []) (common ++ #[cm, alts[0]!, alts[1]!, v, h, pb])
              else pure <| mkAppN (.const ``Den.succ []) (common ++ #[cm, alts[0]!, alts[1]!, xs[0]!, v, h, pb])
            else do
              let some' := mkApp2 (.const ``Option.some [.zero]) codeTy alts[j]!
              let refl := mkApp2 (.const ``Eq.refl [.succ .zero]) (.app (.const ``Option [.zero]) codeTy) some'
              pure <| mkAppN (.const ``Den.case []) (common ++ #[cm, codes alts, nat j, values, alts[j]!, v, h, refl, pb])
          mkLambdaFVars hs p
        mkLambdaFVars (xs.push h) p
    minors := minors.push m
  let casesName := mkCasesOnName T
  let some ci := (← getEnv).find? casesName | throwError "no {casesName}"
  let ls := if ci.levelParams.length > us.length then Level.zero :: us else us
  let pf := mkAppN (.const casesName ls) (params ++ #[motive, major] ++ minors)
  return (code, mkAppN (mkApp pf pm) ((extra.zip isPf).filterMap fun (a, p) => if p then some a else none))

/-- code for the truth of `p`, and a proof for `@decide p i` -/
partial def compProp (c : Ctx) (p i : Expr) : M (Expr × Expr) := do
  let p ← whnfR p
  let v ← encOf (mkApp2 (mkConst ``Decidable.decide) p i)
  let inst (q : Expr) : MetaM Expr := do
    try synthInstance (.app (mkConst ``Decidable) q) catch _ => return .app (mkConst ``Classical.propDecidable) q
  let two (ctor : Array Expr → Expr) (l : Name) (a b : Expr × Expr) : M (Expr × Expr) := do
    let code := ctor #[a.1, b.1]
    return (code, ← rule (← den c code v) l #[a.2, b.2])
  let prim (n : Name) (xs : Array Expr) := mkApp2 (mkConst ``Code.prim) (mkConst n) (codes xs)
  match p.getAppFnArgs with
  | (``Eq, #[α, a, b]) =>
    if α.isConstOf ``Bool && (← whnfR b).isConstOf ``Bool.true then
      let (ca, pa) ← comp c a
      return (ca, ← rule (← den c ca v) ``Den.isTrue #[pa])
    two (prim ``Prim.eq) ``Den.deq (← comp c a) (← comp c b)
  | (``Ne, #[α, a, b]) =>
    compProp c (.app (mkConst ``Not) (mkApp3 (p.getAppFn.updateConst! p.getAppFn.constLevels! |> fun _ => .const ``Eq p.getAppFn.constLevels!) α a b)) i
  | (``Not, #[q]) =>
    let (cq, pq) ← compProp c q (← inst q)
    let code := mkApp2 (mkConst ``Code.case) cq (codes #[boolQuote true, boolQuote false])
    return (code, ← rule (← den c code v) ``Den.not #[pq])
  | (``And, #[a, b]) =>
    two (fun xs => mkApp2 (mkConst ``Code.case) xs[0]! (codes #[boolQuote false, xs[1]!])) ``Den.and
      (← compProp c a (← inst a)) (← compProp c b (← inst b))
  | (``Or, #[a, b]) =>
    two (fun xs => mkApp2 (mkConst ``Code.case) xs[0]! (codes #[xs[1]!, boolQuote true])) ``Den.or
      (← compProp c a (← inst a)) (← compProp c b (← inst b))
  | (``LT.lt, #[.const ``Nat _, _, a, b]) => two (prim ``Prim.lt) ``Den.lt (← comp c a) (← comp c b)
  | (``LE.le, #[.const ``Nat _, _, a, b]) => two (prim ``Prim.le) ``Den.le (← comp c a) (← comp c b)
  | (``List.Nodup, #[α, l]) =>
    let (cq, pq) ← comp c (← mkAppM ``distinct #[l])
    return (cq, ← rule (← den c cq v) ``Den.nodup #[pq])
  | (``Membership.mem, #[_, _, _, l, a]) =>
    let q ← mkAppM ``List.contains #[l, a]
    let (cq, pq) ← comp c q
    return (cq, ← rule (← den c cq v) ``Den.mem #[pq])
  | _ =>
    match (← whnfD i).getAppFnArgs with
    | (``Decidable.isTrue, _) => return (boolQuote true, ← rule (← den c (boolQuote true) v) ``Den.quote #[])
    | _ => hole s!"condition {← ppExpr p}"

partial def compApp (c : Ctx) (e : Expr) : M (Expr × Expr) := do
  let f := e.getAppFn
  let args := e.getAppArgs
  let r ← read
  if !e.hasFVar then
    let t ← whnfR (← inferType e)
    if t.isConstOf ``Char then return ← quoted c e
    if t.isConstOf ``Nat then
      if let .lit (.natVal k) ← whnfD e then
        let v := .app (mkConst ``Val.num) (nat k)
        return (.app (mkConst ``Code.quote) v, mkAppN (.const ``Den.quote []) #[program, r.oracle, r.n, c.rho, v])
  if let .proj S i s := f then return ← project c e S i s args
  if let .fvar x := f then
    if let some (_, _, v) := c.named.find? (·.1 == x) then return ← callNamed c x v e
  let .const fn us := f | hole s!"call of {← ppExpr f}"
  if let some k ← isNatLit? e then
    let code := .app (mkConst ``Code.quote) (.app (mkConst ``Val.num) (nat k))
    return (code, mkAppN (.const ``Den.quote []) #[program, r.oracle, r.n, c.rho, .app (mkConst ``Val.num) (nat k)])
  let env ← getEnv
  let useEq (e' h : Expr) : M (Expr × Expr) := do
    let (cb, pb) ← comp c e'
    if !r.prove then return (cb, pb)
    let t ← whnfR (← inferType e)
    let u ← getDecLevel t
    let i ← synthInstance (mkApp (.const ``Enc [u]) t)
    let h ← mkCongrArg (mkApp2 (.const ``Enc.enc [u]) t i) (← mkEqSymm h)
    return (cb, mkAppN (.const ``Den.cast []) #[program, r.oracle, r.n, c.rho, cb, ← encOf e', ← encOf e, pb, h])
  if let some (e', h) ← rewriteWith equations e then return ← useEq e' h
  for l in treeEquations do
    let lc ← mkConstWithFreshMVarLevels l
    let (ms, _, t) ← forallMetaTelescope (← inferType lc)
    let some (_, a, b) := t.eq? | continue
    let a := a.appArg!
    let b := b.appArg!
    if a.getAppFn.constName? != some fn || a.getAppNumArgs != args.size then continue
    if ← withReducible (isDefEq a e) then
      let (cb, pb) ← comp c (← instantiateMVars b)
      if !r.prove then return (cb, pb)
      let h ← instantiateMVars (mkAppN lc ms)
      return (cb, ← rule (← den c cb (← encOf e)) ``Den.castSymm #[pb, h])
  for i in [0:args.size] do
    if let some (a', h) ← rewriteWith staticEquations args[i]! then
      let g ← withLocalDeclD `x (← inferType args[i]!) fun x => mkLambdaFVars #[x] (mkAppN f (args.set! i x))
      return ← useEq (mkAppN f (args.set! i a')) (← mkCongrArg g h)
  -- questions to the judge
  let asked : Option (Nat × Name × Nat) := match fn with
    | ``ConLeche.CheckerOps.inferType => some (0, ``Answers.infer, 2)
    | ``ConLeche.CheckerOps.isDefEq => some (1, ``Answers.equal, 2)
    | ``ConLeche.CheckerOps.ensureSort => some (2, ``Answers.sort, 2)
    | ``ConLeche.CheckerOps.whnf => some (3, ``Answers.whnf, 2)
    | _ => none
  if let some (k, l, skip) := asked then
   if args.size > 1 && (skip == 0 || args[1]! == r.ops) then
    let args := args.extract skip args.size
    let (cs, ps) ← compList c args
    let code := mkApp2 (mkConst ``Code.ask) (nat k) (codes cs)
    if !r.prove then return (code, f)
    let vs := mkList valTy (← args.mapM (encOf ·))
    let v ← encOf e
    let h ← withLocalDeclD `w valTy fun w => do
      withLocalDeclD `h (mkApp3 r.oracle (nat k) vs w) fun h => do
        mkLambdaFVars #[w, h] (← mkAppM l #[r.answers, h])
    return (code, mkAppN (.const ``Den.ask []) #[program, r.oracle, r.n, c.rho, nat k, codes cs, vs, v, ps, h])
  match fn, args with
  | ``Decidable.decide, #[p, i] => return ← compProp c p i
  | ``ite, _ =>
    if args.size > 5 then
      return ← comp c (mkAppN f #[← instantiateMVars (← inferType e), args[1]!, args[2]!,
        mkAppN args[3]! (args.extract 5 args.size), mkAppN args[4]! (args.extract 5 args.size)])
    let (cp, pp) ← compProp c args[1]! args[2]!
    if cp.isConstOf ``Code.stuck then return (cp, pp)
    let p := args[1]!
    let (ca, pa) ← withLocalDeclD `h p fun h => do let (x, y) ← comp c args[3]!; return (x, ← mkLambdaFVars #[h] y)
    let (cb, pb) ← withLocalDeclD `h (mkNot p) fun h => do let (x, y) ← comp c args[4]!; return (x, ← mkLambdaFVars #[h] y)
    let code := mkApp2 (mkConst ``Code.case) cp (codes #[cb, ca])
    return (code, ← rule (← den c code (← encOf e)) ``Den.ite #[pp, pa, pb])
  | ``dite, _ =>
    if args.size > 5 then return ← hole "dite with more arguments"
    let (cp, pp) ← compProp c args[1]! args[2]!
    if cp.isConstOf ``Code.stuck then return (cp, pp)
    let p := args[1]!
    let plain : M (Expr × Expr) :=
      withLocalDeclD `h p fun h => do let (x, y) ← comp c (args[3]!.beta #[h]); return (x, ← mkLambdaFVars #[h] y)
    let (ca, pa) ← match p.getAppFnArgs with
      | (``Eq, #[α, .fvar x, v]) =>
        if (c.pos.contains x) && !v.containsFVar x && (args[3]!.find? fun s => s.isConstOf ``Eq.rec || s.isConstOf ``Eq.ndrec || s.isConstOf ``Eq.ndrec_symm || s.isConstOf ``Eq.casesOn).isSome then
          -- the variable is `v` in this branch
          let u ← getLevel α
          let refl := mkApp2 (.const ``Eq.refl [u]) α v
          let c' : Ctx := { c with vals := c.vals.map (·.replaceFVar (.fvar x) v), pos := c.pos.erase x }
          let (ca, pb) ← comp c' ((args[3]!.replaceFVar (.fvar x) v).beta #[refl])
          if !r.prove then pure (ca, pb) else
          let P ← withLocalDeclD `x α fun y => withLocalDeclD `h (mkApp3 (.const ``Eq [u]) α v y) fun h => do
            let cy : Ctx := { c with vals := c.vals.map (·.replaceFVar (.fvar x) y) }
            let b := (args[3]!.replaceFVar (.fvar x) y).beta #[← mkEqSymm h]
            mkLambdaFVars #[y, h] (← den cy ca (← encOf b))
          let pa ← withLocalDeclD `h p fun h => do
            mkLambdaFVars #[h] (mkAppN (.const ``Eq.rec [.zero, u]) #[α, v, P, pb, .fvar x, ← mkEqSymm h])
          pure (ca, pa)
        else plain
      | _ => plain
    let (cb, pb) ← withLocalDeclD `h (mkNot p) fun h => do let (x, y) ← comp c (args[4]!.beta #[h]); return (x, ← mkLambdaFVars #[h] y)
    let code := mkApp2 (mkConst ``Code.case) cp (codes #[cb, ca])
    return (code, ← rule (← den c code (← encOf e)) ``Den.dite #[pp, pa, pb])
  | ``Decidable.casesOn, _ =>
    -- a structure of a truth value and a proof
    let p := args[0]!
    let i := args[2]!
    let d := mkApp2 (mkConst ``Decidable.decide) p i
    return ← comp c (mkAppN (args[3]!.beta #[d, .proj ``Decidable 1 i]) (args.extract 4 args.size)).headBeta
  | ``BEq.beq, #[α, i, a, b] =>
    let lawful ← try discard <| synthInstance (← mkAppOptM ``LawfulBEq #[α, i]); pure true catch _ => pure false
    if lawful then
      let (ca, pa) ← comp c a
      let (cb, pb) ← comp c b
      let code := mkApp2 (mkConst ``Code.prim) (mkConst ``Prim.eq) (codes #[ca, cb])
      return (code, ← rule (← den c code (← encOf e)) ``Den.beq #[pa, pb])
  | ``Bool.not, #[a] =>
    let (ca, pa) ← comp c a
    let code := mkApp2 (mkConst ``Code.case) ca (codes #[boolQuote true, boolQuote false])
    return (code, ← rule (← den c code (← encOf e)) ``Den.bnot #[pa])
  | ``Nat.succ, #[a] => return ← comp c (mkApp2 (mkConst ``Nat.add) a (mkRawNatLit 1))
  | ``False.elim, _ | ``absurd, _ | ``False.casesOn, _ | ``False.rec, _ => return (mkConst ``Code.stuck, f)
  | _, _ => pure ()
  if fn == `ConLeche.Env.find? && args.size == 2 then
    let (ca, pa) ← comp c (.app (mkConst `ConLeche.Env.consts) args[0]!)
    let (cb, pb) ← comp c args[1]!
    let code := mkApp2 (mkConst ``Code.prim) (mkConst ``Prim.find) (codes #[ca, cb])
    return (code, ← rule (← den c code (← encOf e)) `Machine.Den.findEnv #[pa, pb])
  if let some (_, p, l) := natOps.find? (·.1 == fn) then
    if args.size == 2 then
      let (ca, pa) ← comp c args[0]!
      let (cb, pb) ← comp c args[1]!
      let code := mkApp2 (mkConst ``Code.prim) (mkConst p) (codes #[ca, cb])
      return (code, ← rule (← den c code (← encOf e)) l #[pa, pb])
  for (g, p, l) in [(``Nat.log2, ``Prim.log, ``Den.log), (``Val.tag, ``Prim.tag, ``Den.tag), (``Val.asNumber, ``Prim.asNumber, ``Den.asNumber)] do
   if fn == g && args.size == 1 then
    let (ca, pa) ← comp c args[0]!
    let code := mkApp2 (mkConst ``Code.prim) (mkConst p) (codes #[ca])
    return (code, ← rule (← den c code (← encOf e)) l #[pa])
  for (g, p, l) in [(``looseOf, ``Prim.loose, ``Den.loose), (``freeOf, ``Prim.free, ``Den.free), (``paramOf, ``Prim.param, ``Den.param)] do
   if fn == g && args.size == 3 then
    let (ca, pa) ← comp c args[2]!
    let code := mkApp2 (mkConst ``Code.prim) (mkConst p) (codes #[ca])
    return (code, ← rule (← den c code (← encOf e)) l #[pa])
  -- constructors
  if let some (.ctorInfo k) := env.find? fn then
    if args.size != k.numParams + k.numFields then return ← hole s!"half a constructor {fn}"
    if [``String, ``Decidable].contains k.induct then return ← hole s!"constructor {fn}"
    let fields ←
      (args.extract k.numParams args.size).filterM fun a => return !(← isProof a)
    let (cs, ps) ← compList c fields
    let code := mkApp2 (mkConst ``Code.con) (nat k.cidx) (codes cs)
    if !r.prove then return (code, f)
    let vs := mkList valTy (← fields.mapM (encOf ·))
    return (code, mkAppN (.const ``Den.con []) #[program, r.oracle, r.n, c.rho, nat k.cidx, codes cs, vs, ps])
  if fn.isStr && isNoConfusion env fn then return (mkConst ``Code.stuck, f)
  -- branches
  if fn.isStr && fn.getString! == "casesOn" && (env.find? fn.getPrefix matches some (.inductInfo _)) then
    let T := fn.getPrefix
    let some (.inductInfo info) := env.find? T | return ← hole s!"{fn}"
    if info.numIndices != 0 then return ← hole s!"cases on the family {T}"
    let k := info.numParams + 1
    if args.size < k + 1 + info.ctors.length then return ← hole s!"half a {fn}"
    let major := args[k]!
    let mw ← whnfR major
    if (← constructorApp? mw).isSome then return ← comp c (← whnfCore (mkAppN f (args.set! k mw)))
    let m := k + 1 + info.ctors.length
    return ← cases c major (fun x => return mkAppN f ((args.extract 0 m).set! k x)) (args.extract m args.size)
  if fn == ``Eq.rec then
    let e' ← whnfCore e
    if e'.getAppFn.isConstOf fn then return ← hole s!"{fn}"
    return ← comp c e'
  if let some (.recInfo info) := env.find? fn then
    let k := info.numParams + info.numMotives + info.numMinors
    if info.numIndices != 0 || args.size ≤ k then return ← hole s!"{fn}"
    let major := args[k]!
    let mw ← whnfR major
    if (← constructorApp? mw).isSome then
      let e' ← whnfCore (mkAppN f (args.set! k mw))
      if e'.getAppFn.isConstOf fn then return ← hole s!"{fn} does not reduce"
      return ← comp c e'
    if major.isAppOf fn then return ← hole s!"{fn} calls itself"
    return ← cases c major (fun x => return mkAppN f ((args.extract 0 (k + 1)).set! k x)) (args.extract (k + 1) args.size)
  if (← isMatcher fn) then
    let some e' ← delta? e (· == fn) | return ← hole s!"{fn}"
    return ← comp c e'
  -- fields of structures
  if let some info ← getProjectionFnInfo? fn then
    if info.fromClass then
      if let some e' ← unfoldProjInst e then return ← comp c e'
      return ← hole s!"instance {← ppExpr e}"
    if args.size > info.numParams then
      let s := args[info.numParams]!
      let .const S _ := (← whnf (← inferType s)).getAppFn | return ← hole s!"field {fn}"
      return ← project c e S info.i s (args.extract (info.numParams + 1) args.size)
  let some (.defnInfo d) := env.find? fn | hole s!"no body: {fn}"
  -- a function of the program, or put in its place
  let own := ((`ConLeche).isPrefixOf fn || (`Machine).isPrefixOf fn) && !(fn.toString.splitOn "_sparseCasesOn").length > 1
  let recursive := (← try getUnfoldEqnFor? fn catch _ => pure none).isSome
  if (own && !(← isInstance fn) && !(← isReducible fn)) || recursive then return ← call c e
  let e' := (mkAppN (d.value.instantiateLevelParams d.levelParams us) args).headBeta
  comp c e'

partial def compList (c : Ctx) (es : Array Expr) : M (Array Expr × Expr) := do
  let r ← read
  let mut cs := #[]
  let mut ps := #[]
  for e in es do
    let (a, b) ← comp c e
    cs := cs.push a; ps := ps.push b
  if !r.prove then return (cs, r.n)
  let common := #[program, r.oracle, r.n, c.rho]
  let mut p := mkAppN (.const ``Den.nil []) common
  let mut code := codes #[]
  let mut vs := codes #[] |> fun _ => mkList valTy #[]
  for i in [0:es.size] do
    let j := es.size - 1 - i
    let v ← encOf es[j]!
    p := mkAppN (.const ``Den.cons []) (common ++ #[cs[j]!, code, v, vs, ps[j]!, p])
    code := mkApp3 (.const ``List.cons [.zero]) codeTy cs[j]! code
    vs := mkApp3 (.const ``List.cons [.zero]) valTy v vs
  return (cs, p)

partial def call (c : Ctx) (e : Expr) : M (Expr × Expr) := do
  let r ← read
  let e := c.unname e
  let f := e.getAppFn
  let args := e.getAppArgs
  let kinds ← args.mapM (argKind r.ops ·)
  -- data inside of what stays as it is becomes an argument
  let mut args := args
  let mut inner : Array (Expr × Expr) := #[]
  for i in [0:args.size] do
    if kinds[i]! matches .static then
      let (a, more) ← abstractData r.ops args[i]! inner
      args := args.set! i a; inner := more
  -- variables of the context that are still in there
  let mut caps : Array Expr := #[]
  for a in args, k in kinds do
    if k matches .static then
      for x in (collectFVars {} a).fvarIds do
        if .fvar x != r.ops && !caps.contains (.fvar x) && !(inner.any (·.1 == .fvar x)) then caps := caps.push (.fvar x)
  withPlaceholders inner fun holes => do
  let args := args.map fun a => a.replaceFVars (inner.map (·.1)) holes
  -- types of captured variables may mention others
  let rec go (i : Nat) (ty : Expr) (xs : Array Expr) (app : Expr) : M Expr := do
    if h : i < args.size then
      let ty ← whnf ty
      let .forallE n d b _ := ty | throwError "too many arguments"
      match kinds[i]! with
      | .static => go (i + 1) (b.instantiate1 args[i]) xs (.app app args[i])
      | _ => withLocalDeclD n d fun x => go (i + 1) (b.instantiate1 x) (xs.push x) (.app app x)
    else mkLambdaFVars (caps ++ holes ++ xs) app
  let key ← instantiateMVars (← go 0 (← inferType f) #[] f)
  let mut ks := #[]
  for x in caps do ks := ks.push (!(← isProof x))
  for _ in holes do ks := ks.push true
  let mut actual := caps ++ inner.map (·.2)
  for a in args, k in kinds do
    match k with
    | .static => pure ()
    | .proof => ks := ks.push false; actual := actual.push a
    | .data => ks := ks.push true; actual := actual.push a
  let st ← get
  let idx ← match st.index[key]? with
    | some i => pure i
    | none => do
      let i := st.specs.size
      modify fun s => { s with specs := s.specs.push { key, kinds := ks }, index := s.index.insert key i }
      pure i
  finishCall c e idx actual ks

partial def finishCall (c : Ctx) (e : Expr) (idx : Nat) (actual : Array Expr) (ks : Array Bool) : M (Expr × Expr) := do
  let r ← read
  modify fun s => if s.calls.contains idx then s else { s with calls := s.calls.push idx }
  let data := (actual.zip ks).filterMap fun (a, k) => if k then some a else none
  let (cs, ps) ← compList c data
  let code := mkApp2 (mkConst ``Code.call) (nat idx) (codes cs)
  if !r.prove then return (code, e)
  let some callee := r.callee idx | throwError "function {idx} is not proved yet"
  let vs := mkList valTy (← data.mapM (encOf ·))
  let v ← encOf e
  let body := mkConst (nm "code" idx)
  let refl := mkApp2 (.const ``Eq.refl [.succ .zero]) (.app (.const ``Option [.zero]) codeTy) (mkApp2 (.const ``Option.some [.zero]) codeTy body)
  let nt := mkConst ``Nat
  let h ← withLocalDeclD `m nt fun m => do
    withLocalDeclD `h (← mkAppM ``LT.lt #[m, r.n]) fun h => do
      mkLambdaFVars #[m, h] (mkAppN (callee.beta #[m, h]) actual)
  return (code, mkAppN (.const ``Den.call []) #[program, r.oracle, r.n, c.rho, nat idx, codes cs, vs, body, v, ps, refl, h])
end

/-- the body of function `i`: code, and a proof for all its arguments -/
def body (i : Nat) : M (Expr × Expr) := do
  modify fun s => { s with calls := #[], current := i }
  let spec := (← get).specs[i]!
  lambdaBoundedTelescope spec.key spec.kinds.size fun xs e => do
    let mut c : Ctx := {}
    for (x, k) in (xs.zip spec.kinds).reverse do
      if k then c ← c.push x
    let r ← read
    let (rhs, eq?) ← if spec.direct then pure (e, none) else match ← unfoldEq e with
      | some (rhs, pf) => pure (rhs, some pf)
      | none => do
        let some rhs ← delta? e | throwError "no body: {e}"
        pure (rhs.headBeta, none)
    let (code, pf) ← comp c rhs
    if code.hasFVar then throwError "code with variables: {code}"
    if !r.prove then return (code, e)
    let pf ← match eq? with
      | some h => do
        let t ← whnfR (← inferType e)
        let u ← getDecLevel t
        let i ← synthInstance (mkApp (.const ``Enc [u]) t)
        let h ← mkEqSymm h
        let h ← mkCongrArg (mkApp2 (.const ``Enc.enc [u]) t i) h
        pure <| mkAppN (.const ``Den.cast []) #[program, r.oracle, r.n, c.rho, code, ← encOf rhs, ← encOf e, pf, h]
      | none => pure pf
    return (code, ← mkLambdaFVars xs pf)

/-- what is said about function `i`, at the measure `m` -/
def statement (i : Nat) (m : Expr) : M Expr := do
  let spec := (← get).specs[i]!
  lambdaBoundedTelescope spec.key spec.kinds.size fun xs e => do
    let mut c : Ctx := {}
    for (x, k) in (xs.zip spec.kinds).reverse do
      if k then c ← c.push x
    let r ← read
    mkForallFVars xs (mkAppN (.const ``Den []) #[program, r.oracle, m, c.rho, mkConst (nm "code" i), ← encOf e])
end Compile
end Machine

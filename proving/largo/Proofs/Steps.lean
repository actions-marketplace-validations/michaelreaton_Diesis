-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Program
import Loading
/-!
# The program as numbers

Two for each step. `run` says which program these steps make, and every function is compared with what its steps make.
-/
open Lean Meta
namespace Machine
partial def valueSteps (v : Val) (out : Array (Nat × Nat)) : Array (Nat × Nat) :=
  match v with
  | .num n => digits n out
  | .con t vs => (list vs out).push (13, t)
where
  list (vs : List Val) (out : Array (Nat × Nat)) : Array (Nat × Nat) := match vs with
    | [] => out.push (14, 0)
    | v :: vs => (list vs (valueSteps v out)).push (15, 0)
  digits (n : Nat) (out : Array (Nat × Nat)) : Array (Nat × Nat) :=
    if n < 2 ^ 30 then out.push (11, n) else (digits (n / 2 ^ 30) out).push (12, n % 2 ^ 30)

unsafe def evalVal (e : Expr) : MetaM Val := evalExpr Val (mkConst ``Val) e

partial def listOf (e : Expr) : MetaM (List Expr) := do
  match e.getAppFnArgs with
  | (``List.nil, _) => return []
  | (``List.cons, #[_, a, l]) => return a :: (← listOf l)
  | _ => throwError "no list: {e}"
def natOf (e : Expr) : MetaM Nat := do
  match e with
  | .lit (.natVal n) => return n
  | _ => match ← whnf e with
    | .lit (.natVal n) => return n
    | _ => throwError "no number: {e}"

unsafe def codeSteps (cache : IO.Ref (Std.HashMap Expr (Array (Nat × Nat)))) (e : Expr) (out : Array (Nat × Nat)) : MetaM (Array (Nat × Nat)) := do
  let many (l : Expr) (out : Array (Nat × Nat)) : MetaM (Array (Nat × Nat)) := do
    let cs ← listOf l
    let mut out := out
    for c in cs do out ← codeSteps cache c out
    out := out.push (8, 0)
    for _ in cs do out := out.push (9, 0)
    return out
  match e.getAppFnArgs with
  | (``Code.var, #[i]) => return out.push (0, ← natOf i)
  | (``Code.quote, #[v]) =>
    let t ← match (← cache.get)[v]? with
      | some t => pure t
      | none => do let t := valueSteps (← evalVal v) #[]; cache.modify (·.insert v t); pure t
    return (out ++ t).push (1, 0)
  | (``Code.con, #[t, cs]) => return (← many cs out).push (2, ← natOf t)
  | (``Code.case, #[c, cs]) => return (← many cs (← codeSteps cache c out)).push (3, 0)
  | (``Code.natCase, #[c, z, s]) => return (← codeSteps cache s (← codeSteps cache z (← codeSteps cache c out))).push (4, 0)
  | (``Code.lete, #[c, b]) => return (← codeSteps cache b (← codeSteps cache c out)).push (5, 0)
  | (``Code.call, #[f, cs]) => return (← many cs out).push (6, ← natOf f)
  | (``Code.prim, #[p, cs]) =>
    let .const n _ := p | throwError "{p}"
    let .ctorInfo k ← getConstInfo n | throwError "{p}"
    return (← many cs out).push (7, k.cidx)
  | (``Code.stuck, _) => return out.push (10, 0)
  | _ => throwError "no program: {e}"

/-- Two numbers for each step, and nothing over. -/
def even : List Nat → Bool
  | [] => true
  | _ :: _ :: r => even r
  | [_] => false

theorem run_append : ∀ (a : List Nat) {b : List Nat} (s : Loaded), even a = true → run (a ++ b) s = (run a s).bind (run b)
  | [], _, _, _ => rfl
  | [_], _, _, h => by simp [even] at h
  | k :: n :: r, b, s, h => by
    show (step s k n).bind (run (r ++ b)) = ((step s k n).bind (run r)).bind (run b)
    cases step s k n with
    | none => rfl
    | some t => exact run_append r t h

/-- These steps make this function. -/
def Loads (w : List Nat) (c : Code) : Prop := even w = true ∧ ∀ cs vs fs, run w ⟨cs, vs, fs⟩ = some ⟨cs, vs, fs ++ [c]⟩

inductive AllLoad : List (List Nat) → List Code → Prop
  | nil : AllLoad [] []
  | cons {w c ws cs} : Loads w c → AllLoad ws cs → AllLoad (w :: ws) (c :: cs)

theorem AllLoad.run {ws : List (List Nat)} {cs : List Code} (h : AllLoad ws cs) : ∀ fs, Machine.run ws.flatten ⟨[], [], fs⟩ = some ⟨[], [], fs ++ cs⟩ := by
  induction h with
  | nil => intro fs; simp [Machine.run]
  | cons l _ ih => intro fs; rw [List.flatten_cons, run_append _ _ l.1, l.2]; show Machine.run _ _ = _; rw [ih]; simp

/-- No table of the C# source is longer: the translator from compiled code takes no longer ones. -/
def tableSize : Nat := 1024

/-- Some tables with the same numbers as some functions. -/
structure Group where
  tables : Array (Array Nat) := #[]
  functions : Nat := 0

/-- Which functions stand in which tables: as many whole ones as go into one, and a longer one in tables of its own. -/
def group (functions : Array (Array Nat)) : Array Group := Id.run do
  let mut groups := #[]
  let mut table := #[]
  let mut many := 0
  for f in functions do
    if many ≠ 0 && table.size + f.size > tableSize then
      groups := groups.push { tables := #[table], functions := many }
      table := #[]; many := 0
    if f.size > tableSize then
      let parts := (Array.range ((f.size + tableSize - 1) / tableSize)).map fun i => f.extract (i * tableSize) ((i + 1) * tableSize)
      groups := groups.push { tables := parts, functions := 1 }
    else
      table := table ++ f; many := many + 1
  if many ≠ 0 then groups := groups.push { tables := #[table], functions := many }
  return groups

/-- How many tables one method adds. -/
def tablesOfMethod : Nat := 16

def threeDigits (n : Nat) : String := let s := toString n; "".pushn '0' (3 - s.length) ++ s

/-- The C# source with the program. -/
def programSource (tables : Array (Array Nat)) : String := Id.run do
  let methods := (tables.size + tablesOfMethod - 1) / tablesOfMethod
  let mut s := "// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis\n// SPDX-License-Identifier: Apache-2.0\n\nusing System.Collections.Generic;\n\nnamespace Diesis.Largo;\n\n"
  s := s ++ "/// <summary>The program that the machine runs: con-leche's check of a declaration, as numbers. ../Proofs/Steps.lean writes this file, and ../Proofs/Numbers.lean proves that the compiled tables have the right numbers.</summary>\n"
  s := s ++ "internal static class CheckedProgram\n{\n    public static int[] Numbers()\n    {\n        List<int> all = [];\n"
  for m in [0:methods] do s := s ++ s!"        AddFrom{threeDigits (m * tablesOfMethod)}(all);\n"
  s := s ++ "        return all.ToArray();\n    }\n\n    private static void Add(List<int> all, int[] table)\n    {\n        for (int i = 0; i < table.Length; i++) all.Add(table[i]);\n    }\n"
  for m in [0:methods] do
    s := s ++ s!"\n    private static void AddFrom{threeDigits (m * tablesOfMethod)}(List<int> all)\n    \{\n"
    for t in [m * tablesOfMethod:min tables.size ((m + 1) * tablesOfMethod)] do s := s ++ s!"        Add(all, s_table{threeDigits t});\n"
    s := s ++ "    }\n"
  for t in [0:tables.size] do
    s := s ++ s!"\n    private static readonly int[] s_table{threeDigits t} =\n    [\n"
    let numbers := tables[t]!
    for line in [0:(numbers.size + 39) / 40] do
      s := s ++ "        " ++ ", ".intercalate ((numbers.extract (line * 40) ((line + 1) * 40)).toList.map toString) ++ ",\n"
    s := s ++ "    ];\n"
  return s ++ "}\n"

/-- The steps of a function, as the file with the program has them. -/
def numbersOf (e : Expr) : MetaM (Array Nat) := do return (← (← listOf e).mapM natOf).toArray

/-- Writes the C# source with the steps, and proves for each function that its steps make it. -/
unsafe def makeSteps (file : String) : MetaM Unit := do
  let cache ← IO.mkRef {}
  let mut numbers : Array (Array Nat) := #[]
  let nat := mkConst ``Nat
  let add (d : Declaration) : MetaM Unit := do
    match (← getEnv).addDeclCore 0 0 d none with
    | .ok env => setEnv env
    | .error e => throwError (e.toMessageData {})
  let mut i := 0
  let mut words : List Expr := []
  let mut codes : List Expr := []
  let mut proofs : List Expr := []
  while (← getEnv).contains (Compile.nm "code" i) do
    let code := mkConst (Compile.nm "code" i)
    let some v := (← getConstInfo (Compile.nm "code" i)).value? | throwError "no value"
    let steps := ((← codeSteps cache v #[]).push (16, 0)).toList.flatMap fun (a, b) => [a, b]
    numbers := numbers.push steps.toArray
    let list ← mkListLit nat (steps.map mkRawNatLit)
    let w := Compile.nm "steps" i
    add <| .defnDecl { name := w, levelParams := [], type := mkApp (.const ``List [.zero]) nat, value := list, hints := .abbrev, safety := .safe }
    let statement := mkApp2 (mkConst ``Loads) (mkConst w) code
    let lists (t : Name) := mkApp (.const ``List [.zero]) (mkConst t)
    let second ← withLocalDeclD `cs (lists ``Code) fun cs => withLocalDeclD `vs (lists ``Val) fun vs => withLocalDeclD `fs (lists ``Code) fun fs => do
      let after ← mkAppM ``HAppend.hAppend #[fs, ← mkListLit (mkConst ``Code) [code]]
      mkLambdaFVars #[cs, vs, fs] (← mkEqRefl (← mkAppM ``Option.some #[mkApp3 (mkConst ``Loaded.mk) cs vs after]))
    let bool := mkConst ``Bool.true
    let first := mkApp2 (.const ``Eq.refl [1]) (mkConst ``Bool) bool
    let e1 ← mkEq (mkApp (mkConst ``even) (mkConst w)) bool
    let e2 ← do
      let .app (.app _ _) r := (← whnfD statement) | throwError "no conjunction"
      pure r
    let t := Compile.nm "loads" i
    add <| .thmDecl { name := t, levelParams := [], type := statement, value := mkApp4 (mkConst ``And.intro) e1 e2 first second }
    words := mkConst w :: words; codes := code :: codes; proofs := mkConst t :: proofs
    i := i + 1
  let many := mkApp (.const ``List [.zero]) nat
  let ws ← mkListLit many words.reverse
  add <| .defnDecl { name := `Machine.functionSteps, levelParams := [], type := mkApp (.const ``List [.zero]) many, value := ws, hints := .abbrev, safety := .safe }
  let mut proof := mkConst ``AllLoad.nil
  let mut wl ← mkListLit many []
  let mut cl ← mkListLit (mkConst ``Code) []
  for w in words, c in codes, p in proofs do
    proof := mkApp6 (mkConst ``AllLoad.cons) w c wl cl p proof
    wl := mkApp3 (.const ``List.cons [.zero]) many w wl
    cl := mkApp3 (.const ``List.cons [.zero]) (mkConst ``Code) c cl
  add <| .defnDecl { name := `Machine.functionCodes, levelParams := [], type := mkApp (.const ``List [.zero]) (mkConst ``Code), value := cl, hints := .abbrev, safety := .safe }
  add <| .thmDecl { name := `Machine.allLoad, levelParams := [], type := mkApp2 (mkConst ``AllLoad) (mkConst `Machine.functionSteps) (mkConst `Machine.functionCodes), value := proof }
  let tables := (group numbers).flatMap fun (g : Group) => g.tables
  IO.FS.writeFile file (programSource tables)
  logInfo m!"{i} functions written, {tables.size} tables"
end Machine
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
#eval Machine.makeSteps "../Diesis.Largo.Machine/CheckedProgram.cs"

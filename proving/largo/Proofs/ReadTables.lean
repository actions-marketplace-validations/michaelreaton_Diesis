-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import AssemblyTables

/-!
# The constants and the places of the functions

They are read from the compiled tables. Whatever this file reads, the kernel compares it with the tables again, and what the steps for the constants make is checked by it as well.
-/
open Lean Meta Dotnet
namespace Machine

/-- What the steps for the constants make. The kernel checks it: `constants_are`. -/
def makeConstants : MetaM Unit := do
  let numbers := (← (← tablesOf "Constants").mapM numbersOf).flatten
  addNumbers `Machine.constantSteps numbers
  let mut made : Array Expr := #[]
  let mut constants : Array Expr := #[]
  let val := mkConst ``Val
  for i in [0:numbers.size / 4] do
    let (kind, a, b, c) := (numbers[4 * i]!, numbers[4 * i + 1]!, numbers[4 * i + 2]!, numbers[4 * i + 3]!)
    if kind = 5 then
      constants := constants.push made[a]!; made := made.push val
    else
      let tree (parts : List Expr) : MetaM Expr := return mkApp2 (mkConst ``Val.con) (mkRawNatLit a) (← mkListLit val parts)
      let value ← match kind with
        | 0 => pure <| mkApp (mkConst ``Val.num) (mkRawNatLit a)
        | 1 => do
          let some v := (← getConstInfo made[a]!.constName!).value? | throwError "no value"
          let .app _ (.lit (.natVal n)) := v | throwError "no number"
          pure <| mkApp (mkConst ``Val.num) (mkRawNatLit (n * 1073741824 + b))
        | 2 => tree []
        | 3 => tree [made[b]!]
        | 4 => tree [made[b]!, made[c]!]
        | _ => throwError "no such step"
      let name := nameOf "value" i
      addChecked <| .defnDecl { name, levelParams := [], type := val, value, hints := .abbrev, safety := .safe }
      made := made.push (mkConst name)
  addChecked <| .defnDecl { name := `Machine.constants, levelParams := [], type := mkApp (.const ``List [.zero]) val, value := ← mkListLit val constants.toList, hints := .abbrev, safety := .safe }
  let list := mkApp (.const ``List [.zero]) val
  let all := mkApp2 (.const ``Option.some [.zero]) list (mkConst `Machine.constants)
  let statement ← mkEq (← mkAppM ``_root_.Loop.constantsBack #[mkConst `Machine.constantSteps, mkRawNatLit 0, ← mkListLit (mkApp (.const ``Option [.zero]) val) [], ← mkListLit val []]) all
  addChecked <| .thmDecl { name := `Machine.constants_back, levelParams := [], type := statement, value := ← mkEqRefl all }
  logInfo m!"{constants.size} constants"

/-- Where each function begins, how many values it takes, and its numbers: `words_…`. Before all functions stands the instruction that says that nothing is given. -/
def makePlaces : MetaM Unit := do
  let code := (← (← tablesOf "Code").mapM numbersOf).flatten
  let starts := (← (← tablesOf "Starts").mapM numbersOf).flatten
  addNumbers `Machine.places starts
  addNumbers `Machine.valueCounts (← (← tablesOf "Counts").mapM numbersOf).flatten
  addNumbers `Machine.memoKinds (← (← tablesOf "Remembered").mapM numbersOf).flatten
  addNumbers `Machine.before (code.extract 0 starts[0]!)
  for i in [0:starts.size] do addNumbers (nameOf "words" i) (code.extract starts[i]! (starts[i + 1]?.getD code.size))
  logInfo m!"{starts.size} functions, {code.size} numbers"

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
#eval makeConstants
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
#eval makePlaces
/-- Making them step by step gives the constants. -/
theorem constants_are : _root_.Loop.constantsOf constantSteps [] [] = some constants := (_root_.Loop.constantsBack_is constantSteps [] []).symm.trans constants_back
end Machine

-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Placing
import Matches0
import Matches1
import Matches2
import Matches3

/-!
# The numbers in the assembly are the program
-/
open Lean Meta Dotnet
namespace Machine
open Loop (natsOf)

/-- The list of all functions, and `placed`, which joins what was proved of each one. -/
def join : MetaM Unit := do
  let code := mkConst ``Code
  let list (t : Expr) := mkApp (.const ``List [.zero]) t
  let cons (t a l : Expr) := mkApp3 (.const ``List.cons [.zero]) t a l
  let nil (t : Expr) := mkApp (.const ``List.nil [.zero]) t
  let nat := mkConst ``Nat
  let numbers (n : Name) : MetaM (Array Nat) := do
    let some v := (← getConstInfo n).value? | throwError "no value"
    return (← (← listOf v).mapM fun | .lit (.natVal n) => pure n | _ => throwError "no number").toArray
  let places ← numbers `Machine.places
  let counts ← numbers `Machine.valueCounts
  let K := mkConst `Machine.constants
  let mut next := 0
  let mut lengths := #[]
  for i in [0:places.size] do lengths := lengths.push (← numbers (nameOf "words" i)).size
  next := places.back! + lengths.back!
  let mut proof := mkApp2 (mkConst ``Placed.nil) K (mkRawNatLit next)
  let mut ws := nil nats
  let mut cs := nil code
  let mut ks := nil nat
  let mut ss := nil nat
  for j in [0:places.size] do
    let i := places.size - 1 - j
    let w := mkConst (nameOf "words" i)
    let c := mkConst (Compile.nm "code" i)
    let (q, n, k) := (mkRawNatLit places[i]!, mkRawNatLit lengths[i]!, mkRawNatLit counts[i]!)
    let checked := mkConst (nameOf "matches" i)
    let some (_, call, _) := (← inferType checked).eq? | throwError "no equation"
    let refl (x : Expr) := mkApp2 (.const ``Eq.refl [1]) nat x
    proof := mkAppN (mkConst ``Placed.cons) #[K, q, n, mkRawNatLit next, k, w, call.appArg!, c, ws, cs, ks, ss, checked, refl n, refl (mkRawNatLit next), proof]
    ws := cons nats w ws; cs := cons code c cs; ks := cons nat k ks; ss := cons nat q ss
    next := places[i]!
  addChecked <| .defnDecl { name := `Machine.functionCodes, levelParams := [], type := list code, value := cs, hints := .abbrev, safety := .safe }
  addChecked <| .defnDecl { name := `Machine.functionWords, levelParams := [], type := list nats, value := ws, hints := .abbrev, safety := .safe }
  addChecked <| .thmDecl { name := `Machine.placed, levelParams := [], type := mkAppN (mkConst ``Placed) #[K, mkRawNatLit 1, mkConst `Machine.functionWords, mkConst `Machine.functionCodes, mkConst `Machine.valueCounts, mkConst `Machine.places], value := proof }

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
#eval join
set_option maxRecDepth 1000000 in
theorem program_is : program = fun i => functionCodes[i]? := rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
#eval show MetaM Unit from do
  let mut words := #[`Machine.before]
  while (← getEnv).contains (nameOf "words" (words.size - 1)) do words := words.push (nameOf "words" (words.size - 1))
  compareTables "Code" words
  compareTables "Starts" #[`Machine.places]
  compareTables "Counts" #[`Machine.valueCounts]
  compareTables "Remembered" #[`Machine.memoKinds]
  compareTables "Constants" #[`Machine.constantSteps]
end Machine

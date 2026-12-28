-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import ReadTables
import Compiling

/-!
# The numbers of every function run like the function

`compareFunctions` lets the kernel evaluate `function` for the functions with these numbers. The hints say where the parts of a function end. They come from `Compiling.lean`, which has written the numbers, and wrong ones only make the comparison fail.
-/
open Lean Meta
namespace Machine

def compareFunctions (first last : Nat) : MetaM Unit := do
  let some places := (← getConstInfo `Machine.places).value? | throwError "no value"
  let some counts := (← getConstInfo `Machine.valueCounts).value? | throwError "no value"
  let places := (← listOf places).toArray
  let counts := (← listOf counts).toArray
  let bool := mkConst ``Bool.true
  for i in [first:min last places.size] do
    let statement ← mkEq (mkAppN (mkConst ``function) #[mkConst `Machine.constants, counts[i]!, places[i]!, mkConst (Compile.nm "code" i), mkConst (nameOf "words" i), mkConst (nameOf "hints" i)]) bool
    try
      addChecked <| .thmDecl { name := nameOf "matches" i, levelParams := [], type := statement, value := mkApp2 (.const ``Eq.refl [1]) (mkConst ``Bool) bool }
    catch e => throwError "function {i}: {← e.toMessageData.toString}"
end Machine

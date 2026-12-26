-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Std
import Lean
open Lean
def isShown : ConstantInfo → Bool
  | .thmInfo _ | .ctorInfo _ | .recInfo _ | .quotInfo _ => false
  | _ => true
#eval show CoreM Unit from do
  let env ← getEnv
  let mut out := #[]
  let all := env.constants.fold (init := #[]) fun (a : Array (Name × ConstantInfo)) n c => a.push (n, c)
  for (n, c) in all do
    let some m := env.getModuleIdxFor? n | continue
    let root := env.header.moduleNames[m.toNat]!.getRoot
    if (root == `Init || root == `Std) && isShown c && !isPrivateName n then out := out.push (n.toString)
  IO.FS.writeFile "names.txt" (String.intercalate "\n" out.toList ++ "\n")

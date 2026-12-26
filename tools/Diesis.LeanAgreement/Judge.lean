/-
Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
SPDX-License-Identifier: Apache-2.0

Asks Lean's own kernel about many files in one process: `lean --run Judge.lean`. The two calls are those of
`leanchecker --from-export`: read the file, and replay it into an empty environment. A path comes in on each line,
and a line goes out: `A` for accepted, or `R` and the reason of the reader or the kernel for refused.
-/
import Lean.Replay
import LeanExport.Parse
open Lean

def answer (path : String) : IO String := do
  try
    let file ← IO.FS.withFile path .read fun handle => LeanExport.parseStream (.ofHandle handle)
    let empty ← mkEmptyEnvironment
    discard <| empty.toKernelEnv.replay file.constMap
    return "A"
  catch error =>
    return "R " ++ String.ofList ((toString error).toList.map fun c => if c == '\n' || c == '\r' then ' ' else c)

partial def main : IO Unit := do
  let line ← (← IO.getStdin).getLine
  unless line.isEmpty do
    let output ← IO.getStdout
    output.putStrLn (← answer line.trimAscii.toString)
    output.flush
    main

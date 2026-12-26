-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import KernelProofs
import Lean.Util.CollectAxioms

/-! `lake build` alone accepts a proof with a gap and only warns. With this file it fails: the theorems may rest on the three axioms of Lean and on nothing else. -/

run_cmd
  for theorem_ in [``Kernel.equality_keys_are_exact, ``Kernel.plan_keys_are_exact, ``Kernel.term_numbers_are_exact, ``Kernel.ranks_name_the_variables] do
    for axiom_ in ← Lean.collectAxioms theorem_ do
      unless [``propext, ``Quot.sound, ``Classical.choice].contains axiom_ do throwError "{theorem_} rests on {axiom_}"

-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Assembled

/-!
# The numbers that the machine gets are the numbers in the assembly
-/
open Dotnet
namespace Machine
open Loop (natsOf)

chained Code
chained Starts
chained Counts
chained Remembered
chained Constants

theorem size_of {a : Array (BitVec 32)} {l : List Nat} (h : natsOf a = l) : a.size = l.length := by subst h; simp [natsOf]

theorem code_are : Compiled.Diesis.Largo.CheckedProgram.Code.ifReturns fun a => a.size < 2 ^ 31 ∧ natsOf a = (before :: functionWords).flatten :=
  chainCode ▸ together shortCode sameCode (by decide +kernel)
theorem starts_are : Compiled.Diesis.Largo.CheckedProgram.Starts.ifReturns fun a => a.size < 2 ^ 31 ∧ natsOf a = places := by
  rw [chainStarts]
  exact Outcome.ifReturns_mono (together shortStarts sameStarts (by decide +kernel)) fun a h => ⟨h.1, h.2.trans (List.append_nil _)⟩
theorem counts_are : Compiled.Diesis.Largo.CheckedProgram.Counts.ifReturns fun a => a.size ≤ 2 ^ 20 ∧ natsOf a = valueCounts := by
  rw [chainCounts]
  exact Outcome.ifReturns_mono (together shortCounts sameCounts (by decide +kernel)) fun a h =>
    have e := h.2.trans (List.append_nil _); ⟨by rw [size_of e]; decide +kernel, e⟩
theorem remembered_short : Compiled.Diesis.Largo.CheckedProgram.Remembered.ifReturns fun a => a.size < 2 ^ 31 := by
  rw [chainRemembered]
  exact Outcome.ifReturns_mono (together shortRemembered sameRemembered (by decide +kernel)) fun a h => h.1
theorem steps_are : Compiled.Diesis.Largo.CheckedProgram.Constants.ifReturns fun a => a.size < 2 ^ 30 ∧ natsOf a = constantSteps := by
  rw [chainConstants]
  exact Outcome.ifReturns_mono (together shortConstants sameConstants (by decide +kernel)) fun a h =>
    have e := h.2.trans (List.append_nil _); ⟨by rw [size_of e]; decide +kernel, e⟩
end Machine

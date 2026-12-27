-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Steps

/-!
The numbers that the constructor is given make con-leche's check.
-/

namespace Machine
/-- The numbers that the constructor is given. -/
noncomputable def words : List Nat := functionSteps.flatten
theorem run_words : run words ⟨[], [], []⟩ = some ⟨[], [], functionCodes⟩ := allLoad.run []
set_option maxRecDepth 1000000 in
theorem program_is : program = fun i => functionCodes[i]? := rfl
end Machine
#print axioms Machine.run_words

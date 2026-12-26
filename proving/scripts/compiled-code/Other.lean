-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Compiled

/-! A theorem about a model, in a file whose `bind` is not that of the library: it ends without an answer after an exception. -/

theorem Claims.guarded_throws (x : BitVec 32) (h : x.slt 0#32) : Compiled.Diesis.Samples.Integers.Guarded x = .unfinished := by
  simp [Compiled.Diesis.Samples.Integers.Guarded, Compiled.Diesis.Samples.Integers.Require, h, Dotnet.Outcome.bind]

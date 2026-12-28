-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Matching

/-! The functions from 0 on, below 310, or all that there are. -/
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
#eval Machine.compareFunctions 0 310

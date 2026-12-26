-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Rule
import Compiled
open Compiled.System
namespace Calendar

/-- The ticks of a `DateTime`: the lower 62 of its 64 bits. The upper two say whether it is local time or UTC. -/
def ticks (t : DateTime) : Nat := t._dateData.toNat % 2 ^ 62

/-- The days from 1 January of the year 1 to a `DateTime`. -/
def days (t : DateTime) : Nat := ticks t / 864000000000

end Calendar

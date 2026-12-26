-- Written by diesis from compiled code. Changes by hand do not last: a test compares this file with the code.
-- of System.DateTime.get_Year
-- of System.DateTime.get_Month
-- of System.DateTime.get_Day
import Dotnet

/-- `struct System.ValueTuple<uint, uint>` -/
structure Compiled.System.ValueTuple_of_uint_uint where
  Item1 : BitVec 32
  Item2 : BitVec 32

/-- `struct System.DateTime` -/
structure Compiled.System.DateTime where
  _dateData : BitVec 64

/-- `new System.ValueTuple<uint, uint>(uint item1, uint item2)` -/
def Compiled.System.ValueTuple_of_uint_uint.new (item1 item2 : BitVec 32) : Dotnet.Outcome Compiled.System.ValueTuple_of_uint_uint :=
  .value { Item1 := item1, Item2 := item2 }

/-- `System.ValueTuple<uint, uint> System.Math.DivRem(uint left, uint right)` -/
def Compiled.System.Math.DivRem_uint_uint (left right : BitVec 32) : Dotnet.Outcome Compiled.System.ValueTuple_of_uint_uint :=
  if right = 0#32 then .throws .divideByZero
  else
    let v1 : BitVec 32 := left / right
    Compiled.System.ValueTuple_of_uint_uint.new v1 (left - (v1 * right))

/-- `int System.DateTime.GetYear(ulong dateData)` -/
def Compiled.System.DateTime.GetYear (dateData : BitVec 64) : Dotnet.Outcome (BitVec 32) :=
  (Compiled.System.Math.DivRem_uint_uint (((dateData &&& 4611686018427387903#64) / 216000000000#64).setWidth 32 ||| 3#32) 146097#32).bind fun (r1 : Compiled.System.ValueTuple_of_uint_uint) =>
    .value (1#32 + ((100#32 * r1.Item1) + ((r1.Item2 ||| 3#32) / 1461#32)))

/-- `int System.DateTime.get_Year()` -/
def Compiled.System.DateTime.get_Year (self : Compiled.System.DateTime) : Dotnet.Outcome (BitVec 32) :=
  Compiled.System.DateTime.GetYear self._dateData

/-- `ulong System.DateTime.get_UTicks()` -/
def Compiled.System.DateTime.get_UTicks (self : Compiled.System.DateTime) : Dotnet.Outcome (BitVec 64) :=
  .value (self._dateData &&& 4611686018427387903#64)

/-- `ulong System.Math.BigMul(uint a, uint b)` -/
def Compiled.System.Math.BigMul_uint_uint (a b : BitVec 32) : Dotnet.Outcome (BitVec 64) :=
  .value (a.setWidth 64 * b.setWidth 64)

/-- `int System.DateTime.get_Month()` -/
def Compiled.System.DateTime.get_Month (self : Compiled.System.DateTime) : Dotnet.Outcome (BitVec 32) :=
  (Compiled.System.DateTime.get_UTicks self).bind fun (r1 : BitVec 64) =>
    (Compiled.System.Math.BigMul_uint_uint 2939745#32 (((((r1 / 216000000000#64).setWidth 32 ||| 3#32) + 1224#32) % 146097#32) ||| 3#32)).bind fun (r2 : BitVec 64) =>
      let v1 : BitVec 32 := ((r2.setWidth 32 / 11758980#32).setWidth 16).setWidth 32
      .value (((((2141#32 * v1) + 197913#32).sshiftRight' 16#32).setWidth 16).setWidth 32 - (if v1.slt 306#32 then 0#32
                                                                                             else 12#32))

/-- `int System.DateTime.get_Day()` -/
def Compiled.System.DateTime.get_Day (self : Compiled.System.DateTime) : Dotnet.Outcome (BitVec 32) :=
  (Compiled.System.DateTime.get_UTicks self).bind fun (r1 : BitVec 64) =>
    (Compiled.System.Math.BigMul_uint_uint 2939745#32 (((((r1 / 216000000000#64).setWidth 32 ||| 3#32) + 1224#32) % 146097#32) ||| 3#32)).bind fun (r2 : BitVec 64) =>
      .value (((((2141#32 * ((r2.setWidth 32 / 11758980#32).setWidth 16).setWidth 32) + 197913#32).setWidth 16).setWidth 32).sdiv 2141#32 + 1#32)

-- Written by diesis from compiled code. Changes by hand do not last: a test compares this file with the code.
-- of Diesis.ValueStore.ConversionKey
-- of Diesis.TypeChecker.EqualityKey
-- of Diesis.ValueChecker.PlanKey
-- of Diesis.TermNodes.Before
-- of Diesis.TermNodes.Nth
-- of Diesis.TermNodes.From
-- of Diesis.ValueChecker.RanksPortable
import Dotnet

/-- `struct Diesis.ExprId` -/
structure Compiled.Diesis.ExprId where
  Value : BitVec 32

/-- `ulong Diesis.ValueStore.ConversionKey(uint a, uint b)` -/
def Compiled.Diesis.ValueStore.ConversionKey (a b : BitVec 32) : Dotnet.Outcome (BitVec 64) :=
  let v1 : BitVec 64 := b.setWidth 64
  let v2 : BitVec 64 := a.setWidth 64
  .value (if a.ult b then (v2 <<< 32#32) ||| v1
          else (v1 <<< 32#32) ||| v2)

/-- `ulong Diesis.TypeChecker.EqualityKey(Diesis.ExprId x, Diesis.ExprId y)` -/
def Compiled.Diesis.TypeChecker.EqualityKey (x y : Compiled.Diesis.ExprId) : Dotnet.Outcome (BitVec 64) :=
  .value ((x.Value.setWidth 64 <<< 32#32) ||| y.Value.setWidth 64)

/-- `ulong Diesis.ValueChecker.PlanKey(uint expr, int level)` -/
def Compiled.Diesis.ValueChecker.PlanKey (expr level : BitVec 32) : Dotnet.Outcome (BitVec 64) :=
  .value (expr.setWidth 64 ||| (((level.setWidth 8).setWidth 32).setWidth 64 <<< 32#32))

/-- `uint Diesis.TermNodes.Before(uint number)` -/
def Compiled.Diesis.TermNodes.Before (number : BitVec 32) : Dotnet.Outcome (BitVec 32) :=
  .value (number * 2863311531#32)

/-- `new Diesis.ExprId(uint Value)` -/
def Compiled.Diesis.ExprId.new (Value : BitVec 32) : Dotnet.Outcome Compiled.Diesis.ExprId :=
  .value { Value := Value }

/-- `Diesis.ExprId Diesis.TermNodes.Nth(uint index)` -/
def Compiled.Diesis.TermNodes.Nth (index : BitVec 32) : Dotnet.Outcome Compiled.Diesis.ExprId :=
  Compiled.Diesis.ExprId.new (index * 3#32)

/-- `int Diesis.TermNodes.From(long place)` -/
def Compiled.Diesis.TermNodes.From (place : BitVec 64) : Dotnet.Outcome (BitVec 32) :=
  if place.saddOverflow 2#64 then .throws .overflow
  else
    let v1 : BitVec 64 := (place + 2#64).sdiv 3#64
    if v1.smulOverflow 3#64 then .throws .overflow
    else
      let v2 : BitVec 64 := v1 * 3#64
      let v3 : BitVec 32 := v2.setWidth 32
      if v3.signExtend 64 = v2 then .value v3
      else .throws .overflow

/-- One round of loop 1 in `uint Diesis.ValueChecker.RanksPortable(ulong subset, ulong support)` -/
def Compiled.Diesis.ValueChecker.RanksPortable.loop1 (subset support : BitVec 64) (x1 x2 : BitVec 32) : Dotnet.Outcome (Dotnet.Step (BitVec 64 × BitVec 32 × BitVec 32) (BitVec 32)) :=
  if support = 0#64 then .value (.done x1)
  else
    .value (.next (support &&& (support - 1#64), if ((subset &&& support) &&& (0#64 - support)) = 0#64 then x1
                                                 else x1 ||| (1#32 <<< (x2 &&& 31#32)), x2 + 1#32))

/-- `uint Diesis.ValueChecker.RanksPortable(ulong subset, ulong support)` -/
def Compiled.Diesis.ValueChecker.RanksPortable (subset support : BitVec 64) : Dotnet.Outcome (BitVec 32) :=
  Dotnet.loop (fun (s : BitVec 64 × BitVec 32 × BitVec 32) =>
     Compiled.Diesis.ValueChecker.RanksPortable.loop1 subset s.1 s.2.1 s.2.2) (support, 0#32, 0#32)

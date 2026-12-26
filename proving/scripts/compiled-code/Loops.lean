-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import DotnetBits
open Dotnet

/-!
What `side_by_side` has to prove without help: that the first part of the input gives the first part of the output. The models are those of the methods in
`Diesis.Proving.Tests/ProposedLoops.cs`. Nothing is exported from here. The script that makes the exports compiles this file with every version of Lean, and stops if one of
these is no longer proved, or if one that is false is.
-/
set_option maxRecDepth 4000
set_option maxHeartbeats 0

namespace Compiled

/-- One round of loop 1 in `long[] Loops.RunningTotal(int[] values)` -/
def Loops.RunningTotal.loop1 (values : Array (BitVec 32)) (x1 : BitVec 32) (x2 : Array (BitVec 64)) (x3 : BitVec 64) : Dotnet.Outcome (Dotnet.Step (BitVec 32 × Array (BitVec 64) × BitVec 64) (Array (BitVec 64))) :=
  if x1.slt (BitVec.ofNat 32 values.size) then
    if x1.toNat < values.size then
      if x1.toNat < x2.size then
        let v1 : BitVec 64 := x3 + (values.getD x1.toNat 0#32).signExtend 64
        .value (.next (x1 + 1#32, x2.setIfInBounds x1.toNat v1, v1))
      else .throws .indexOutOfRange
    else .throws .indexOutOfRange
  else .value (.done x2)

/-- `long[] Loops.RunningTotal(int[] values)` -/
def Loops.RunningTotal (values : Array (BitVec 32)) : Dotnet.Outcome (Array (BitVec 64)) :=
  let v1 : BitVec 32 := BitVec.ofNat 32 values.size
  if v1.slt 0#32 then .throws .overflow
  else
    Dotnet.loop (fun (s : BitVec 32 × Array (BitVec 64) × BitVec 64) =>
       Loops.RunningTotal.loop1 values s.1 s.2.1 s.2.2) (0#32, Array.replicate v1.toNat 0#64, 0#64)

/-- One round of loop 1.1 in `int[] Loops.Windows(int[] values, int width)` -/
def Loops.Windows.loop1.loop1 (x1 : BitVec 32) (x2 values : Array (BitVec 32)) (x3 x4 : BitVec 32) : Dotnet.Outcome (Dotnet.Step (BitVec 32 × BitVec 32) (Dotnet.Step (BitVec 32 × Array (BitVec 32)) (Array (BitVec 32)))) :=
  if x1.slt x3 then
    if x1.toNat < x2.size then .value (.done (.next (x1 + 1#32, x2.setIfInBounds x1.toNat x4)))
    else .throws .indexOutOfRange
  else if x3.toNat < values.size then .value (.next (x3 + 1#32, x4 + values.getD x3.toNat 0#32))
  else .throws .indexOutOfRange

/-- One round of loop 1 in `int[] Loops.Windows(int[] values, int width)` -/
def Loops.Windows.loop1 (values : Array (BitVec 32)) (width x1 : BitVec 32) (x2 : Array (BitVec 32)) : Dotnet.Outcome (Dotnet.Step (BitVec 32 × Array (BitVec 32)) (Array (BitVec 32))) :=
  if x1.slt (BitVec.ofNat 32 values.size) then
    Dotnet.loop (fun (s : BitVec 32 × BitVec 32) =>
       Loops.Windows.loop1.loop1 x1 x2 values s.1 s.2) ((x1 - width) + 1#32, 0#32)
  else .value (.done x2)

/-- `int[] Loops.Windows(int[] values, int width)` -/
def Loops.Windows (values : Array (BitVec 32)) (width : BitVec 32) : Dotnet.Outcome (Array (BitVec 32)) :=
  let v1 : BitVec 32 := BitVec.ofNat 32 values.size
  if v1.slt 0#32 then .throws .overflow
  else
    Dotnet.loop (fun (s : BitVec 32 × Array (BitVec 32)) =>
       Loops.Windows.loop1 values width s.1 s.2) (width - 1#32, Array.replicate v1.toNat 0#32)

/-- `bool System.Int32.IsNegative(int value)` -/
def Compiled.System.Int32.IsNegative (value : BitVec 32) : Dotnet.Outcome Bool :=
  .value (value.slt 0#32)

/-- `void System.ArgumentOutOfRangeException.ThrowNegativeOrZero(int value, string paramName)` -/
def Compiled.System.ArgumentOutOfRangeException.ThrowNegativeOrZero_of_int (_value : BitVec 32) : Dotnet.Outcome Unit :=
  .throws .argumentOutOfRange

/-- `bool System.Int32.System.Numerics.INumberBase<System.Int32>.IsZero(int value)` -/
def Compiled.System.Int32.«System.Numerics.INumberBase<System.Int32>.IsZero» (value : BitVec 32) : Dotnet.Outcome Bool :=
  .value (decide (value = 0#32))

/-- `void System.ArgumentOutOfRangeException.ThrowIfNegativeOrZero(int value, string paramName)` -/
def Compiled.System.ArgumentOutOfRangeException.ThrowIfNegativeOrZero_of_int (value : BitVec 32) : Dotnet.Outcome Unit :=
  (Compiled.System.Int32.IsNegative value).bind fun (r1 : Bool) =>
    let next1 : Dotnet.Outcome Unit := Compiled.System.ArgumentOutOfRangeException.ThrowNegativeOrZero_of_int value
    if r1 then next1
    else
      (Compiled.System.Int32.«System.Numerics.INumberBase<System.Int32>.IsZero» value).bind fun (r2 : Bool) =>
        if r2 then next1
        else .value ()

/-- One round of loop 1 in `int[] Loops.MovingSum(int[] values, int width)` -/
def Loops.MovingSum.loop1 (values : Array (BitVec 32)) (width x1 : BitVec 32) (x2 : Array (BitVec 32)) (x3 : BitVec 32) : Dotnet.Outcome (Dotnet.Step (BitVec 32 × Array (BitVec 32) × BitVec 32) (Array (BitVec 32))) :=
  if x1.slt (BitVec.ofNat 32 values.size) then
    if x1.toNat < values.size then
      let next1 (a1 : BitVec 32) : Dotnet.Outcome (Dotnet.Step (BitVec 32 × Array (BitVec 32) × BitVec 32) (Array (BitVec 32))) :=
        if x1.toNat < x2.size then .value (.next (x1 + 1#32, x2.setIfInBounds x1.toNat a1, a1))
        else .throws .indexOutOfRange
      let v1 : BitVec 32 := x3 + values.getD x1.toNat 0#32
      if x1.slt width then next1 v1
      else
        let v2 : BitVec 32 := x1 - width
        if v2.toNat < values.size then next1 (v1 - values.getD v2.toNat 0#32)
        else .throws .indexOutOfRange
    else .throws .indexOutOfRange
  else .value (.done x2)

/-- `int[] Loops.MovingSum(int[] values, int width)` -/
def Loops.MovingSum (values : Array (BitVec 32)) (width : BitVec 32) : Dotnet.Outcome (Array (BitVec 32)) :=
  (Compiled.System.ArgumentOutOfRangeException.ThrowIfNegativeOrZero_of_int width).bind fun (_ : Unit) =>
    let v1 : BitVec 32 := BitVec.ofNat 32 values.size
    if v1.slt 0#32 then .throws .overflow
    else
      Dotnet.loop (fun (s : BitVec 32 × Array (BitVec 32) × BitVec 32) =>
         Loops.MovingSum.loop1 values width s.1 s.2.1 s.2.2) (0#32, Array.replicate v1.toNat 0#32, 0#32)

/-- One round of loop 1 in `int[] Loops.Differences(int[] values)` -/
def Loops.Differences.loop1 (values : Array (BitVec 32)) (x1 : BitVec 32) (x2 : Array (BitVec 32)) : Dotnet.Outcome (Dotnet.Step (BitVec 32 × Array (BitVec 32)) (Array (BitVec 32))) :=
  if x1.slt (BitVec.ofNat 32 values.size) then
    if x1.toNat < values.size then
      let v1 : BitVec 32 := x1 - 1#32
      if v1.toNat < values.size then
        if v1.toNat < x2.size then .value (.next (x1 + 1#32, x2.setIfInBounds v1.toNat (values.getD x1.toNat 0#32 - values.getD v1.toNat 0#32)))
        else .throws .indexOutOfRange
      else .throws .indexOutOfRange
    else .throws .indexOutOfRange
  else .value (.done x2)

/-- `int[] Loops.Differences(int[] values)` -/
def Loops.Differences (values : Array (BitVec 32)) : Dotnet.Outcome (Array (BitVec 32)) :=
  let v1 : BitVec 32 := BitVec.ofNat 32 values.size
  if v1 = 0#32 then .value #[]
  else
    let v2 : BitVec 32 := v1 - 1#32
    if v2.slt 0#32 then .throws .overflow
    else
      Dotnet.loop (fun (s : BitVec 32 × Array (BitVec 32)) =>
         Loops.Differences.loop1 values s.1 s.2) (1#32, Array.replicate v2.toNat 0#32)

/-- One round of loop 1 in `long[] Loops.SumsBefore(int[] values)` -/
def Loops.SumsBefore.loop1 (values : Array (BitVec 32)) (x1 : BitVec 32) (x2 : Array (BitVec 64)) : Dotnet.Outcome (Dotnet.Step (BitVec 32 × Array (BitVec 64)) (Array (BitVec 64))) :=
  if x1.slt (BitVec.ofNat 32 values.size) then
    if x1.toNat < x2.size then
      if x1.toNat < values.size then
        let v1 : BitVec 32 := x1 + 1#32
        if v1.toNat < x2.size then .value (.next (v1, x2.setIfInBounds v1.toNat (x2.getD x1.toNat 0#64 + (values.getD x1.toNat 0#32).signExtend 64)))
        else .throws .indexOutOfRange
      else .throws .indexOutOfRange
    else .throws .indexOutOfRange
  else .value (.done x2)

/-- `long[] Loops.SumsBefore(int[] values)` -/
def Loops.SumsBefore (values : Array (BitVec 32)) : Dotnet.Outcome (Array (BitVec 64)) :=
  let v1 : BitVec 32 := BitVec.ofNat 32 values.size + 1#32
  if v1.slt 0#32 then .throws .overflow
  else
    Dotnet.loop (fun (s : BitVec 32 × Array (BitVec 64)) =>
       Loops.SumsBefore.loop1 values s.1 s.2) (0#32, Array.replicate v1.toNat 0#64)

/-- One round of loop 1 in `System.Collections.Generic.List<int> Loops.Records(System.Collections.Generic.List<int> values)` -/
def Loops.Records.loop1 (values : Array (BitVec 32)) (x1 : BitVec 32) (x2 : Array (BitVec 32)) (x3 : BitVec 32) : Dotnet.Outcome (Dotnet.Step (BitVec 32 × Array (BitVec 32) × BitVec 32) (Array (BitVec 32))) :=
  if x1.toNat < values.size then
    let v1 : BitVec 32 := values.getD x1.toNat 0#32
    let v2 : Bool := x3.slt v1
    .value (.next (x1 + 1#32, if v2 then x2.push v1
                              else x2, if v2 then v1
                                       else x3))
  else .value (.done x2)

/-- `System.Collections.Generic.List<int> Loops.Records(System.Collections.Generic.List<int> values)` -/
def Loops.Records (values : Array (BitVec 32)) : Dotnet.Outcome (Array (BitVec 32)) :=
  Dotnet.loop (fun (s : BitVec 32 × Array (BitVec 32) × BitVec 32) =>
     Loops.Records.loop1 values s.1 s.2.1 s.2.2) (0#32, #[], 2147483648#32)

/-- One round of loop 1 in `double[] Loops.Filled(int length, double value)` -/
def Loops.Filled.loop1 (value : Dotnet.Double) (x1 : BitVec 32) (x2 : Array Dotnet.Double) : Dotnet.Outcome (Dotnet.Step (BitVec 32 × Array Dotnet.Double) (Array Dotnet.Double)) :=
  if x1.slt (BitVec.ofNat 32 x2.size) then
    if x1.toNat < x2.size then .value (.next (x1 + 1#32, x2.setIfInBounds x1.toNat value))
    else .throws .indexOutOfRange
  else .value (.done x2)

/-- `double[] Loops.Filled(int length, double value)` -/
def Loops.Filled (length : BitVec 32) (value : Dotnet.Double) : Dotnet.Outcome (Array Dotnet.Double) :=
  if length.slt 0#32 then .throws .overflow
  else
    Dotnet.loop (fun (s : BitVec 32 × Array Dotnet.Double) =>
       Loops.Filled.loop1 value s.1 s.2) (0#32, Array.replicate length.toNat (Dotnet.Double.mk 0#64 /- 0 -/))

/-- One round of loop 1 in `double Loops.Mean(double[] values, int start, int count)` -/
def Loops.Mean.loop1 (start count : BitVec 32) (values : Array Dotnet.Double) (x1 : BitVec 32) (x2 : Dotnet.Double) : Dotnet.Outcome (Dotnet.Step (BitVec 32 × Dotnet.Double) Dotnet.Double) :=
  if x1.slt (start + count) then
    if x1.toNat < values.size then .value (.next (x1 + 1#32, Dotnet.Double.add x2 (values.getD x1.toNat (Dotnet.Double.mk 0#64 /- 0 -/))))
    else .throws .indexOutOfRange
  else .value (.done (Dotnet.Double.div x2 (Dotnet.Double.ofInt64 (count.signExtend 64))))

/-- `double Loops.Mean(double[] values, int start, int count)` -/
def Loops.Mean (values : Array Dotnet.Double) (start count : BitVec 32) : Dotnet.Outcome Dotnet.Double :=
  Dotnet.loop (fun (s : BitVec 32 × Dotnet.Double) =>
     Loops.Mean.loop1 start count values s.1 s.2) (start, Dotnet.Double.mk 0#64 /- 0 -/)

/-- One round of loop 1 in `double[] Loops.Means(double[] values, int width)` -/
def Loops.Means.loop1 (values : Array Dotnet.Double) (width x1 : BitVec 32) (x2 : Array Dotnet.Double) : Dotnet.Outcome (Dotnet.Step (BitVec 32 × Array Dotnet.Double) (Array Dotnet.Double)) :=
  if x1.slt (BitVec.ofNat 32 values.size) then
    (Loops.Mean values ((x1 - width) + 1#32) width).bind fun (r1 : Dotnet.Double) =>
      if x1.toNat < x2.size then .value (.next (x1 + 1#32, x2.setIfInBounds x1.toNat r1))
      else .throws .indexOutOfRange
  else .value (.done x2)

/-- `double[] Loops.Means(double[] values, int width)` -/
def Loops.Means (values : Array Dotnet.Double) (width : BitVec 32) : Dotnet.Outcome (Array Dotnet.Double) :=
  (Loops.Filled (BitVec.ofNat 32 values.size) (Dotnet.Double.mk 18444492273895866368#64 /- NaN -/)).bind fun (r1 : Array Dotnet.Double) =>
    Dotnet.loop (fun (s : BitVec 32 × Array Dotnet.Double) =>
       Loops.Means.loop1 values width s.1 s.2) (width - 1#32, r1)

/-- `double[] Loops.MeansOfMeans(double[] values, int width, int then)` -/
def Loops.MeansOfMeans (values : Array Dotnet.Double) (width «then» : BitVec 32) : Dotnet.Outcome (Array Dotnet.Double) :=
  (Loops.Means values width).bind fun (r1 : Array Dotnet.Double) =>
    Loops.Means r1 «then»

/-- One round of loop 1.1 in `int[] Loops.Gains(int[] values)` -/
def Loops.Gains.loop1.loop1 (x1 : BitVec 32) (x2 : Array (BitVec 32)) (x3 : BitVec 32) : Dotnet.Outcome (Dotnet.Step (BitVec 32 × Array (BitVec 32) × BitVec 32) (Dotnet.Step (BitVec 32 × Array (BitVec 32)) (Array (BitVec 32)))) :=
  if x1.slt (BitVec.ofNat 32 x2.size) then
    if x1.toNat < x2.size then
      let v1 : BitVec 32 := x2.getD x1.toNat 0#32
      let v2 : BitVec 32 :=
        if (0#32).slt v1 then x3 + v1
        else x3
      .value (.next (x1 + 1#32, x2.setIfInBounds x1.toNat v2, v2))
    else .throws .indexOutOfRange
  else .value (.done (.done x2))

/-- One round of loop 1 in `int[] Loops.Gains(int[] values)` -/
def Loops.Gains.loop1 (values : Array (BitVec 32)) (x1 : BitVec 32) (x2 : Array (BitVec 32)) : Dotnet.Outcome (Dotnet.Step (BitVec 32 × Array (BitVec 32)) (Array (BitVec 32))) :=
  if x1.slt (BitVec.ofNat 32 values.size) then
    if x1.toNat < values.size then
      let v1 : BitVec 32 := x1 - 1#32
      if v1.toNat < values.size then
        if x1.toNat < x2.size then .value (.next (x1 + 1#32, x2.setIfInBounds x1.toNat (values.getD x1.toNat 0#32 - values.getD v1.toNat 0#32)))
        else .throws .indexOutOfRange
      else .throws .indexOutOfRange
    else .throws .indexOutOfRange
  else
    Dotnet.loop (fun (s : BitVec 32 × Array (BitVec 32) × BitVec 32) =>
       Loops.Gains.loop1.loop1 s.1 s.2.1 s.2.2) (0#32, x2, 0#32)

/-- `int[] Loops.Gains(int[] values)` -/
def Loops.Gains (values : Array (BitVec 32)) : Dotnet.Outcome (Array (BitVec 32)) :=
  let v1 : BitVec 32 := BitVec.ofNat 32 values.size
  if v1.slt 0#32 then .throws .overflow
  else
    Dotnet.loop (fun (s : BitVec 32 × Array (BitVec 32)) =>
       Loops.Gains.loop1 values s.1 s.2) (1#32, Array.replicate v1.toNat 0#32)

/-- One round of loop 1.1 in `double[] LookAhead.Shares(double[] values)` -/
def LookAhead.Shares.loop1.loop1 (values : Array Dotnet.Double) (x1 : Dotnet.Double) (x2 : BitVec 32) (x3 : Array Dotnet.Double) : Dotnet.Outcome (Dotnet.Step (BitVec 32 × Array Dotnet.Double) (Dotnet.Step (BitVec 32 × Dotnet.Double) (Array Dotnet.Double))) :=
  if x2.slt (BitVec.ofNat 32 values.size) then
    if x2.toNat < values.size then
      if x2.toNat < x3.size then .value (.next (x2 + 1#32, x3.setIfInBounds x2.toNat (Dotnet.Double.div (values.getD x2.toNat (Dotnet.Double.mk 0#64 /- 0 -/)) x1)))
      else .throws .indexOutOfRange
    else .throws .indexOutOfRange
  else .value (.done (.done x3))

/-- One round of loop 1 in `double[] LookAhead.Shares(double[] values)` -/
def LookAhead.Shares.loop1 (values : Array Dotnet.Double) (x1 : BitVec 32) (x2 : Dotnet.Double) : Dotnet.Outcome (Dotnet.Step (BitVec 32 × Dotnet.Double) (Array Dotnet.Double)) :=
  let v1 : BitVec 32 := BitVec.ofNat 32 values.size
  if x1.slt v1 then
    if x1.toNat < values.size then .value (.next (x1 + 1#32, Dotnet.Double.add x2 (values.getD x1.toNat (Dotnet.Double.mk 0#64 /- 0 -/))))
    else .throws .indexOutOfRange
  else if v1.slt 0#32 then .throws .overflow
  else
    Dotnet.loop (fun (s : BitVec 32 × Array Dotnet.Double) =>
       LookAhead.Shares.loop1.loop1 values x2 s.1 s.2) (0#32, Array.replicate v1.toNat (Dotnet.Double.mk 0#64 /- 0 -/))

/-- `double[] LookAhead.Shares(double[] values)` -/
def LookAhead.Shares (values : Array Dotnet.Double) : Dotnet.Outcome (Array Dotnet.Double) :=
  Dotnet.loop (fun (s : BitVec 32 × Dotnet.Double) =>
     LookAhead.Shares.loop1 values s.1 s.2) (0#32, Dotnet.Double.mk 0#64 /- 0 -/)

/-- One round of loop 1 in `int[] LookAhead.WithTheNext(int[] values)` -/
def LookAhead.WithTheNext.loop1 (values : Array (BitVec 32)) (x1 : BitVec 32) (x2 : Array (BitVec 32)) : Dotnet.Outcome (Dotnet.Step (BitVec 32 × Array (BitVec 32)) (Array (BitVec 32))) :=
  let v1 : BitVec 32 := BitVec.ofNat 32 values.size
  if x1.slt v1 then
    let v2 : BitVec 32 := x1 + 1#32
    let next1 (a1 : BitVec 32) : Dotnet.Outcome (Dotnet.Step (BitVec 32 × Array (BitVec 32)) (Array (BitVec 32))) :=
      if x1.toNat < x2.size then .value (.next (v2, x2.setIfInBounds x1.toNat a1))
      else .throws .indexOutOfRange
    let v3 : Bool := decide (x1.toNat < values.size)
    let v4 : BitVec 32 := values.getD x1.toNat 0#32
    if v2.slt v1 then
      if v3 then
        if v2.toNat < values.size then next1 ((v4 + values.getD v2.toNat 0#32).sdiv 2#32)
        else .throws .indexOutOfRange
      else .throws .indexOutOfRange
    else if v3 then next1 v4
    else .throws .indexOutOfRange
  else .value (.done x2)

/-- `int[] LookAhead.WithTheNext(int[] values)` -/
def LookAhead.WithTheNext (values : Array (BitVec 32)) : Dotnet.Outcome (Array (BitVec 32)) :=
  let v1 : BitVec 32 := BitVec.ofNat 32 values.size
  if v1.slt 0#32 then .throws .overflow
  else
    Dotnet.loop (fun (s : BitVec 32 × Array (BitVec 32)) =>
       LookAhead.WithTheNext.loop1 values s.1 s.2) (0#32, Array.replicate v1.toNat 0#32)

/-- One round of loop 1 in `int[] LookAhead.LaidFromTheEnd(int[] values)` -/
def LookAhead.LaidFromTheEnd.loop1 (values : Array (BitVec 32)) (x1 : BitVec 32) (x2 : Array (BitVec 32)) (x3 : BitVec 32) : Dotnet.Outcome (Dotnet.Step (BitVec 32 × Array (BitVec 32) × BitVec 32) (Array (BitVec 32))) :=
  if x1.slt (BitVec.ofNat 32 values.size) then
    if x1.toNat < values.size then
      if x1.toNat < x2.size then
        let v1 : BitVec 32 := x3 + values.getD x1.toNat 0#32
        .value (.next (x1 + 1#32, x2.setIfInBounds x1.toNat v1, v1))
      else .throws .indexOutOfRange
    else .throws .indexOutOfRange
  else .value (.done x2)

/-- `int[] LookAhead.LaidFromTheEnd(int[] values)` -/
def LookAhead.LaidFromTheEnd (values : Array (BitVec 32)) : Dotnet.Outcome (Array (BitVec 32)) :=
  let v1 : BitVec 32 := BitVec.ofNat 32 values.size
  if v1.slt 0#32 then .throws .overflow
  else
    Dotnet.loop (fun (s : BitVec 32 × Array (BitVec 32) × BitVec 32) =>
       LookAhead.LaidFromTheEnd.loop1 values s.1 s.2.1 s.2.2) (v1.srem 4#32, Array.replicate v1.toNat 0#32, 0#32)

/-- One round of loop 1 in `int[] LookAhead.OtherForOneLength(int[] values)` -/
def LookAhead.OtherForOneLength.loop1 (values : Array (BitVec 32)) (x1 : BitVec 32) (x2 : Array (BitVec 32)) : Dotnet.Outcome (Dotnet.Step (BitVec 32 × Array (BitVec 32)) (Array (BitVec 32))) :=
  let v1 : BitVec 32 := BitVec.ofNat 32 values.size
  if x1.slt v1 then
    let next1 (a1 : BitVec 32) : Dotnet.Outcome (Dotnet.Step (BitVec 32 × Array (BitVec 32)) (Array (BitVec 32))) :=
      if x1.toNat < x2.size then .value (.next (x1 + 1#32, x2.setIfInBounds x1.toNat a1))
      else .throws .indexOutOfRange
    let v2 : Bool := decide (x1.toNat < values.size)
    let v3 : BitVec 32 := values.getD x1.toNat 0#32
    if v1 = 7#32 then
      if v2 then next1 (v3 + 1#32)
      else .throws .indexOutOfRange
    else if v2 then next1 v3
    else .throws .indexOutOfRange
  else .value (.done x2)

/-- `int[] LookAhead.OtherForOneLength(int[] values)` -/
def LookAhead.OtherForOneLength (values : Array (BitVec 32)) : Dotnet.Outcome (Array (BitVec 32)) :=
  let v1 : BitVec 32 := BitVec.ofNat 32 values.size
  if v1.slt 0#32 then .throws .overflow
  else
    Dotnet.loop (fun (s : BitVec 32 × Array (BitVec 32)) =>
       LookAhead.OtherForOneLength.loop1 values s.1 s.2) (0#32, Array.replicate v1.toNat 0#32)

/-- One round of loop 1 in `System.Collections.Generic.List<int> LookAhead.OneMore(System.Collections.Generic.List<int> values)` -/
def LookAhead.OneMore.loop1 (values : Array (BitVec 32)) (x1 : BitVec 32) (x2 : Array (BitVec 32)) : Dotnet.Outcome (Dotnet.Step (BitVec 32 × Array (BitVec 32)) (Array (BitVec 32))) :=
  if x1.toNat < values.size then .value (.next (x1 + 1#32, x2.push (values.getD x1.toNat 0#32)))
  else .value (.done (x2.push 4294967295#32))

/-- `System.Collections.Generic.List<int> LookAhead.OneMore(System.Collections.Generic.List<int> values)` -/
def LookAhead.OneMore (values : Array (BitVec 32)) : Dotnet.Outcome (Array (BitVec 32)) :=
  Dotnet.loop (fun (s : BitVec 32 × Array (BitVec 32)) =>
     LookAhead.OneMore.loop1 values s.1 s.2) (0#32, #[])

/-- One round of loop 1 in `int[] LookAhead.LastCorrected(int[] values)` -/
def LookAhead.LastCorrected.loop1 (values : Array (BitVec 32)) (x1 : BitVec 32) (x2 : Array (BitVec 32)) : Dotnet.Outcome (Dotnet.Step (BitVec 32 × Array (BitVec 32)) (Array (BitVec 32))) :=
  if x1.slt (BitVec.ofNat 32 values.size) then
    if x1.toNat < values.size then
      if x1.toNat < x2.size then .value (.next (x1 + 1#32, x2.setIfInBounds x1.toNat (values.getD x1.toNat 0#32)))
      else .throws .indexOutOfRange
    else .throws .indexOutOfRange
  else
    let v1 : BitVec 32 := BitVec.ofNat 32 x2.size
    if v1 = 0#32 then .value (.done x2)
    else
      let v2 : BitVec 32 := v1 - 1#32
      if v2.toNat < x2.size then .value (.done (x2.setIfInBounds v2.toNat 0#32))
      else .throws .indexOutOfRange

/-- `int[] LookAhead.LastCorrected(int[] values)` -/
def LookAhead.LastCorrected (values : Array (BitVec 32)) : Dotnet.Outcome (Array (BitVec 32)) :=
  let v1 : BitVec 32 := BitVec.ofNat 32 values.size
  if v1.slt 0#32 then .throws .overflow
  else
    Dotnet.loop (fun (s : BitVec 32 × Array (BitVec 32)) =>
       LookAhead.LastCorrected.loop1 values s.1 s.2) (0#32, Array.replicate v1.toNat 0#32)

/-! ### None of these looks ahead -/

theorem RunningTotal_of_first_part (values : Array (BitVec 32)) (n : Nat) (small : values.size < 2147483648) :
    (Loops.RunningTotal (values.extract 0 n)).ifReturns fun r => (Loops.RunningTotal values).ifReturns fun q => r.toList <+: q.toList := by side_by_side
theorem Windows_of_first_part (values : Array (BitVec 32)) (width : BitVec 32) (n : Nat) (small : values.size < 2147483648) :
    (Loops.Windows (values.extract 0 n) width).ifReturns fun r => (Loops.Windows values width).ifReturns fun q => r.toList <+: q.toList := by side_by_side
theorem MovingSum_of_first_part (values : Array (BitVec 32)) (width : BitVec 32) (n : Nat) (small : values.size < 2147483648) :
    (Loops.MovingSum (values.extract 0 n) width).ifReturns fun r => (Loops.MovingSum values width).ifReturns fun q => r.toList <+: q.toList := by side_by_side
theorem Differences_of_first_part (values : Array (BitVec 32)) (n : Nat) (small : values.size < 2147483648) :
    (Loops.Differences (values.extract 0 n)).ifReturns fun r => (Loops.Differences values).ifReturns fun q => r.toList <+: q.toList := by side_by_side
theorem SumsBefore_of_first_part (values : Array (BitVec 32)) (n : Nat) (small : values.size < 2147483648) :
    (Loops.SumsBefore (values.extract 0 n)).ifReturns fun r => (Loops.SumsBefore values).ifReturns fun q => r.toList <+: q.toList := by side_by_side
theorem Records_of_first_part (values : Array (BitVec 32)) (n : Nat) (small : values.size < 2147483648) :
    (Loops.Records (values.extract 0 n)).ifReturns fun r => (Loops.Records values).ifReturns fun q => r.toList <+: q.toList := by side_by_side
theorem MeansOfMeans_of_first_part (values : Array Dotnet.Double) (width «then» : BitVec 32) (n : Nat) (small : values.size < 2147483648) :
    (Loops.MeansOfMeans (values.extract 0 n) width «then»).ifReturns fun r => (Loops.MeansOfMeans values width «then»).ifReturns fun q => r.toList <+: q.toList := by side_by_side
theorem Gains_of_first_part (values : Array (BitVec 32)) (n : Nat) (small : values.size < 2147483648) :
    (Loops.Gains (values.extract 0 n)).ifReturns fun r => (Loops.Gains values).ifReturns fun q => r.toList <+: q.toList := by side_by_side

/-! ### All of these do. The first one does not, to show that the others fail for no other reason -/

example : True := by
  have : ∀ (values : Array (BitVec 32)) (n : Nat) (small : values.size < 2147483648),
      (Loops.RunningTotal (values.extract 0 n)).ifReturns fun r => (Loops.RunningTotal values).ifReturns fun q => r.toList <+: q.toList := by intros; side_by_side
  trivial
example : True := by
  fail_if_success
    have : ∀ (values : Array Dotnet.Double) (n : Nat) (small : values.size < 2147483648),
        (LookAhead.Shares (values.extract 0 n)).ifReturns fun r => (LookAhead.Shares values).ifReturns fun q => r.toList <+: q.toList := by intros; side_by_side
  trivial
example : True := by
  fail_if_success
    have : ∀ (values : Array (BitVec 32)) (n : Nat) (small : values.size < 2147483648),
        (LookAhead.WithTheNext (values.extract 0 n)).ifReturns fun r => (LookAhead.WithTheNext values).ifReturns fun q => r.toList <+: q.toList := by intros; side_by_side
  trivial
example : True := by
  fail_if_success
    have : ∀ (values : Array (BitVec 32)) (n : Nat) (small : values.size < 2147483648),
        (LookAhead.LaidFromTheEnd (values.extract 0 n)).ifReturns fun r => (LookAhead.LaidFromTheEnd values).ifReturns fun q => r.toList <+: q.toList := by intros; side_by_side
  trivial
example : True := by
  fail_if_success
    have : ∀ (values : Array (BitVec 32)) (n : Nat) (small : values.size < 2147483648),
        (LookAhead.OtherForOneLength (values.extract 0 n)).ifReturns fun r => (LookAhead.OtherForOneLength values).ifReturns fun q => r.toList <+: q.toList := by intros; side_by_side
  trivial
example : True := by
  fail_if_success
    have : ∀ (values : Array (BitVec 32)) (n : Nat) (small : values.size < 2147483648),
        (LookAhead.OneMore (values.extract 0 n)).ifReturns fun r => (LookAhead.OneMore values).ifReturns fun q => r.toList <+: q.toList := by intros; side_by_side
  trivial
example : True := by
  fail_if_success
    have : ∀ (values : Array (BitVec 32)) (n : Nat) (small : values.size < 2147483648),
        (LookAhead.LastCorrected (values.extract 0 n)).ifReturns fun r => (LookAhead.LastCorrected values).ifReturns fun q => r.toList <+: q.toList := by intros; side_by_side
  trivial

open Lean in
/-- Fails when a proof rests on more than Lean's own three axioms. -/
elab "#only_usual_axioms " names:ident* : command => do
  for name in names do
    let axioms ← Lean.Elab.Command.liftCoreM (Lean.collectAxioms (`Compiled ++ name.getId))
    unless axioms.all (· ∈ [``propext, ``Quot.sound, ``Classical.choice]) do throwError "{name} rests on {axioms}"
#only_usual_axioms RunningTotal_of_first_part Windows_of_first_part MovingSum_of_first_part Differences_of_first_part SumsBefore_of_first_part Records_of_first_part MeansOfMeans_of_first_part Gains_of_first_part
end Compiled

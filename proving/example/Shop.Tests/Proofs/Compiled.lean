-- Written by diesis from compiled code. Changes by hand do not last: a test compares this file with the code.
-- of Shop.Bits
-- of Shop.Pricing
-- of Shop.Numbers
-- of Shop.Stock
-- of Shop.Lists
-- of Shop.Basket
-- of Shop.Till
import Dotnet

/-- `class Shop.Stock` -/
structure Compiled.Shop.Stock where
  Capacity : BitVec 32
  Count : BitVec 32

/-- `class Shop.Basket` -/
structure Compiled.Shop.Basket where
  _prices : Array (BitVec 32)
  _count : BitVec 32
  _total : BitVec 64

/-- `class Shop.Line` -/
structure Compiled.Shop.Line where
  Count : BitVec 32
  Price : Dotnet.Decimal

/-- `class Shop.Till` -/
structure Compiled.Shop.Till where
  _lines : Array Compiled.Shop.Line
  _total : Dotnet.Decimal

/-- `int Shop.Bits.Midpoint(int a, int b)` -/
def Compiled.Shop.Bits.Midpoint (a b : BitVec 32) : Dotnet.Outcome (BitVec 32) :=
  .value (((a.signExtend 64 + b.signExtend 64).sshiftRight' 1#32).setWidth 32)

/-- `uint Shop.Bits.AlignUp(uint size)` -/
def Compiled.Shop.Bits.AlignUp (size : BitVec 32) : Dotnet.Outcome (BitVec 32) :=
  .value ((size + 7#32) &&& 4294967288#32)

/-- `uint Shop.Bits.AlignUpSimple(uint size)` -/
def Compiled.Shop.Bits.AlignUpSimple (size : BitVec 32) : Dotnet.Outcome (BitVec 32) :=
  .value (((size + 7#32) / 8#32) * 8#32)

/-- `uint Shop.Bits.RotateLeft(uint x, int by)` -/
def Compiled.Shop.Bits.RotateLeft (x «by» : BitVec 32) : Dotnet.Outcome (BitVec 32) :=
  .value ((x <<< («by» &&& 31#32)) ||| (x >>> ((32#32 - «by») &&& 31#32)))

/-- `uint Shop.Bits.RotateRight(uint x, int by)` -/
def Compiled.Shop.Bits.RotateRight (x «by» : BitVec 32) : Dotnet.Outcome (BitVec 32) :=
  .value ((x >>> («by» &&& 31#32)) ||| (x <<< ((32#32 - «by») &&& 31#32)))

/-- `uint Shop.Bits.Pack(ushort high, ushort low)` -/
def Compiled.Shop.Bits.Pack (high low : BitVec 16) : Dotnet.Outcome (BitVec 32) :=
  .value ((high.setWidth 32 <<< 16#32) ||| low.setWidth 32)

/-- `ushort Shop.Bits.High(uint packed)` -/
def Compiled.Shop.Bits.High (packed : BitVec 32) : Dotnet.Outcome (BitVec 16) :=
  .value ((packed >>> 16#32).setWidth 16)

/-- `ushort Shop.Bits.Low(uint packed)` -/
def Compiled.Shop.Bits.Low (packed : BitVec 32) : Dotnet.Outcome (BitVec 16) :=
  .value (packed.setWidth 16)

/-- `int Shop.Pricing.Clamp(int price, int lowest, int highest)` -/
def Compiled.Shop.Pricing.Clamp (price lowest highest : BitVec 32) : Dotnet.Outcome (BitVec 32) :=
  if highest.slt lowest then .throws .argument
  else
    .value (if price.slt lowest then lowest
            else if highest.slt price then highest
            else price)

/-- `bool System.Int32.IsNegative(int value)` -/
def Compiled.System.Int32.IsNegative (value : BitVec 32) : Dotnet.Outcome Bool :=
  .value (value.slt 0#32)

/-- `void System.ArgumentOutOfRangeException.ThrowNegative(int value, string paramName)` -/
def Compiled.System.ArgumentOutOfRangeException.ThrowNegative_of_int (_value : BitVec 32) : Dotnet.Outcome Unit :=
  .throws .argumentOutOfRange

/-- `void System.ArgumentOutOfRangeException.ThrowIfNegative(int value, string paramName)` -/
def Compiled.System.ArgumentOutOfRangeException.ThrowIfNegative_of_int (value : BitVec 32) : Dotnet.Outcome Unit :=
  (Compiled.System.Int32.IsNegative value).bind fun (r1 : Bool) =>
    if r1 then Compiled.System.ArgumentOutOfRangeException.ThrowNegative_of_int value
    else .value ()

/-- `int Shop.Pricing.Discounted(int price, int percent)` -/
def Compiled.Shop.Pricing.Discounted (price percent : BitVec 32) : Dotnet.Outcome (BitVec 32) :=
  (Compiled.System.ArgumentOutOfRangeException.ThrowIfNegative_of_int price).bind fun (_ : Unit) =>
    if percent.slt 0#32 || (100#32).slt percent then .throws .argumentOutOfRange
    else
      let v1 : BitVec 64 := price.signExtend 64
      .value ((v1 - (v1 * percent.signExtend 64).sdiv 100#64).setWidth 32)

/-- `bool Shop.Pricing.IsLeapYear(int year)` -/
def Compiled.Shop.Pricing.IsLeapYear (year : BitVec 32) : Dotnet.Outcome Bool :=
  .value (decide ((year &&& (if year.srem 25#32 = 0#32 then 15#32
                             else 3#32)) = 0#32))

/-- `bool Shop.Pricing.IsLeapYearSimple(int year)` -/
def Compiled.Shop.Pricing.IsLeapYearSimple (year : BitVec 32) : Dotnet.Outcome Bool :=
  .value (decide (year.srem 4#32 = 0#32) && (!(decide (year.srem 100#32 = 0#32) && (!(decide (year.srem 400#32 = 0#32))))))

/-- One round of loop 1 in `uint Shop.Numbers.Gcd(uint a, uint b)` -/
def Compiled.Shop.Numbers.Gcd.loop1 (b a : BitVec 32) : Dotnet.Outcome (Dotnet.Step (BitVec 32 × BitVec 32) (BitVec 32)) :=
  if b = 0#32 then .value (.done a)
  else .value (.next (a % b, b))

/-- `uint Shop.Numbers.Gcd(uint a, uint b)` -/
def Compiled.Shop.Numbers.Gcd (a b : BitVec 32) : Dotnet.Outcome (BitVec 32) :=
  Dotnet.loop (fun (s : BitVec 32 × BitVec 32) =>
     Compiled.Shop.Numbers.Gcd.loop1 s.1 s.2) (b, a)

/-- One round of loop 1 in `uint Shop.Numbers.Power(uint x, uint exponent)` -/
def Compiled.Shop.Numbers.Power.loop1 (exponent x1 x : BitVec 32) : Dotnet.Outcome (Dotnet.Step (BitVec 32 × BitVec 32 × BitVec 32) (BitVec 32)) :=
  if exponent = 0#32 then .value (.done x1)
  else
    .value (.next (exponent >>> 1#32, if (exponent &&& 1#32) = 0#32 then x1
                                      else x1 * x, x * x))

/-- `uint Shop.Numbers.Power(uint x, uint exponent)` -/
def Compiled.Shop.Numbers.Power (x exponent : BitVec 32) : Dotnet.Outcome (BitVec 32) :=
  Dotnet.loop (fun (s : BitVec 32 × BitVec 32 × BitVec 32) =>
     Compiled.Shop.Numbers.Power.loop1 s.1 s.2.1 s.2.2) (exponent, 1#32, x)

/-- One round of loop 1 in `uint Shop.Numbers.PowerSimple(uint x, uint exponent)` -/
def Compiled.Shop.Numbers.PowerSimple.loop1 (exponent x x1 x2 : BitVec 32) : Dotnet.Outcome (Dotnet.Step (BitVec 32 × BitVec 32) (BitVec 32)) :=
  if x1.ult exponent then .value (.next (x1 + 1#32, x2 * x))
  else .value (.done x2)

/-- `uint Shop.Numbers.PowerSimple(uint x, uint exponent)` -/
def Compiled.Shop.Numbers.PowerSimple (x exponent : BitVec 32) : Dotnet.Outcome (BitVec 32) :=
  Dotnet.loop (fun (s : BitVec 32 × BitVec 32) =>
     Compiled.Shop.Numbers.PowerSimple.loop1 exponent x s.1 s.2) (0#32, 1#32)

/-- One round of loop 1 in `uint Shop.Numbers.SquareRoot(uint n)` -/
def Compiled.Shop.Numbers.SquareRoot.loop1 (n x1 x2 : BitVec 32) : Dotnet.Outcome (Dotnet.Step (BitVec 32 × BitVec 32) (BitVec 32)) :=
  if (1#32).ult (x1 - x2) then
    let v1 : BitVec 32 := (x2 + x1) / 2#32
    let v2 : BitVec 64 := v1.setWidth 64
    let v3 : Bool := (n.setWidth 64).ult (v2 * v2)
    .value (.next (if v3 then v1
                   else x1, if v3 then x2
                            else v1))
  else .value (.done x2)

/-- `uint Shop.Numbers.SquareRoot(uint n)` -/
def Compiled.Shop.Numbers.SquareRoot (n : BitVec 32) : Dotnet.Outcome (BitVec 32) :=
  Dotnet.loop (fun (s : BitVec 32 × BitVec 32) =>
     Compiled.Shop.Numbers.SquareRoot.loop1 n s.1 s.2) (65536#32, 0#32)

/-- `new Shop.Stock(int capacity)` -/
def Compiled.Shop.Stock.new (capacity : BitVec 32) : Dotnet.Outcome Compiled.Shop.Stock :=
  (Compiled.System.ArgumentOutOfRangeException.ThrowIfNegative_of_int capacity).bind fun (_ : Unit) =>
    .value { Capacity := capacity, Count := 0#32 }

/-- `bool Shop.Stock.Put(int amount)` -/
def Compiled.Shop.Stock.Put (self : Compiled.Shop.Stock) (amount : BitVec 32) : Dotnet.Outcome (Bool × Compiled.Shop.Stock) :=
  let v1 : Bool := amount.slt 0#32 || (self.Capacity - self.Count).slt amount
  .value (!v1, { self with
    Count := if v1 then self.Count
             else self.Count + amount })

/-- `int System.Math.Min(int val1, int val2)` -/
def Compiled.System.Math.Min_int_int (val1 val2 : BitVec 32) : Dotnet.Outcome (BitVec 32) :=
  .value (if val2.slt val1 then val2
          else val1)

/-- `int Shop.Stock.Take(int amount)` -/
def Compiled.Shop.Stock.Take (self : Compiled.Shop.Stock) (amount : BitVec 32) : Dotnet.Outcome (BitVec 32 × Compiled.Shop.Stock) :=
  (Compiled.System.ArgumentOutOfRangeException.ThrowIfNegative_of_int amount).bind fun (_ : Unit) =>
    (Compiled.System.Math.Min_int_int amount self.Count).bind fun (r1 : BitVec 32) =>
      .value (r1, { self with Count := self.Count - r1 })

/-- One round of loop 1 in `long Shop.Lists.Sum(int[] numbers)` -/
def Compiled.Shop.Lists.Sum.loop1 (numbers : Array (BitVec 32)) (x1 : BitVec 32) (x2 : BitVec 64) : Dotnet.Outcome (Dotnet.Step (BitVec 32 × BitVec 64) (BitVec 64)) :=
  if x1.slt (BitVec.ofNat 32 numbers.size) then
    if x1.toNat < numbers.size then .value (.next (x1 + 1#32, x2 + (numbers.getD x1.toNat 0#32).signExtend 64))
    else .throws .indexOutOfRange
  else .value (.done x2)

/-- `long Shop.Lists.Sum(int[] numbers)` -/
def Compiled.Shop.Lists.Sum (numbers : Array (BitVec 32)) : Dotnet.Outcome (BitVec 64) :=
  Dotnet.loop (fun (s : BitVec 32 × BitVec 64) =>
     Compiled.Shop.Lists.Sum.loop1 numbers s.1 s.2) (0#32, 0#64)

/-- One round of loop 1 in `bool Shop.Lists.Has(int[] sorted, int number)` -/
def Compiled.Shop.Lists.Has.loop1 (sorted : Array (BitVec 32)) (number x1 x2 : BitVec 32) : Dotnet.Outcome (Dotnet.Step (BitVec 32 × BitVec 32) Bool) :=
  if x1.slt x2 then
    let v1 : BitVec 32 := x1 + (x2 - x1).sdiv 2#32
    if v1.toNat < sorted.size then
      let v2 : BitVec 32 := sorted.getD v1.toNat 0#32
      if v2 = number then .value (.done true)
      else
        let v3 : Bool := v2.slt number
        .value (.next (if v3 then v1 + 1#32
                       else x1, if v3 then x2
                                else v1))
    else .throws .indexOutOfRange
  else .value (.done false)

/-- `bool Shop.Lists.Has(int[] sorted, int number)` -/
def Compiled.Shop.Lists.Has (sorted : Array (BitVec 32)) (number : BitVec 32) : Dotnet.Outcome Bool :=
  Dotnet.loop (fun (s : BitVec 32 × BitVec 32) =>
     Compiled.Shop.Lists.Has.loop1 sorted number s.1 s.2) (0#32, BitVec.ofNat 32 sorted.size)

/-- `int Shop.Basket.get_Count()` -/
def Compiled.Shop.Basket.get_Count (self : Compiled.Shop.Basket) : Dotnet.Outcome (BitVec 32) :=
  .value self._count

/-- `long Shop.Basket.get_Total()` -/
def Compiled.Shop.Basket.get_Total (self : Compiled.Shop.Basket) : Dotnet.Outcome (BitVec 64) :=
  .value self._total

/-- One round of loop 1 in `void Shop.Basket.Add(int price)` -/
def Compiled.Shop.Basket.Add.loop1 (_count : BitVec 32) (_prices : Array (BitVec 32)) (price : BitVec 32) (_total : BitVec 64) (x1 : BitVec 32) (x2 : Array (BitVec 32)) : Dotnet.Outcome (Dotnet.Step (BitVec 32 × Array (BitVec 32)) Compiled.Shop.Basket) :=
  if x1.slt _count then
    if x1.toNat < _prices.size then
      if x1.toNat < x2.size then .value (.next (x1 + 1#32, x2.setIfInBounds x1.toNat (_prices.getD x1.toNat 0#32)))
      else .throws .indexOutOfRange
    else .throws .indexOutOfRange
  else if _count.toNat < x2.size then
    .value (.done {
       _prices := x2.setIfInBounds _count.toNat price,
       _count := _count + 1#32,
       _total := _total + price.signExtend 64 })
  else .throws .indexOutOfRange

/-- `void Shop.Basket.Add(int price)` -/
def Compiled.Shop.Basket.Add (self : Compiled.Shop.Basket) (price : BitVec 32) : Dotnet.Outcome Compiled.Shop.Basket :=
  if self._count = BitVec.ofNat 32 self._prices.size then
    let v1 : BitVec 32 := self._count * 2#32
    if v1.slt 0#32 then .throws .overflow
    else
      Dotnet.loop (fun (s : BitVec 32 × Array (BitVec 32)) =>
         Compiled.Shop.Basket.Add.loop1 self._count self._prices price self._total s.1 s.2) (0#32, Array.replicate v1.toNat 0#32)
  else if self._count.toNat < self._prices.size then
    .value {
      _prices := self._prices.setIfInBounds self._count.toNat price,
      _count := self._count + 1#32,
      _total := self._total + price.signExtend 64 }
  else .throws .indexOutOfRange

/-- One round of loop 1 in `long Shop.Basket.TotalAfresh()` -/
def Compiled.Shop.Basket.TotalAfresh.loop1 (_count : BitVec 32) (_prices : Array (BitVec 32)) (x1 : BitVec 32) (x2 : BitVec 64) : Dotnet.Outcome (Dotnet.Step (BitVec 32 × BitVec 64) (BitVec 64)) :=
  if x1.slt _count then
    if x1.toNat < _prices.size then .value (.next (x1 + 1#32, x2 + (_prices.getD x1.toNat 0#32).signExtend 64))
    else .throws .indexOutOfRange
  else .value (.done x2)

/-- `long Shop.Basket.TotalAfresh()` -/
def Compiled.Shop.Basket.TotalAfresh (self : Compiled.Shop.Basket) : Dotnet.Outcome (BitVec 64) :=
  Dotnet.loop (fun (s : BitVec 32 × BitVec 64) =>
     Compiled.Shop.Basket.TotalAfresh.loop1 self._count self._prices s.1 s.2) (0#32, 0#64)

/-- `new Shop.Basket()` -/
def Compiled.Shop.Basket.new : Dotnet.Outcome Compiled.Shop.Basket :=
  .value { _prices := Array.replicate (4#32).toNat 0#32, _count := 0#32, _total := 0#64 }

/-- `System.Decimal Shop.Till.get_Total()` -/
def Compiled.Shop.Till.get_Total (self : Compiled.Shop.Till) : Dotnet.Outcome Dotnet.Decimal :=
  .value self._total

/-- `void Shop.Till.Add(Shop.Line line)` -/
def Compiled.Shop.Till.Add (self : Compiled.Shop.Till) (line : Compiled.Shop.Line) : Dotnet.Outcome Compiled.Shop.Till :=
  (Dotnet.Decimal.mul (Dotnet.Decimal.ofInt64 (line.Count.signExtend 64)) line.Price).bind fun (r1 : Dotnet.Decimal) =>
    (Dotnet.Decimal.add self._total r1).bind fun (r2 : Dotnet.Decimal) =>
      .value { _lines := self._lines.push line, _total := r2 }

/-- One round of loop 1 in `System.Decimal Shop.Till.TotalAfresh()` -/
def Compiled.Shop.Till.TotalAfresh.loop1 (_lines : Array Compiled.Shop.Line) (x1 : BitVec 32) (x2 : Dotnet.Decimal) : Dotnet.Outcome (Dotnet.Step (BitVec 32 × Dotnet.Decimal) Dotnet.Decimal) :=
  if x1.toNat < _lines.size then
    let v1 : Compiled.Shop.Line := _lines.getD x1.toNat { Count := 0#32, Price := Dotnet.Decimal.of 0 0 }
    (Dotnet.Decimal.mul (Dotnet.Decimal.ofInt64 (v1.Count.signExtend 64)) v1.Price).bind fun (r1 : Dotnet.Decimal) =>
      (Dotnet.Decimal.add x2 r1).bind fun (r2 : Dotnet.Decimal) =>
        .value (.next (x1 + 1#32, r2))
  else .value (.done x2)

/-- `System.Decimal Shop.Till.TotalAfresh()` -/
def Compiled.Shop.Till.TotalAfresh (self : Compiled.Shop.Till) : Dotnet.Outcome Dotnet.Decimal :=
  Dotnet.loop (fun (s : BitVec 32 × Dotnet.Decimal) =>
     Compiled.Shop.Till.TotalAfresh.loop1 self._lines s.1 s.2) (0#32, Dotnet.Decimal.of 0 0)

/-- `new Shop.Till()` -/
def Compiled.Shop.Till.new : Dotnet.Outcome Compiled.Shop.Till :=
  .value { _lines := #[], _total := Dotnet.Decimal.of 0 0 }

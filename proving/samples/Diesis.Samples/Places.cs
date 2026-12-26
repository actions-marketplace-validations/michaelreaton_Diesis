// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;

namespace Diesis.Samples;

/// <summary>A struct whose methods change it.</summary>
internal struct Money
{
    public int Amount;
    public Kind Kind;
    private byte _uses;

    public Money(int amount, Kind kind) { Amount = amount; Kind = kind; _uses = 1; }
    public Money(int amount) : this(amount, Kind.Large) { _uses += 2; }
    public readonly int Uses => _uses;
    public readonly int Twice() => checked(Amount * 2);
    public void Add(int x) { Amount += x; _uses++; }
    public void Clear() => this = default;
    public void Take(Money other) { this = other; Amount--; }
    public Money With(int amount) { Money copy = this; copy.Amount = amount; Add(1); return copy; }
}

/// <summary>A struct with another one inside, twice.</summary>
internal struct Pair
{
    public Money First;
    public Money Second;
    public bool Swapped;

    public void Swap() { (First, Second) = (Second, First); Swapped = !Swapped; }
    public void AddToBoth(int x) { First.Add(x); Second.Add(-x); }
    public readonly long Total() => (long)First.Amount + Second.Amount;
}

internal readonly struct Range(short low, short high)
{
    public short Low { get; } = low;
    public short High { get; } = high;
    public bool Has(int x) => x >= Low && x <= High;
    public int Length => High - Low;
    public Range Shift(short by) => new((short)(Low + by), (short)(High + by));
}

/// <summary>Values that are set once.</summary>
internal readonly record struct Point
{
    public int Across { get; init; }
    public int Down { get; init; }

    public Point Mirrored() => this with { Across = -Across };
}

/// <summary>An object with a state, a rule about it, and a field of which no model speaks.</summary>
internal sealed class Register
{
    private int _total;
    private int _count;
    private bool _open;
    private char _last;
    private ulong _seen;
    private Money _tip;
    public object? Owner;

    public Register(int limit) { Limit = limit; _open = true; }
    public Register(int limit, int start) : this(limit) { _total = start; }

    public int Limit { get; set; } = 10;
    public int Total => _total;
    public bool IsOpen => _open;

    public bool Add(int price)
    {
        if (!_open || price < 0) return false;
        _count++;
        if (checked(_total + price) > Limit) throw new InvalidOperationException("too much");
        _total += price;
        return true;
    }
    public int Average() => _count == 0 ? 0 : _total / _count;
    public void Close() { _open = false; _last = 'z'; }
    public void Reset(int limit) { Limit = limit; if (limit == 0) return; Close(); _total = Limit; }
    public void Mark(ulong bits) { _seen |= bits; _last++; }
    public bool Saw(int bit) => (_seen >> bit & 1) != 0;
    public void Fill(int price, int times) { for (int i = 0; i < times % 8; i++) Add(price); }
    public void Drain() { while (_count > 0) { _count -= 100000000; _total = _count; } }
    public void Tip(int x) { _tip.Add(x); Bump(ref _count); }
    public Money Tips() { Money tip = _tip; tip.Amount++; return tip; }
    public int Same() { int before = _count; Mark(0); return before == _count ? 1 : 0; }
    public void KeepAll() { int limit = Limit; Limit = 3; Limit = limit; }
    private static void Bump(ref int x) => x++;
}

/// <summary>An object that others may derive from. A model of it speaks about its own fields.</summary>
internal class Counter
{
    public int Count;

    public int Next() => ++Count;
    public virtual int Peek() => Count;
}

/// <summary>Methods that are given places, or make structs.</summary>
internal static class Places
{
    public static bool Half(int x, out int half) { half = x / 2; return (x & 1) == 0; }
    public static int UseHalf(int x) => Half(x, out int half) ? half : -half;
    public static void HalfOrThrow(int x, out int half) { if (x < 0) throw new ArgumentException("negative"); half = 0; if (x > 3) half = x / 2; }
    public static void Bump(ref int x) => x++;
    public static int BumpTwice(int x) { Bump(ref x); Bump(ref x); return x; }
    public static void BumpByte(ref byte x) => x += 200;
    public static void Turn(ref bool x) => x = !x;
    public static void Longer(ref long x, int by) { ref long same = ref x; same += by; same *= 2; }
    public static void NotWritten(ref int x) { if (x > int.MaxValue - 1 + 1 - 1 && x < 0) x = 5; }
    public static int Sum(ref int x, int y) { x = y; return x + y; }
    public static Money Make(int x) { var made = new Money(x, Kind.Huge); made.Add(4); return made; }
    public static Money MakeByName(int x) => new() { Amount = x, Kind = Kind.Large };
    public static Money MakeShort(int x) => new(x);
    public static int Copies(Money m) { Money copy = m; copy.Add(1); return m.Amount - copy.Amount; }
    public static int ByValue(Money m) { Spend(m); return m.Amount; }
    public static void Spend(Money m) => m.Amount = 0;
    public static int ByIn(in Money m) => m.Amount + m.Uses;
    public static void ByRef(ref Money m, int x) { m.Add(x); if (m.Amount == 3) m = default; }
    public static void Raise(ref Money m) => Bump(ref m.Amount);
    public static Money Pick(bool first, Money a, Money b) => first ? a : b;
    public static Money Later(int x, Money a) { Money m = a; if (x > 0) { m.Amount = x; } else if (x < -5) { m = new Money(x); } return m; }
    public static int InLoop(Money m, int n) { n &= 7; while (n > 0) { m.Add(n); n--; } return m.Amount; }
    public static void LoopOnPlace(ref Money m, int n) { for (int i = 0; i < (n & 7); i++) { m.Amount ^= i; if (m.Amount == 5) return; } }
    public static long Nested(Pair p, int x) { p.AddToBoth(x); p.Swap(); p.First.Amount++; return p.Total(); }
    public static Pair NestedPlace(Pair p) { ref Money second = ref p.Second; second.Amount = 7; second.Kind = p.First.Kind; return p; }
    public static bool InRange(short low, short high, int x) => new Range(low, high).Shift(1).Has(x);
    public static int RangeLength(Range r) => r.Length;
    public static void Out(int x, out Money m) { m = default; m.Amount = x; }
    public static int UseOut(int x) { Out(x, out Money m); return m.Amount; }
    public static Kind KindOf(Money m) => m.Kind;
    public static int Corner(int x) => new Point { Across = x, Down = 3 }.Mirrored().Across;
}

/// <summary>Gives a reference to its own hidden field. In the code of a generic class such a field has another kind of name.</summary>
internal sealed class Locker<T> where T : struct
{
    private T _inside;
    public T Inside => _inside;
    public ref T Open() => ref _inside;
}

internal static class RefusedLockers
{
    public static int MayBeInside(Locker<int> locker, ref int other) { other = 1; return locker.Inside; }
}

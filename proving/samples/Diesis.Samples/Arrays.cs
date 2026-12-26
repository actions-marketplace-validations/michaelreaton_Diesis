// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;

namespace Diesis.Samples;

/// <summary>Methods that read, write and make arrays.</summary>
internal static class Arrays
{
    public static int Get(int[] a, int i) => a[i];
    public static long GetLong(long[] a, int i) => a[i];
    public static int GetSmall(sbyte[] a, int i) => a[i];
    public static int GetByte(byte[] a, int i) => a[i];
    public static uint GetUnsigned(uint[] a, uint i) => a[(int)i];
    public static char GetLetter(char[] a) => a[^1];
    public static bool GetTruth(bool[] a, int i) => a[i];
    public static Kind GetKind(Kind[] a, int i) => a[i];
    public static short GetShort(short[] a, int i) => (short)(a[i] + a[0]);
    public static int Length(ushort[] a) => a.Length;
    public static bool IsEmpty(int[] a) => a.Length == 0;
    public static void Set(byte[] a, int i, byte x) => a[i] = x;
    public static void SetNarrow(sbyte[] a, int i, int x) => a[i] = (sbyte)x;
    public static void SetTruth(bool[] a, int i, int x) => a[i] = x > 3;
    public static void SetTwice(long[] a, int i, long x) { a[i] = x; a[0] = a[i] + 1; }
    public static void Swap(int[] a, int i, int j) => (a[i], a[j]) = (a[j], a[i]);
    public static int Bump(int[] a, int i) => a[i]++;
    public static int Order(int[] a, int i, int j) { a[i] = 5; a[j] = 7; return a[i]; }
    public static int ByReference(int[] a, int i) { ref int x = ref a[i]; x += 5; return a[0]; }
    public static void Raise(short[] a, int i) => Raise(ref a[i]);
    public static int Sum(int[] a) { int s = 0; for (int i = 0; i < a.Length; i++) s += a[i]; return s; }
    public static int SumOfEach(int[] a) { int s = 0; foreach (int x in a) s += x; return s; }
    public static int SumBackwards(int[] a) { int s = 0; for (int i = a.Length - 1; i >= 0; i--) s = s * 3 + a[i]; return s; }
    public static int IndexOf(long[] a, long x) { for (int i = 0; i < a.Length; i++) if (a[i] == x) return i; return -1; }
    public static bool Same(int[] a, int[] b)
    {
        if (a.Length != b.Length) return false;
        for (int i = 0; i < a.Length; i++) if (a[i] != b[i]) return false;
        return true;
    }
    public static int TooFar(int[] a) { int s = 0; for (int i = 0; i <= a.Length; i++) s += a[i]; return s; }
    public static void Reverse(int[] a) { for (int i = 0, j = a.Length - 1; i < j; i++, j--) Swap(a, i, j); }
    public static void Sort(int[] a)
    {
        for (int i = 1; i < a.Length; i++)
            for (int j = i; j > 0 && a[j] < a[j - 1]; j--) Swap(a, j, j - 1);
    }
    public static void Fill(int[] a, int x) { ArgumentNullException.ThrowIfNull(a); for (int i = 0; i < a.Length; i++) a[i] = x; }
    public static int[] Copy(int[] a) { int[] made = new int[a.Length]; for (int i = 0; i < a.Length; i++) made[i] = a[i]; return made; }
    public static int[] Prefixes(int[] a) { int[] made = new int[a.Length + 1]; for (int i = 0; i < a.Length; i++) made[i + 1] = made[i] + a[i]; return made; }
    public static byte[] Make(int size, byte x) { if (size > 9) size = 9; byte[] made = new byte[size]; if (size > 2) made[2] = x; return made; }
    public static int[] Two(int x, int y) => [x, y];
    public static bool[] Flags(bool x) => [x, !x, x];
    public static int OfMade(int x) { int[] made = Two(x, 3); made[1] += made[0]; return made[1]; }
    public static int TwoOfThem(int x) { int[] a = new int[2], b = new int[2]; a[0] = x; b[0] = 9; return a[0] - b[0]; }
    public static int SameOne(int x) { int[] a = new int[2]; int[] b = a; b[0] = x; return a[0]; }
    public static int WhenNull(int[] a) => a == null ? 1 : a.Length;
    public static int OrNothing(int[]? a) => a?.Length ?? 0;
    public static int Money(Money[] a, int i) { a[i].Amount += 2; a[i].Kind = Kind.Large; return a[0].Amount; }
    public static Money Whole(Money[] a, int i) { Money m = a[i]; a[i] = default; m.Amount++; return m; }
    public static void AddTo(Money[] a, int x) { for (int i = 0; i < a.Length; i++) a[i].Add(x); }
    public static bool Contains(int[] sorted, int x)
    {
        int low = 0, high = sorted.Length - 1;
        while (low <= high)
        {
            int middle = low + ((high - low) >> 1);
            if (sorted[middle] == x) return true;
            if (sorted[middle] < x) low = middle + 1;
            else high = middle - 1;
        }
        return false;
    }

    private static void Raise(ref short x) => x += 300;
}

/// <summary>An object that keeps numbers in an array, which grows.</summary>
internal sealed class Basket
{
    private int[] _prices;
    private int _used;
    private long _total;

    public Basket(int most) { _prices = new int[most & 7]; }
    public Basket() : this(4) { }

    public long Total => _total;
    public int Count => _used;

    public void Add(int price)
    {
        if (_used == _prices.Length)
        {
            int[] more = new int[(_used * 2) + 1];
            for (int i = 0; i < _used; i++) more[i] = _prices[i];
            _prices = more;
        }
        _prices[_used++] = price;
        _total += price;
    }
    public long Afresh() { long total = 0; for (int i = 0; i < _used; i++) total += _prices[i]; return total; }
    public void Clear() { _prices = new int[1]; _used = 0; _total = 0; }
    public int Old() { int[] old = _prices; _prices = new int[3]; old[0]++; _prices[1] = 7; return old[0]; }
    public int Largest() { int[] prices = _prices; int most = 0; foreach (int x in prices) if (x > most) most = x; return most; }
    public static int OfThree(int a, int b) { var basket = new Basket(0); basket.Add(a); basket.Add(b); basket.Add(1); return (int)basket.Afresh(); }
}

/// <summary>Objects that are given to methods, made by them, and fields of others.</summary>
internal sealed class Holder
{
    public Counter Inner = new();
    public Range Shape;

    public int Next() => Inner.Next() + Inner.Count;
    public void Renew() { Counter old = Inner; Inner = new Counter { Count = 3 }; old.Next(); }
    public static int CountOf(Counter counter) => counter.Count;
    public static void Bump(Counter counter, int by) { counter.Count += by; counter.Next(); }
    public static int Twice(Counter counter) { Counter same = counter; same.Next(); return counter.Next(); }
    public static Counter Make(int x) => new() { Count = x };
    public static Counter InnerOf(Holder holder) => holder.Inner;
    public static int CountOfAll(Counter[] counters) { int all = counters.Length; foreach (Counter one in counters) all += one.Count; return all; }
    public static int[] TheSame(int[] a) => a;
    public static int Rows(int[][] a) => a.Length;
    public static int OfMade(int x) { Counter a = Make(x), b = Make(2); a.Next(); return a.Count + b.Count; }
    public static int IsThere(Counter? counter) => counter is null ? -1 : counter.Count;
    public static Register Opened(int limit) { var made = new Register(limit); made.Add(2); return made; }
}

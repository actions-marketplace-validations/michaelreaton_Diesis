// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;

namespace Diesis.Samples;

/// <summary>An enum that does not begin where its numbers do.</summary>
internal enum Kind : byte { Small, Large = 7, Huge = 200 }
/// <summary>Integer methods with branches, one for each shape that a compiler or a person gives them.</summary>
internal static class Integers
{
    public static int Clamp(int x, int lo, int hi)
    {
        if (lo > hi) throw new ArgumentException("lo must not be above hi", nameof(lo));
        if (x < lo) return lo;
        if (x > hi) return hi;
        return x;
    }
    public static int Midpoint(int a, int b) => (int)(((long)a + b) >> 1);
    public static int MidpointWrong(int a, int b) => (a + b) / 2;
    public static int AbsDiff(int a, int b) { int d = checked(a - b); if (d < 0) d = -d; return d; }
    public static bool Between(int x, int lo, int hi) => x >= lo && x <= hi;
    public static bool Outside(int x, int lo, int hi) => !(x >= lo && x <= hi);
    public static bool Odd(int x) => (x & 1) != 0;
    public static bool Three(bool a, bool b, bool c) => a && b || !a && c;
    public static bool Chain(bool a, bool b, bool c, bool d) => a && b && c && d;
    public static bool XorBool(bool a, bool b) => a ^ b;
    public static bool Same(bool a, bool b) => a == b;
    public static uint Rotate(uint x, int n) => (x << n) | (x >> (32 - n));
    public static ulong Mix(ulong x) { x ^= x >> 33; x *= 0xff51afd7ed558ccdUL; x ^= x >> 29; return x; }
    public static byte Saturate(int x) => (byte)(x < 0 ? 0 : x > 255 ? 255 : x);
    public static short Narrow(int x) => checked((short)x);
    public static uint ToUnsigned(long x) => checked((uint)x);
    public static int Quotient(int a, int b) => a / b;
    public static int Remainder(int a, int b) => a % b;
    public static uint QuotientU(uint a, uint b) => a / b;
    public static int Tenth(int a) => a / 10;
    public static int Sign(int x) { if (x > 0) return 1; if (x < 0) return -1; return 0; }
    public static int Fee(int amount, Kind kind)
    {
        int fee;
        switch (kind)
        {
            case Kind.Small: fee = 1; break;
            case Kind.Large: fee = amount / 100; break;
            case Kind.Huge: fee = amount / 50; break;
            default: throw new ArgumentOutOfRangeException(nameof(kind));
        }
        if (fee > 1000) fee = 1000;
        return fee;
    }
    public static int Dense(int k) => k switch { 0 => 5, 1 => 7, 2 => 11, 3 => 13, 4 => 17, _ => -1 };
    public static int FeeTwice(int amount) { int once = Fee(amount, Kind.Large); return checked(once + Fee(amount, Kind.Huge)); }
    public static void Require(int x) { if (x < 0) throw new InvalidOperationException(); }
    public static int Guarded(int x) { Require(x); return x + 1; }
    public static long Sum3(int a, int b, int c) { long s = a; s += b; s += c; return s; }
    public static int Shared(int a, int b) { int t = a * b; int u = t + t; if (u > a) { return u * t; } return u - t; }
    public static int Mixed(int x, bool strict)
    {
        int y = x;
        if (strict)
        {
            if (x == 0) throw new ArgumentException("zero");
            y = 100 / x;
        }
        else if (x > 10 && y < 50 || x == 3) y = 5;
        y += 2;
        return y * y;
    }
    public static int Later(int x, int y) { bool ok = x > 0 && 10 / x > y; if (ok) return 1; return y; }
    public static char Upper(char c) => c >= 'a' && c <= 'z' ? (char)(c - 32) : c;
    public static sbyte Neg(sbyte b) => (sbyte)(-b);
    public static int MaxOf(int a, int b) => Math.Max(a, b);
    public static int AbsOf(int a) => Math.Abs(a);
    public static int ClampOf(int a) => Math.Clamp(a, 3, 9);
    public static uint CheckedU(uint a, uint b) => checked(a * b + 1);
    public static long Checked64(long a, long b) => checked(a * b - 1);
    public static ulong FromSigned(int x) => checked((ulong)x);
    public static int FromUnsigned(ulong x) => checked((int)x);
    public static int Lazy(int a) { int r = 0; if (a > 0) { r = a; if (a > 5) { r = r + 1; } } return r; }
    public static int ManyWays(int a, int b) { if (a == 1) { if (b == 0) throw new FormatException(); a = 2; } else if (a == 2) { a = 3; } int c = a + b; int d = c * c; return d - a; }
    public static uint Untouched(uint x) => x;
    public static int Smallest() => int.MinValue;
    public static long MinusOne(long x) => x - 1 + -1;
    public static int ThreeArguments(int a, int b, int c) => a - b * c;
    public static bool SameKind(Kind a, Kind b) => a == b;
    public static Kind Next(Kind a) => a == Kind.Small ? Kind.Large : Kind.Huge;
    public static int Named(int value, string name) { ArgumentOutOfRangeException.ThrowIfNegative(value, name); return value / 2; }
    public static int Low(int x) => x & 0x7fff;
    public static long ShiftLeft(long x, int by) => x << by;
    public static long ShiftRight(long x, int by) => x >> by;
    public static ulong ShiftDown(ulong x, int by) => x >>> by;
    public static int Xor(int a, int b) => a ^ ~b;
    public static ushort Wrap(ushort a) => (ushort)(a + 1);
    public static sbyte Extend(byte a) => unchecked((sbyte)a);
    public static int AddOne(short a) => a + 1;
    public static int Swap(int a, int b) { if (a > b) { (a, b) = (b, a); } return a * 3 + b; }
    public static bool IsBit(ulong x) => x != 0 && (x & (x - 1)) == 0;
}

/// <summary>Methods that have no model, each because of one thing.</summary>
internal static class Refused
{
    private static int s_calls;

    public static int Itself(int n) => n <= 1 ? 1 : n * Itself(n - 1);
    public static float Short(float x) => x + 1;
    public static int Static(int x) => x + s_calls++;
    public static int OfText(string x) => x.Length;
    public static string Text(int x) => x > 0 ? "yes" : "no";
    public static int Try(int x) { try { return 10 / x; } catch (DivideByZeroException) { return 0; } }
    public static T Generic<T>(T x) => x;
    public static ref int Reference(ref int x) => ref x;
    public static void MayBeOne(ref int a, ref int b) { a++; b++; }
    public static void MayBeInside(ref Money whole, ref int amount) { whole.Add(1); amount++; }
    public static void ArraysMayBeOne(int[] a, uint[] b) { a[0]++; b[0]++; }
    public static void MayBeAnElement(int[] a, ref int x) { a[0]++; x++; }
    public static void MayBeOfTheClassBelow(Counter counter, Numbered numbered) { counter.Count++; numbered.Number++; }
    public static void MayBeOfTheClassAbove(Numbered numbered, Counter counter) { counter.Count++; numbered.Number++; }
    public static void MayBeAFieldForAll(Numbered numbered, ref int x) { numbered.Number++; x++; }
    public static void MayBeAFieldForFriends(Kept kept, ref int x) { kept.Number++; x++; }
    public static int CopiesWithItsArray(Sack sack) { Sack copy = sack; copy.Items[0]++; copy.Used++; return sack.Items[0] + copy.Used; }
    public static void ChangesTheArrayOfACopy(Sack sack) => sack.Items[0] = 1;
    public static int ChangesBesideAnArray(Sack sack) { sack.Used = 1; return sack.Used; }
    public static void MayBeTheField(Holder holder, Counter counter) { holder.Inner.Count++; counter.Count++; }
    public static void Written(out int[] a, int x) => a = [x];
    public static void KeepsAnother(Holder holder, Counter counter) => holder.Inner = counter;
    public static void IsShared(Holder a, Holder b) { a.Inner = new Counter(); b.Inner = a.Inner; }
    public static bool IsFieldThere(Holder holder) => holder.Inner is null;
    public static int TwoDimensions(int[,] a) => a[0, 0];
    public static int Either(bool first, int[] a, int[] b) => (first ? a : b)[0];
    public static int Alternating(int[] a, int[] b, int n) { for (int i = 0; i < n; i++) (a, b) = (b, a); return a[0]; }
    public static int[] Nothing(int x) { if (x > 0) return null!; return [x]; }
    public static Overlaid Overlaid(Overlaid x) => x;
    public static void Owner(Register register, object owner) => register.Owner = owner;
    public static int ChoiceOfPlaces(bool first, int a, int b) { ref int x = ref first ? ref a : ref b; return x; }
    public static object Boxed(int x) => x;
    public static nint Native(nint x) => x;
    public static void OwnException(int x) { if (x < 0) throw new StrangeException(); }
    public static int Stopped(int x) => x + Environment.ProcessorCount;
}

/// <summary>Objects of which something has no model.</summary>
internal class RefusedObject
{
    private readonly object _owner = "someone";
    private int _count;

    public string? Name => _owner.ToString();
    public virtual int Open() => ++_count;
    public int CallsOpen() => Open();
    public void Meet(ref int count) { count++; _count++; }
}

/// <summary>Why a call of <c>Open</c> is refused: this may be the object.</summary>
internal sealed class ClosedObject : RefusedObject
{
    public override int Open() => 0;
}

internal struct Sack { public int[] Items; public int Used; }

internal sealed class Numbered : Counter { public int Number; }

/// <summary>An assembly that this one calls a friend can make a reference to the field.</summary>
internal sealed class Kept { internal int Number; }

internal sealed class DerivedObject : Counter
{
    public int Further() => Next() + Count;
    public string? Named() => base.ToString();
}

internal struct GenericPair<T>(T first) { public T First = first; public readonly T Get() => First; }

[System.Runtime.InteropServices.StructLayout(System.Runtime.InteropServices.LayoutKind.Explicit)]
internal struct Overlaid
{
    [System.Runtime.InteropServices.FieldOffset(0)] public int Whole;
    [System.Runtime.InteropServices.FieldOffset(0)] public byte Low;

    public byte Get(int x) { Whole = x; return Low; }
}

internal sealed class StrangeException : Exception;

internal static class WithStaticConstructor
{
    static WithStaticConstructor() => Console.Out.Flush();

    public static int One() => 1;
}

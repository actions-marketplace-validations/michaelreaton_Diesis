// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;

namespace Diesis.Samples;

/// <summary>Each checked conversion between integers, and operations of which one side is known when the model is made.</summary>
internal static class Corners
{
    public static sbyte SignedToI1(long x) => checked((sbyte)x);
    public static byte SignedToU1(long x) => checked((byte)x);
    public static short SignedToI2(long x) => checked((short)x);
    public static ushort SignedToU2(long x) => checked((ushort)x);
    public static int SignedToI4(long x) => checked((int)x);
    public static ulong SignedToU8(long x) => checked((ulong)x);
    public static sbyte UnsignedToI1(ulong x) => checked((sbyte)x);
    public static byte UnsignedToU1(ulong x) => checked((byte)x);
    public static short UnsignedToI2(ulong x) => checked((short)x);
    public static ushort UnsignedToU2(ulong x) => checked((ushort)x);
    public static uint UnsignedToU4(ulong x) => checked((uint)x);
    public static long UnsignedToI8(ulong x) => checked((long)x);
    public static int HalfToI4(uint x) => checked((int)x);
    public static sbyte ByteToI1(byte x) => checked((sbyte)x);
    public static byte SbyteToU1(sbyte x) => checked((byte)x);
    public static ulong SbyteToU8(sbyte x) => checked((ulong)x);
    public static ulong Widened(int x) => unchecked((ulong)x);
    public static ulong WidenedFromUnsigned(uint x) => x;
    public static long SignedFromUnsigned(uint x) => x;
    public static ulong Swapped(sbyte x) => unchecked((ulong)x);

    public static int ByNothing(int a) { int b = 0; return a / b; }
    public static int RestByNothing(int a) { int b = 0; return a % b; }
    public static uint UnsignedByNothing(uint a) { uint b = 0; return a / b; }
    public static int ByMinusOne(int a) => a / -1;
    public static int RestByMinusOne(int a) => a % -1;
    public static long LongByMinusOne(long a) { long b = -1; return a / b; }
    public static long LongRestByMinusOne(long a) { long b = -1; return a % b; }
    public static int ByOne(int a) => a / 1;
    public static int BySeven(int a) => a / -7;
    public static int RestBySeven(int a) => a % 7;
    public static uint UnsignedByMost(uint a) => a / uint.MaxValue;
    public static ulong UnsignedRest(ulong a) => a % 10;
    public static int NothingBy(int a) { int zero = 0; return zero / a; }
    public static int LeastBy(int a) { int least = int.MinValue; return least / a; }
    public static int LeastByMinusOne() { int least = int.MinValue, one = -1; return least / one; }
    public static int LeastRestByMinusOne() { int least = int.MinValue, one = -1; return least % one; }

    public static int ShiftTooFar(int x) { int by = 35; return x << by; }
    public static int ShiftByMinusOne(int x) { int by = -1; return x >> by; }
    public static long LongShiftTooFar(long x) { int by = 67; return x << by; }
    public static uint ShiftByAll(uint x) { int by = 32; return x >> by; }
    public static ulong ShiftByNothing(ulong x) { int by = 0; return x >> by; }

    public static int Known(int x)
    {
        int which = 2;
        switch (which) { case 0: x++; break; case 1: x--; break; case 2: x *= 3; break; case 3: return 0; }
        return x;
    }
    public static int KnownOutside(int x)
    {
        int which = -1;
        switch (which) { case 0: x++; break; case 1: x--; break; case 2: x *= 3; break; case 3: return 0; }
        return x;
    }
    public static int KnownLast(int x)
    {
        int which = 3;
        switch (which) { case 0: x++; break; case 1: x--; break; case 2: x *= 3; break; case 3: return 0; }
        return x;
    }
    public static int SameTwice(int x, int y) { if (x > y) { if (x > y) return 1; return 2; } if (x > y) return 3; return 4; }
    public static int EitherWay(int x, int y) { if (x > 0) { y++; } else { y++; } return y; }
    public static int NothingInside(int x) { if (x > 0) { } return x; }
    public static int OneOfMany(int x) => x switch { 0 or 2 or 4 => 1, 1 or 3 => 2, _ => 3 };
    public static bool Never(int x) { int same = x; return x != same; }
    public static bool AboveZero(uint x) => x > 0;
    public static bool NotBelowZero(uint x) => x >= 0;
    public static bool AboveMost(uint x) { uint most = uint.MaxValue; return x > most; }

    public static void AddToByte(ref byte x) => x++;
    public static void AddToSbyte(ref sbyte x) => x--;
    public static void AddToShort(ref short x) => x += 300;
    public static void AddToUshort(ref ushort x) => x -= 300;
    public static void AddToChar(ref char x) => x++;
    public static void AddToLong(ref ulong x) => x *= 3;
    public static int ReadSmall(in sbyte a, in short b, in ushort c) => a + b + c;
    public static void WriteElements(sbyte[] a, ushort[] b, int at) { a[at] += 100; b[at] += 40000; }
    public static void WriteShorts(short[] a, int at) => a[at] -= 30000;
    public static void WriteChars(char[] a, int at) => a[at]++;
    public static uint ReadElements(sbyte[] a, short[] b, ushort[] c, long[] d) => (uint)(a[0] ^ b[0] ^ c[0]) ^ (uint)d[0];
}

/// <summary>A struct that gives away and compares itself as a whole.</summary>
internal struct Whole
{
    public short Left;
    public sbyte Right;

    public readonly Whole Copy() => this;
    public Whole Exchange(Whole other) { Whole before = this; this = other; return before; }
    public readonly Whole Turned() { Whole turned = this; turned.Left = Right; turned.Right = unchecked((sbyte)Left); return turned; }

    /// <summary>A type inside another one, with the same name as one outside.</summary>
    internal struct Range
    {
        public int Length;

        public void Grow(int by) => Length += by;
    }
}

/// <summary>Two methods of one name, of which a call has to find the right one.</summary>
internal static class Overloads
{
    public static int Of(int x) => x + 1;
    public static int Of(uint x) => (int)(x + 2);
    public static int Of(long x) => (int)x + 3;
    public static int Of(int x, int y) => x + y + 4;
    public static int Of(ref int x) => ++x + 5;
    public static int Of(int[] x) => x.Length + 6;
    public static int Of(Whole x) => x.Left + 7;
    public static int Of(Whole.Range x) => x.Length + 8;
    public static int Of(Range x) => x.Length + 9;
    public static int OfOne(int x) => Of(x);
    public static int All(int x, Whole w, Whole.Range r) => Of(x) ^ Of((uint)x) ^ Of((long)x) ^ Of(x, x) ^ Of(ref x) ^ Of(new int[2]) ^ Of(w) ^ Of(r);
    public static long OfDotnet(int x, long y, short z) => Math.Max(x, (int)y) + Math.Max(x, y) + Math.Min(z, (short)y) + Math.Abs(z);
}

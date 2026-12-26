// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;

namespace Diesis.Samples;

/// <summary>Each operator of the numbers with 128 bits, and the conversions to and from the shorter ones.</summary>
internal static class Wide
{
    public static Int128 Add(Int128 a, Int128 b) => a + b;
    public static Int128 Subtract(Int128 a, Int128 b) => a - b;
    public static Int128 Multiply(Int128 a, Int128 b) => a * b;
    public static Int128 Divide(Int128 a, Int128 b) => a / b;
    public static Int128 Rest(Int128 a, Int128 b) => a % b;
    public static Int128 Negate(Int128 a) => -a;
    public static Int128 Same(Int128 a) => +a;
    public static Int128 Bitwise(Int128 a, Int128 b) => (a & b) ^ (~a | b);
    public static Int128 Left(Int128 a, int by) => a << by;
    public static Int128 Right(Int128 a, int by) => a >> by;
    public static Int128 RightWithZeros(Int128 a, int by) => a >>> by;
    public static Int128 ByKnown(Int128 a) => (a << 130) + (a >> 64) + (a >>> -1);
    public static Int128 Next(Int128 a) { a++; return a; }
    public static Int128 Previous(Int128 a) { a--; return a; }
    public static Int128 AddChecked(Int128 a, Int128 b) => checked(a + b);
    public static Int128 SubtractChecked(Int128 a, Int128 b) => checked(a - b);
    public static Int128 MultiplyChecked(Int128 a, Int128 b) => checked(a * b);
    public static Int128 DivideChecked(Int128 a, Int128 b) => checked(a / b);
    public static Int128 NegateChecked(Int128 a) => checked(-a);
    public static Int128 NextChecked(Int128 a) { checked { a++; } return a; }
    public static Int128 PreviousChecked(Int128 a) { checked { a--; } return a; }
    public static int Order(Int128 a, Int128 b) => (a < b ? 1 : 0) + (a <= b ? 2 : 0) + (a > b ? 4 : 0) + (a >= b ? 8 : 0) + (a == b ? 16 : 0) + (a != b ? 32 : 0);
    public static Int128 Larger(Int128 a, Int128 b) => Int128.Max(a, b);
    public static Int128 Smaller(Int128 a, Int128 b) => Int128.Min(a, b);
    public static Int128 Size(Int128 a) => Int128.Abs(a);
    public static bool IsBelowZero(Int128 a) => Int128.IsNegative(a);

    public static UInt128 AddUnsigned(UInt128 a, UInt128 b) => a + b;
    public static UInt128 SubtractUnsigned(UInt128 a, UInt128 b) => a - b;
    public static UInt128 MultiplyUnsigned(UInt128 a, UInt128 b) => a * b;
    public static UInt128 DivideUnsigned(UInt128 a, UInt128 b) => a / b;
    public static UInt128 RestUnsigned(UInt128 a, UInt128 b) => a % b;
    public static UInt128 NegateUnsigned(UInt128 a) => -a;
    public static UInt128 BitwiseUnsigned(UInt128 a, UInt128 b) => (a & b) ^ (~a | b);
    public static UInt128 LeftUnsigned(UInt128 a, int by) => a << by;
    public static UInt128 RightUnsigned(UInt128 a, int by) => a >> by;
    public static UInt128 RightWithZerosUnsigned(UInt128 a, int by) => a >>> by;
    public static UInt128 AddUnsignedChecked(UInt128 a, UInt128 b) => checked(a + b);
    public static UInt128 SubtractUnsignedChecked(UInt128 a, UInt128 b) => checked(a - b);
    public static UInt128 MultiplyUnsignedChecked(UInt128 a, UInt128 b) => checked(a * b);
    public static UInt128 NegateUnsignedChecked(UInt128 a) => checked(-a);
    public static UInt128 NextUnsignedChecked(UInt128 a) { checked { a++; } return a; }
    public static UInt128 PreviousUnsignedChecked(UInt128 a) { checked { a--; } return a; }
    public static int OrderUnsigned(UInt128 a, UInt128 b) => (a < b ? 1 : 0) + (a <= b ? 2 : 0) + (a > b ? 4 : 0) + (a >= b ? 8 : 0) + (a == b ? 16 : 0) + (a != b ? 32 : 0);
    public static UInt128 LargerUnsigned(UInt128 a, UInt128 b) => UInt128.Max(a, b);
    public static UInt128 SmallerUnsigned(UInt128 a, UInt128 b) => UInt128.Min(a, b);

    public static Int128 FromInts(sbyte a, byte b, short c, ushort d, char e, int f, uint g, long h, ulong i) => (((((((((Int128)a << 8) ^ b) << 8) ^ c) << 8 ^ d) << 8 ^ e) << 8 ^ f) << 8 ^ g) << 8 ^ h ^ i;
    public static UInt128 ToUnsigned(Int128 a) => (UInt128)a;
    public static UInt128 ToUnsignedChecked(Int128 a) => checked((UInt128)a);
    public static Int128 ToSigned(UInt128 a) => (Int128)a;
    public static Int128 ToSignedChecked(UInt128 a) => checked((Int128)a);
    public static UInt128 UnsignedFromInt(int a) => (UInt128)a;
    public static UInt128 UnsignedFromIntChecked(int a) => checked((UInt128)a);
    public static UInt128 UnsignedFromUint(uint a) => a;
    public static UInt128 UnsignedFromByte(byte a) => a;
    public static long ToLong(Int128 a) => (long)a;
    public static long ToLongChecked(Int128 a) => checked((long)a);
    public static ulong ToUlong(Int128 a) => (ulong)a;
    public static ulong ToUlongChecked(Int128 a) => checked((ulong)a);
    public static int ToInt(Int128 a) => (int)a;
    public static int ToIntChecked(Int128 a) => checked((int)a);
    public static uint ToUintChecked(Int128 a) => checked((uint)a);
    public static sbyte ToSbyte(Int128 a) => (sbyte)a;
    public static sbyte ToSbyteChecked(Int128 a) => checked((sbyte)a);
    public static byte ToByteChecked(Int128 a) => checked((byte)a);
    public static short ToShortChecked(Int128 a) => checked((short)a);
    public static char ToCharChecked(Int128 a) => checked((char)a);
    public static long ToLongFromUnsigned(UInt128 a) => (long)a;
    public static long ToLongFromUnsignedChecked(UInt128 a) => checked((long)a);
    public static ulong ToUlongFromUnsignedChecked(UInt128 a) => checked((ulong)a);
    public static int ToIntFromUnsignedChecked(UInt128 a) => checked((int)a);
    public static byte ToByteFromUnsignedChecked(UInt128 a) => checked((byte)a);

    public static Int128 Constants(Int128 a) => a == Int128.MinValue ? Int128.MaxValue : a == Int128.Zero ? Int128.One : a == Int128.NegativeOne ? new Int128(7, 9) : a;
    public static UInt128 ConstantsUnsigned(UInt128 a) => a == UInt128.MaxValue ? UInt128.MinValue : a == UInt128.Zero ? UInt128.One : a;
    public static UInt128 FromHalves(ulong upper, ulong lower) => new(upper, lower);
    public static Int128 InPlace(ulong a, ulong b) { Int128 x = new(a, b); if (a == 1) x = new(b, a); return x * x; }
    public static Int128 LongProduct(long a, long b) => Math.BigMul(a, b);
    public static UInt128 UlongProduct(ulong a, ulong b) => Math.BigMul(a, b);
    public static ulong UpperHalf(ulong a, ulong b) => Math.BigMul(a, b, out _);
    public static UInt128 BothHalves(ulong a, ulong b) { ulong upper = Math.BigMul(a, b, out ulong lower); return new(upper, lower); }
    public static Int128 BothSignedHalves(long a, long b) { long upper = Math.BigMul(a, b, out long lower); return new((ulong)upper, (ulong)lower); }
    public static uint RemainderByProduct(ulong inverse, uint a, uint b) => (uint)Math.BigMul(inverse * a, b, out _);

    /// <summary>The lower half goes to a variable that the product is made of, and that the next round reads.</summary>
    public static ulong Mixed(ulong[] numbers)
    {
        ulong mixed = 1;
        for (int i = 0; i < numbers.Length; i++)
        {
            ulong upper = Math.BigMul(mixed, numbers[i] | 1, out mixed);
            mixed ^= upper;
        }
        return mixed;
    }

    /// <summary>What money code does: a product of two numbers of 64 bits, divided again, without a loss on the way.</summary>
    public static long Share(long amount, long part, long whole) => checked((long)((Int128)amount * part / whole));

    public static Int128 Sum(int[] numbers)
    {
        Int128 sum = 0;
        for (int i = 0; i < numbers.Length; i++) sum += numbers[i];
        return sum;
    }

    public static Int128 Largest(Int128[] numbers)
    {
        Int128 best = default;
        foreach (Int128 number in numbers) if (number > best) best = number;
        return best;
    }

    public static void DoubleAll(UInt128[] numbers)
    {
        for (int i = 0; i < numbers.Length; i++) numbers[i] *= 2;
    }

    public static Int128? Half(Int128? number) => number / 2;
    public static int[] Nothing() => [];
}

// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Numerics;

namespace Diesis.Samples;

/// <summary>Calculations with whole numbers of any size.</summary>
internal static class BigIntegers
{
    private static readonly BigInteger Most = 1_000_000_000_000;

    public static BigInteger Add(BigInteger a, BigInteger b) => a + b;
    public static BigInteger Subtract(BigInteger a, BigInteger b) => a - b;
    public static BigInteger Multiply(BigInteger a, BigInteger b) => a * b;
    public static BigInteger Divide(BigInteger a, BigInteger b) => a / b;
    public static BigInteger Remainder(BigInteger a, BigInteger b) => a % b;
    public static BigInteger AddByName(BigInteger a, BigInteger b) => BigInteger.Add(a, b);
    public static BigInteger SubtractByName(BigInteger a, BigInteger b) => BigInteger.Subtract(a, b);
    public static BigInteger MultiplyByName(BigInteger a, BigInteger b) => BigInteger.Multiply(a, b);
    public static BigInteger DivideByName(BigInteger a, BigInteger b) => BigInteger.Divide(a, b);
    public static BigInteger RemainderByName(BigInteger a, BigInteger b) => BigInteger.Remainder(a, b);
    public static BigInteger Opposite(BigInteger a) => -a;
    public static BigInteger OppositeByName(BigInteger a) => BigInteger.Negate(a);
    public static BigInteger Itself(BigInteger a) => +a;
    public static BigInteger Absolute(BigInteger a) => BigInteger.Abs(a);
    public static BigInteger Larger(BigInteger a, BigInteger b) => BigInteger.Max(a, b);
    public static BigInteger Smaller(BigInteger a, BigInteger b) => BigInteger.Min(a, b);
    public static BigInteger Next(BigInteger a) => ++a;
    public static BigInteger Before(BigInteger a) => --a;
    public static int Sign(BigInteger a) => a.Sign;
    public static bool IsZero(BigInteger a) => a.IsZero;
    public static bool IsOne(BigInteger a) => a.IsOne;
    public static bool IsEven(BigInteger a) => a.IsEven;

    public static bool Same(BigInteger a, BigInteger b) => a == b;
    public static bool Different(BigInteger a, BigInteger b) => a != b;
    public static bool Less(BigInteger a, BigInteger b) => a < b;
    public static bool LessOrSame(BigInteger a, BigInteger b) => a <= b;
    public static bool More(BigInteger a, BigInteger b) => a > b;
    public static bool MoreOrSame(BigInteger a, BigInteger b) => a >= b;
    public static bool SameByName(BigInteger a, BigInteger b) => a.Equals(b);
    public static bool SameAsLong(BigInteger a, long b) => a.Equals(b);
    public static bool SameAsULong(BigInteger a, ulong b) => a.Equals(b);
    public static bool LessThanLong(BigInteger a, long b) => a < b;
    public static bool LongIsMore(long a, BigInteger b) => a > b;
    public static bool MoreThanULong(BigInteger a, ulong b) => a >= b;
    public static bool ULongIsSame(ulong a, BigInteger b) => a == b;
    public static int Compare(BigInteger a, BigInteger b) => BigInteger.Compare(a, b);
    public static int CompareWith(BigInteger a, BigInteger b) => a.CompareTo(b);
    public static int CompareWithLong(BigInteger a, long b) => a.CompareTo(b);
    public static int CompareWithULong(BigInteger a, ulong b) => a.CompareTo(b);

    public static BigInteger OfSByte(sbyte a) => a;
    public static BigInteger OfByte(byte a) => a;
    public static BigInteger OfShort(short a) => a;
    public static BigInteger OfUShort(ushort a) => a;
    public static BigInteger OfChar(char a) => a;
    public static BigInteger OfInt(int a) => a;
    public static BigInteger OfUInt(uint a) => a;
    public static BigInteger OfLong(long a) => a;
    public static BigInteger OfULong(ulong a) => a;
    public static BigInteger OfInt128(Int128 a) => a;
    public static BigInteger OfUInt128(UInt128 a) => a;
    public static BigInteger NewOfInt(int a) => new(a);
    public static BigInteger NewOfUInt(uint a) => new(a);
    public static BigInteger NewOfLong(long a) => new(a);
    public static BigInteger NewOfULong(ulong a) => new(a);

    public static sbyte ToSByte(BigInteger a) => (sbyte)a;
    public static byte ToByte(BigInteger a) => (byte)a;
    public static short ToShort(BigInteger a) => (short)a;
    public static ushort ToUShort(BigInteger a) => (ushort)a;
    public static char ToChar(BigInteger a) => (char)a;
    public static int ToInt(BigInteger a) => (int)a;
    public static uint ToUInt(BigInteger a) => (uint)a;
    public static long ToLong(BigInteger a) => (long)a;
    public static ulong ToULong(BigInteger a) => (ulong)a;
    public static Int128 ToInt128(BigInteger a) => (Int128)a;
    public static UInt128 ToUInt128(BigInteger a) => (UInt128)a;

    public static long Bits(BigInteger a) => a.GetBitLength();
    public static int Bytes(BigInteger a) => a.GetByteCount();
    public static int BytesWithoutSign(BigInteger a) => a.GetByteCount(isUnsigned: true);
    public static BigInteger Cube(BigInteger a) => BigInteger.Pow(a, 3);
    public static BigInteger PowerOfTen(byte places) => BigInteger.Pow(10, places);
    public static BigInteger SmallPower(BigInteger a, int by) => by > 20 ? a : BigInteger.Pow(a, by);

    public static BigInteger PowerOfOne(bool below, int by) => BigInteger.Pow(below ? BigInteger.MinusOne : BigInteger.One, by);
    public static BigInteger PowerOfNothing(int by) => BigInteger.Pow(BigInteger.Zero, by);
    public static BigInteger PowerModulo(BigInteger modulus, BigInteger a, BigInteger by) => BigInteger.ModPow(a, by, modulus);
    public static BigInteger Left(BigInteger a, sbyte by) => a << by;
    public static BigInteger Right(BigInteger a, sbyte by) => a >> by;
    public static BigInteger FarRight(BigInteger a, ushort by) => a >> by;
    public static BigInteger FarthestRight(BigInteger a) => a >> int.MaxValue;
    public static BigInteger LeftByTheLeast(BigInteger a) => a << int.MinValue;
    public static BigInteger Both(BigInteger a, BigInteger b) => a & b;
    public static BigInteger Either(BigInteger a, BigInteger b) => a | b;
    public static BigInteger OneOfTwo(BigInteger a, BigInteger b) => a ^ b;
    public static BigInteger Turned(BigInteger a) => ~a;
    public static BigInteger Lowest64(BigInteger a) => a & ulong.MaxValue;

    /// <summary>As a machine limits its numbers.</summary>
    public static BigInteger OfAtMost32Bytes(BigInteger a) => a.GetByteCount() <= 32 ? a : throw new InvalidOperationException();

    public static BigInteger Divisor(BigInteger a, BigInteger b) => BigInteger.GreatestCommonDivisor(a, b);
    public static BigInteger ZerosAtTheEnd(BigInteger a) => BigInteger.TrailingZeroCount(a);
    public static BigInteger QuotientAndRest(BigInteger a, BigInteger b, out BigInteger rest) => BigInteger.DivRem(a, b, out rest);

    public static BigInteger QuotientLessRest(BigInteger a, BigInteger b)
    {
        (BigInteger quotient, BigInteger rest) = BigInteger.DivRem(a, b);
        return quotient - rest;
    }

    public static BigInteger OfBytes(byte[] a) => new(a);
    public static BigInteger OfBytesAsAsked(byte[] a, bool isUnsigned, bool isBigEndian) => new(a, isUnsigned, isBigEndian);
    public static BigInteger OfTheRest(byte[] a, int start) => new(a.AsSpan(start), isUnsigned: true);

    public static BigInteger OneMoreThanBytes(byte[] a)
    {
        var number = new BigInteger(a, isBigEndian: true);
        return number + 1;
    }

    public static byte[] ToBytes(BigInteger a) => a.ToByteArray();
    public static byte[] ToBytesAsAsked(BigInteger a, bool isBigEndian) => a.ToByteArray(isBigEndian: isBigEndian);
    public static byte[] ToBytesWithoutSign(BigInteger a, bool isBigEndian) => a.ToByteArray(isUnsigned: true, isBigEndian);
    public static bool TryWrite(BigInteger a, byte[] into, out int written) => a.TryWriteBytes(into, out written);
    public static bool TryWriteWithoutSign(BigInteger a, byte[] into, bool isBigEndian, out int written) => a.TryWriteBytes(into, out written, isUnsigned: true, isBigEndian);

    public static BigInteger Nothing() => default;
    public static BigInteger Constants(bool first) => first ? BigInteger.One + BigInteger.Zero : BigInteger.MinusOne;
    public static bool IsAmount(BigInteger a) => a.Sign >= 0 && a <= Most;
    public static BigInteger Share(BigInteger amount, int percent) => amount * percent / 100;
}

/// <summary>What has no model of its own yet.</summary>
internal static class OtherBigIntegers
{
    public static string Text(BigInteger a) => a.ToString();
    public static BigInteger Read(string a) => BigInteger.Parse(a);
    public static BigInteger ReadHexadecimal(string a) => BigInteger.Parse(a, System.Globalization.NumberStyles.HexNumber);
    public static BigInteger ReadWithBlanks() => BigInteger.Parse(" ff", System.Globalization.NumberStyles.HexNumber);
    public static byte[] ToBytesIfAsked(BigInteger a, bool isUnsigned) => a.ToByteArray(isUnsigned);
    public static bool TryWriteIfAsked(BigInteger a, byte[] into, bool isUnsigned) => a.TryWriteBytes(into, out _, isUnsigned);
    public static int Hash(BigInteger a) => a.GetHashCode();
    public static double ToDouble(BigInteger a) => (double)a;
    public static BigInteger OfDouble(double a) => (BigInteger)a;
    public static decimal ToDecimal(BigInteger a) => (decimal)a;
    public static BigInteger RightWithoutSign(BigInteger a, int by) => a >>> by;
    public static double Logarithm(BigInteger a) => BigInteger.Log(a);
    public static int BytesIfAsked(BigInteger a, bool isUnsigned) => a.GetByteCount(isUnsigned);
    public static BigInteger Caught(BigInteger a, BigInteger b)
    {
        try
        {
            return a / b;
        }
        catch (DivideByZeroException)
        {
            return 0;
        }
    }
}

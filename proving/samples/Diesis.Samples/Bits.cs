// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Numerics;

namespace Diesis.Samples;

/// <summary>Counts of bits, and methods with them as real code has them.</summary>
internal static class Bits
{
    public static int Ones(uint x) => BitOperations.PopCount(x);
    public static int OnesOfLong(ulong x) => BitOperations.PopCount(x);
    public static int Above(uint x) => BitOperations.LeadingZeroCount(x);
    public static int AboveOfLong(ulong x) => BitOperations.LeadingZeroCount(x);
    public static int Below(uint x) => BitOperations.TrailingZeroCount(x);
    public static int BelowOfLong(ulong x) => BitOperations.TrailingZeroCount(x);
    public static int BelowOfInt(int x) => BitOperations.TrailingZeroCount(x);
    public static int BelowOfSignedLong(long x) => BitOperations.TrailingZeroCount(x);
    public static int Logarithm(uint x) => BitOperations.Log2(x);
    public static int LogarithmOfLong(ulong x) => BitOperations.Log2(x);
    public static uint PowerFrom(uint x) => BitOperations.RoundUpToPowerOf2(x);
    public static ulong PowerFromLong(ulong x) => BitOperations.RoundUpToPowerOf2(x);
    public static bool IsPower(int x) => BitOperations.IsPow2(x);
    public static bool IsPowerOfLong(ulong x) => BitOperations.IsPow2(x);
    public static uint TurnLeft(uint x, int by) => BitOperations.RotateLeft(x, by);
    public static ulong TurnLongLeft(ulong x, int by) => BitOperations.RotateLeft(x, by);
    public static uint TurnRight(uint x, int by) => BitOperations.RotateRight(x, by);
    public static ulong TurnLongRight(ulong x, int by) => BitOperations.RotateRight(x, by);

    public static int OnesByInt(int x) => int.PopCount(x);
    public static uint OnesByUInt(uint x) => uint.PopCount(x);
    public static long OnesByLong(long x) => long.PopCount(x);
    public static ulong OnesByULong(ulong x) => ulong.PopCount(x);
    public static byte OnesByByte(byte x) => byte.PopCount(x);
    public static short OnesByShort(short x) => short.PopCount(x);
    public static int AboveByInt(int x) => int.LeadingZeroCount(x);
    public static ulong AboveByULong(ulong x) => ulong.LeadingZeroCount(x);
    public static sbyte AboveBySByte(sbyte x) => sbyte.LeadingZeroCount(x);
    public static uint BelowByUInt(uint x) => uint.TrailingZeroCount(x);
    public static long BelowByLong(long x) => long.TrailingZeroCount(x);
    public static ushort BelowByUShort(ushort x) => ushort.TrailingZeroCount(x);
    public static uint LogarithmByUInt(uint x) => uint.Log2(x);
    public static ulong LogarithmByULong(ulong x) => ulong.Log2(x);
    public static int TurnIntLeft(int x, int by) => int.RotateLeft(x, by);
    public static long TurnSignedLongRight(long x, int by) => long.RotateRight(x, by);

    /// <summary>How many bytes a number needs in a form with seven bits in each byte.</summary>
    public static int SizeOfNumber(ulong value) => (70 - BitOperations.LeadingZeroCount(value | 1)) / 7;

    /// <summary>The place of a child in a list that has only those that are there.</summary>
    public static int PlaceOfChild(uint there, int child) => BitOperations.PopCount(there & ((1u << child) - 1));

    /// <summary>The first free place of 64, or -1.</summary>
    public static int FirstFree(ulong used) => used == ulong.MaxValue ? -1 : BitOperations.TrailingZeroCount(~used);

    /// <summary>All places with a 1, as a sum.</summary>
    public static int SumOfPlaces(uint bits)
    {
        int sum = 0;
        while (bits != 0)
        {
            sum += BitOperations.TrailingZeroCount(bits);
            bits &= bits - 1;
        }
        return sum;
    }
}

/// <summary>Numbers with a point that are made of their bits.</summary>
internal static class DoublesOfBits
{
    public static double Of(ulong bits) => BitConverter.UInt64BitsToDouble(bits);
    public static double OfSigned(long bits) => BitConverter.Int64BitsToDouble(bits);
    public static float Short(uint bits) => BitConverter.UInt32BitsToSingle(bits);
    public static float ShortOfSigned(int bits) => BitConverter.Int32BitsToSingle(bits);
    public static double Sum(ulong a, double b) => BitConverter.UInt64BitsToDouble(a) + b;
    public static double PowerOfOne() => Math.Pow(2, BitConverter.Int64BitsToDouble(0x3ff0000000000000));
}

/// <summary>What stays without a model.</summary>
internal static class OtherBits
{
    /// <summary>There are many bit patterns for "not a number", and a model has one.</summary>
    public static ulong Of(double x) => BitConverter.DoubleToUInt64Bits(x);
    public static long SignedOf(double x) => BitConverter.DoubleToInt64Bits(x);
    public static uint OfShort(float x) => BitConverter.SingleToUInt32Bits(x);
    public static int SignedOfShort(float x) => BitConverter.SingleToInt32Bits(x);
    public static uint Checksum(uint so, ulong x) => BitOperations.Crc32C(so, x);
    public static int OfNative(nuint x) => BitOperations.PopCount(x);

    /// <summary>1 to the power of a "not a number" is 1 for most bit patterns that stand for one, and not for those that are called signalling. With a constant, .NET can say otherwise while it compiles.</summary>
    public static double Power(long bits) => Math.Pow(1, BitConverter.Int64BitsToDouble(bits));
    public static double PowerByACall(ulong bits) => Math.Pow(DoublesOfBits.Of(bits), 0);
    public static double PowerInACall(ulong bits) => Raised(1, DoublesOfBits.Of(bits));
    public static double PowerOfAConstant() => Math.Pow(1, BitConverter.Int64BitsToDouble(0x7ff0000000000001));
    public static double PowerOfAField() => Math.Pow(1, s_signalling);
    private static readonly double s_signalling = BitConverter.Int64BitsToDouble(0x7ff0000000000001);
    private static double Raised(double x, double y) => Math.Pow(x, y);
    public static float PowerOfShort(uint bits) => MathF.Pow(1, BitConverter.UInt32BitsToSingle(bits));
    public static float PowerOfAShortField() => MathF.Pow(1, s_short);
    public static double PowerOfAShortAsLong(int bits) => Math.Pow(BitConverter.Int32BitsToSingle(bits), 0);
    private static readonly float s_short = BitConverter.UInt32BitsToSingle(0x7f800001);
}

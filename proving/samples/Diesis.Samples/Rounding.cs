// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;

namespace Diesis.Samples;

/// <summary>What a <c>decimal</c> becomes when it is rounded, and calculations of which the model says the result.</summary>
internal static class Rounding
{
    public static decimal With(decimal a, int places, MidpointRounding mode) => Math.Round(a, places, mode);
    public static decimal OfItsType(decimal a, int places, MidpointRounding mode) => decimal.Round(a, places, mode);
    public static decimal ToEven(decimal a, int places) => Math.Round(a, places);
    public static decimal ToEvenOfItsType(decimal a, int places) => decimal.Round(a, places);
    public static decimal WholeWith(decimal a, MidpointRounding mode) => Math.Round(a, mode);
    public static decimal WholeOfItsType(decimal a, MidpointRounding mode) => decimal.Round(a, mode);
    public static decimal Whole(decimal a) => decimal.Round(a);
    public static decimal Down(decimal a) => Math.Floor(a);
    public static decimal Up(decimal a) => Math.Ceiling(a);
    public static decimal Cut(decimal a) => Math.Truncate(a);
    public static decimal Cents(decimal a) => Math.Round(a, 2, MidpointRounding.AwayFromZero);
    public static decimal Tax(decimal price) => Math.Round(price * 0.19m, 2, MidpointRounding.AwayFromZero);
    public static decimal Opposite(decimal a) => -a;
    public static decimal Absolute(decimal a) => Math.Abs(a);
    public static int ToInt(decimal a) => (int)a;
    public static long ToLong(decimal a) => (long)a;
    public static decimal OfLong(long a) => a;
    public static decimal OfULong(ulong a) => a;
    public static decimal Add(decimal a, decimal b) => a + b;
    public static decimal Subtract(decimal a, decimal b) => a - b;
    public static decimal Multiply(decimal a, decimal b) => a * b;
    public static bool Same(decimal a, decimal b) => a == b;
    public static bool Less(decimal a, decimal b) => a < b;
}

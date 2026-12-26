// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;

namespace Diesis.Samples;

/// <summary>So much of something at so much each.</summary>
internal readonly record struct Batch(decimal Price, int Count)
{
    public decimal Total => Price * Count;
}

/// <summary>A mean that is kept up to date.</summary>
internal sealed class Mean
{
    private double _sum;
    private int _count;

    public void Take(double value) { _sum += value; _count++; }
    public double Value() => _count == 0 ? 0.0 : _sum / _count;
}

internal static class Doubles
{
    public static double Add(double a, double b) => a + b;
    public static double Subtract(double a, double b) => a - b;
    public static double Multiply(double a, double b) => a * b;
    public static double Divide(double a, double b) => a / b;
    public static double Remainder(double a, double b) => a % b;
    public static double Negate(double a) => -a;
    public static double Constants(double a) => a * 1.5 + 1e300 - 0.0;
    public static double NotANumber() => double.NaN;
    public static double NegativeZero(bool b) => b ? -0.0 : double.NegativeInfinity;
    public static bool Less(double a, double b) => a < b;
    public static bool LessOrEqual(double a, double b) => a <= b;
    public static bool Greater(double a, double b) => a > b;
    public static bool GreaterOrEqual(double a, double b) => a >= b;
    public static bool Same(double a, double b) => a == b;
    public static bool Different(double a, double b) => a != b;
    public static bool SameAsItself(double a) { double b = a; return a == b; }
    public static int Order(double a, double b) { if (a < b) return -1; if (a > b) return 1; if (a == b) return 0; return a >= b ? 3 : 2; }
    public static int OrderTurned(double a, double b) { if (!(a <= b)) return 1; if (!(a >= b)) return 2; if (a != b) return 3; return 4; }
    public static double OfInt(int a) => a;
    public static double OfUInt(uint a) => a;
    public static double OfLong(long a) => a;
    public static double OfULong(ulong a) => a;
    public static double OfShort(short a) => a;
    public static int ToInt(double a) => (int)a;
    public static long ToLong(double a) => (long)a;
    public static double Rounded(double a) => Math.Abs(a) + Math.Sqrt(a) * Math.Floor(a) - Math.Ceiling(a) + Math.Truncate(a) - Math.Round(a);
    public static int Kind(double a) => (double.IsNaN(a) ? 1 : 0) + (double.IsFinite(a) ? 2 : 0) + (double.IsInfinity(a) ? 4 : 0) + (double.IsPositiveInfinity(a) ? 8 : 0) + (double.IsNegativeInfinity(a) ? 16 : 0);
    public static bool IsWholeNumber(double a) => double.IsInteger(a);
    public static double Within(double a, double lo, double hi) => Math.Clamp(a, lo, hi);
    public static int SignOf(double a) => Math.Sign(a);
    public static double Curved(double a, double b) => Math.Exp(a) + Math.Log(b) * Math.Log10(a) - Math.Pow(a, b);
    public static double Digits(double a, int digits) => Math.Round(a, digits);
    public static double OfItsType(double a, double b) => double.Abs(a) + double.Max(a, b) - double.Min(a, b) + double.Sqrt(b);
    public static double Larger(double a, double b) => Math.Max(a, b);
    public static double Smaller(double a, double b) => Math.Min(a, b);
    public static double Sum(double[] values) { double sum = 0; foreach (double value in values) sum += value; return sum; }
    public static double SumOfList(IReadOnlyList<double> values) { double sum = 0; for (int i = 0; i < values.Count; i++) sum += values[i]; return sum; }
    public static void Scale(double[] values, double by) { for (int i = 0; i < values.Length; i++) values[i] *= by; }
    public static void Change(ref double value) => value = value * 2 + 1;
    public static double[] Few(double a) => [a, 2.5, a + a];
}

internal static class Decimals
{
    public static decimal Add(decimal a, decimal b) => a + b;
    public static decimal Subtract(decimal a, decimal b) => a - b;
    public static decimal Multiply(decimal a, decimal b) => a * b;
    public static decimal Divide(decimal a, decimal b) => a / b;
    public static decimal Remainder(decimal a, decimal b) => a % b;
    public static decimal Negate(decimal a) => -a;
    public static decimal WithTax(decimal price) => decimal.Round(price * 1.19m, 2);
    public static decimal Constants(bool a) => a ? -0.00m : 79228162514264337593543950335m;
    public static decimal Known(int a) => a switch { 0 => decimal.Zero, 1 => decimal.One, 2 => decimal.MinusOne, 3 => decimal.MaxValue, _ => decimal.MinValue };
    public static bool Less(decimal a, decimal b) => a < b;
    public static bool LessOrEqual(decimal a, decimal b) => a <= b;
    public static bool Greater(decimal a, decimal b) => a > b;
    public static bool GreaterOrEqual(decimal a, decimal b) => a >= b;
    public static bool Same(decimal a, decimal b) => a == b;
    public static bool Different(decimal a, decimal b) => a != b;
    public static decimal OfInt(int a) => a;
    public static decimal OfUInt(uint a) => a;
    public static decimal OfLong(long a) => a;
    public static decimal OfULong(ulong a) => a;
    public static decimal OfByte(sbyte a) => a;
    public static int ToInt(decimal a) => (int)a;
    public static long ToLong(decimal a) => (long)a;
    public static decimal Within(decimal a, decimal lo, decimal hi) => Math.Clamp(a, lo, hi);
    public static decimal WithRate(decimal a, bool isReduced) { decimal rate = 1.25m; if (isReduced) rate = new decimal(7); return a * rate + rate; }
    public static decimal Absolute(decimal a) => Math.Abs(a);
    public static decimal Down(decimal a) => Math.Floor(a);
    public static decimal Up(decimal a) => Math.Ceiling(a);
    public static decimal Cut(decimal a) => Math.Truncate(a);
    public static decimal Whole(decimal a) => Math.Round(a);
    public static decimal Digits(decimal a, int digits) => Math.Round(a, digits);
    public static decimal Larger(decimal a, decimal b) => Math.Max(a, b);
    public static decimal Smaller(decimal a, decimal b) => Math.Min(a, b);
    public static decimal Sum(IReadOnlyList<decimal> values) { decimal sum = 0; foreach (decimal value in values) sum += value; return sum; }
    public static decimal? FirstAbove(decimal[] values, decimal limit) { foreach (decimal value in values) if (value > limit) return value; return null; }
    public static decimal Total(IReadOnlyList<Batch> batches) { decimal total = 0m; foreach (Batch batch in batches) total += batch.Total; return total; }
    public static bool SameBatch(Batch a, Batch b) => a == b;
}

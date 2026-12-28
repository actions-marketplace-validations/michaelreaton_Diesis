// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Globalization;
using System.Numerics;

namespace Diesis.Samples;

/// <summary>Fields that are written once, before anybody can read them.</summary>
internal static class StaticFields
{
    private static readonly int[] Days = [31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31];
    private static readonly int[] Two = [7, -9];
    private static readonly int[] None = [];
    private static readonly long[] Long = [1L << 40, long.MinValue, 5];
    private static readonly byte[] Bytes = [200, 1, 0, 255];
    private static readonly char[] Letters = ['a', 'z', '\u00e4', 'q'];
    private static readonly bool[] Flags = [true, false, true, true, false];
    private static readonly short[] Many = Squares(70);
    private static readonly Range[] Ranges = [new Range(1, 2), new Range(-3, 4)];
    private static readonly Tally[] Tallies = [new Tally { Number = 3 }, new Tally { Number = -4 }];
    private static readonly int[] Zeros = new int[3];
    private static readonly int Most = 100;
    private static readonly int Twice = Most * 2;
    private static readonly int Last = Days[^1] + Two.Length;
    private static readonly byte Small = 250;
    private static readonly bool IsOn = Most > 50;
    private static readonly Money Price = new() { Amount = 12, Kind = (Kind)3 };
    private static readonly Money Other = new() { Amount = -7 };
    private static readonly Tally Third = new() { Number = Tallies[1].Number };
    private static readonly TimeSpan Pause = new(1, 30, 0);
    private static readonly string Text = "text";

    // Beside these there may be what a model does not speak of, as long as it cannot fail.
    private static readonly object Gate = new();
    private static readonly Dictionary<string, int> Cache = [];
    private static readonly ConcurrentDictionary<string, int> Shared = new(StringComparer.Ordinal);
    private static readonly HashSet<string> Words = new(StringComparer.OrdinalIgnoreCase) { "a", "b" };
    private static readonly string[] Names = ["one", "two"];
    private static readonly Func<int, int> Next = static x => x + 1;

    private static short[] Squares(int count)
    {
        var made = new short[count & 127];
        for (int i = 0; i < made.Length; i++) made[i] = (short)(i * i);
        return made;
    }

    // ---- arrays ----
    public static int DaysIn(int month) => (uint)(month - 1) < (uint)Days.Length ? Days[month - 1] : 0;
    public static int At(int i) => Days[i];
    public static int Sum() { int sum = 0; foreach (int days in Days) sum += days; return sum; }
    public static int DayOfYear(int month, int day) { for (int i = 0; i < month - 1; i++) day += Days[i]; return day; }
    public static int AtOneOfTwo(int i) => Two[i & 1] + Two.Length;
    public static int OfNone(int i) => None.Length + (i < None.Length ? None[i] : 4);
    public static long OfLong(int i) => Long[i & 3];
    public static int OfBytes(int i, int j) => Bytes[i & 3] * Letters[j & 3];
    public static int CountFlags(int from) { int count = 0; for (int i = from & 7; i < Flags.Length; i++) if (Flags[i]) count++; return count; }
    public static int OfMany(int i) => Many[i] + Many.Length;
    public static int OfStructs(int i) => Ranges[i & 1].Length * 10 + Ranges[1].Length;
    public static int OfTallies(int i) { ref readonly Tally one = ref Tallies[i & 1]; return Tallies[i & 1].Twice() + one.Number; }
    public static int OfZeros(int i) => Zeros[i & 3];
    public static int Passed(int[] values, int i) => Total(Days, i) + Total(values, i);
    private static int Total(int[] values, int from) { int sum = 0; for (int i = Math.Max(from, 0); i < values.Length; i++) sum += values[i]; return sum; }
    public static int[] Copied(int count) { var copy = new int[4]; Array.Copy(Days, copy, count); copy[0]++; return copy; }
    public static int InVariable(int i, bool first) { int[] table = Days; int from = table[i & 7]; return first ? from : table.Length; }
    public static int InBothWays(int i, bool first) => first ? Days[i & 7] : -Days[i & 3];

    // ---- numbers, structs and texts ----
    public static int Numbers(int x) => x > Most ? Twice : x + Last + NeverWritten.Number;
    public static int SmallOnes(int x) => IsOn ? x + Small : Small;
    public static int OfAStruct(int x) => Price.Amount * x + (int)Price.Kind + Other.Amount * (int)Other.Kind + Third.Number;
    public static bool IsLonger(TimeSpan time) => time > Pause && time != TimeSpan.Zero;
    public static long OfTheRuntime(TimeSpan time, DateTime day) => time < TimeSpan.MaxValue && day > DateTime.MinValue ? (day - DateTime.UnixEpoch).Ticks : 0;
    public static int Failing(int x) => x < 0 ? throw new ArgumentException(string.Empty, Text) : x;

    // ---- arrays that begin with the bytes of the file ----
    public static int OwnTable(int i, int by) { int[] table = [3, 1, 4, 1, 5, 9]; table[i & 3] += by; return table[1] * table[i & 7]; }
    public static ushort[] New() => [1, 2, 3, 65535];
    public static int InsideOfALoop(int n) { int sum = 0; for (int i = 0; i < (n & 7); i++) { byte[] fresh = [9, 8, 7, 6, 5]; fresh[i & 1] = 0; sum += fresh[0] + fresh[i & 3]; } return sum; }

    /// <summary>They have readers, but none with a model.</summary>
    internal static class Others { public static int All() => Cache.Count + Shared.Count + Words.Count + Names.Length + Next(1) + (Gate is null ? 0 : 1); }
}

/// <summary>Its field has the zero with which every field begins.</summary>
public static class NeverWritten
{
    public static readonly int Number;
}

/// <summary>Its static constructor runs exactly before the first use, and only calculates.</summary>
internal sealed class Exact
{
    private static readonly int First;
    private static readonly int Second;
    private readonly int _own;

    static Exact()
    {
        First = 5;
        Second = First * First;
    }

    public Exact(int own) { _own = own; }

    public int Sum(int x) => _own + First + x;
    public static int Of(int x) => x - Second;
}

/// <summary>The same calculations with <c>double</c> and <c>decimal</c>.</summary>
internal static class StaticReals
{
    private static readonly double[] Weights = [0.5, 0.25, double.NaN, -0.0];
    private static readonly decimal[] Rates = [0.19m, 0.07m, 1m];
    private static readonly double Root = Math.Sqrt(2);
    private static readonly decimal Fee = 2.50m;

    public static double Weigh(double x, int i) => x * Weights[i & 3] + Root;
    public static decimal Tax(int i) => Rates[i & 3] + Fee;
    public static decimal OrZero(bool some, int x) => some ? new decimal(x) : decimal.Zero;
    public static bool IsPositive(decimal x) => x > decimal.Zero && x < decimal.MaxValue && x != decimal.One;
    public static double Table(int i) { double[] table = [1.5, 2.5, 3.5]; return table[i & 3]; }
}

/// <summary>Limits and tables that take a calculation with <c>BigInteger</c> or <c>decimal</c>, as programs write them down.</summary>
internal static class StaticNumbers
{
    private static readonly BigInteger Most = BigInteger.Pow(2, 256) - 1;
    private static readonly BigInteger Least = -(BigInteger.One << 255);
    private static readonly BigInteger Prime = BigInteger.Parse("00FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F", NumberStyles.HexNumber);
    private static readonly BigInteger BelowZero = BigInteger.Parse("80", NumberStyles.AllowHexSpecifier);
    private static readonly BigInteger[] Units = [1, BigInteger.Pow(10, 8), BigInteger.Pow(10, 18)];
    private static readonly BigInteger OfBytes = new(new byte[] { 1, 2, 3 });
    private static readonly byte[] Written = Prime.ToByteArray(isUnsigned: true, isBigEndian: true);
    private static readonly int Size = Most.GetByteCount(isUnsigned: true);
    private static readonly long Rest = (long)(Prime % 1_000_007);
    private static readonly BigInteger Smaller = Most < Prime ? Most : Prime;
    private static readonly decimal Rate = 1m + 0.19m;
    private static readonly decimal Rounded = Math.Round(2.345m * 3m, 2);
    private static readonly int Whole = (int)Math.Floor(Rounded * 100m);

    public static bool IsInField(BigInteger a) => a.Sign >= 0 && a < Prime;
    public static BigInteger Opposite(BigInteger a) => a.IsZero ? a : Prime - a;
    public static BigInteger Limited(BigInteger a) => BigInteger.Max(Least, BigInteger.Min(a, Most));
    public static BigInteger InUnits(BigInteger a, int unit) => a * Units[unit];
    public static BigInteger Together(BigInteger a) => a + Smaller + OfBytes + BelowZero;
    public static int ByteOfThePrime(int i) => Written[i] + Size;
    public static long Numbers(int x) => x + Rest + Whole;
    public static decimal WithTax(int x) => x * Rate + Rounded;
    public static BigInteger Mask(BigInteger a) => a & BigInteger.Parse("0ffff0000", NumberStyles.HexNumber);
}

/// <summary>A struct that a call can change.</summary>
internal struct Tally
{
    public int Number;
    public int Next() => ++Number;
    public readonly int Twice() => Number * 2;
}

internal static class RefusedStatics
{
    private static int s_count;
    public static readonly int[] Open = [1, 2, 3];
    private static readonly int[] Changed = [1, 2, 3];
    private static readonly int[] Given = [1, 2, 3];
    private static readonly int[] Sorted = [3, 1, 2];
    private static readonly int[] InAList = [3, 1, 2];
    private static readonly int[] Element = [3, 1, 2];
    private static readonly int[] PassedOn = [3, 1, 2];
    private static readonly int[] InVariable = [3, 1, 2];
    private static readonly Tally[] Tallies = [new Tally { Number = 3 }];
    private static readonly Tally[] Places = [new Tally { Number = 3 }];
    private static readonly int[] Raised = [3, 1, 2];
    private static readonly int[] Twice = [3, 1, 2];
    private static readonly int[] Target = [3, 1, 2];
    private static int[] s_kept = [];

    public static int Writable(int x) => s_count + x;
    public static void Count() => s_count++;
    public static int OfOpen(int i) => Open[i];
    public static int OfChanged(int i) => Changed[i];
    public static void Change(int i) => Changed[i] = 0;
    public static int[] OfGiven() => Given;
    public static int OfSorted(int i) => Sorted[i];
    public static void Sort() => Array.Sort(Sorted);
    public static void Keep(List<int[]> all) => all.Add(InAList);
    public static int OfAList(int i) => InAList[i];
    public static void Raise() { ref int element = ref Element[0]; element++; }
    public static int OfElement(int i) => Element[i];
    public static void Pass() => Clear(PassedOn, 1);
    private static void Clear(int[] values, int i) { int[] same = values; same[i] = 0; }
    public static int OfPassed(int i) => PassedOn[i];
    public static void Rename() { int[] same = InVariable; same[0] = 1; }
    public static int OfVariable(int i) => InVariable[i];
    public static int OfMoney() => Tallies[0].Next();
    public static int OfPlace() { ref Tally place = ref Places[0]; place.Number++; return Places[0].Number; }
    public static void Increase() => Raised[0]++;
    public static int OfRaised(int i) => Raised[i];
    public static int Keeps() => (s_kept = Twice)[0];
    public static int OfTwice(int i) => Twice[i] + s_kept.Length;
    public static void CopyInto(int[] values) => Array.Copy(values, Target, 2);
    public static int OfTarget(int i) => Target[i];
}

/// <summary>Types whose static constructor may fail, or does something else.</summary>
internal static class RefusedConstructors
{
    internal static class Parses { private static readonly int Limit = 3; private static readonly int Parsed = int.Parse("7", null); public static int Of(int x) => x + Limit; public static int OfParsed() => Parsed; }
    internal static class Divides { private static readonly int Zero = Math.Abs(0); private static readonly int Quotient = 7 / Zero; public static int Of(int x) => x + Zero + Quotient; }
    internal static class HandedOut { private static readonly int First = 1; private static readonly int Second = Raise(ref First); private static int Raise(ref int a) => ++a; public static int Of(int x) => x + First + Second; }
    internal static class HandedOutBig { private static readonly BigInteger First = 5; private static readonly bool IsDone = Clear(out First); private static bool Clear(out BigInteger a) { a = 7; return true; } public static BigInteger Of(int x) => IsDone ? First : x; }
    internal static class DividesBig { private static readonly BigInteger Quotient = BigInteger.One / BigInteger.Zero; public static BigInteger Of(int x) => x + Quotient; }
    internal static class LongNumber { private static readonly BigInteger Long = BigInteger.Pow(10, 100_000); public static BigInteger Of(int x) => x + Long; }
    internal static class FarShift { private static readonly BigInteger Long = BigInteger.One << 2_000_000_000; public static BigInteger Of(int x) => x + Long; }
    internal static class ThirdOf { private static readonly decimal Third = Math.Round(1m) / 3m; public static decimal Of(int x) => x + Third; }
    internal static class Overflows { private static readonly decimal Most = Math.Round(decimal.MaxValue) + decimal.MaxValue; public static decimal Of(int x) => x + Most; }
    internal static class Digits { private static readonly BigInteger Number = BigInteger.Parse("123", NumberStyles.Integer); public static BigInteger Of(int x) => x + Number; }
    internal static class Early { private static readonly int First = Second + 1; private static readonly int Second = 4; public static int Of(int x) => x + First + Second; }
    internal static class Here { internal static readonly int Number = There.Number + 1; public static int Of(int x) => x + Number; }
    internal static class There { internal static readonly int Number = Here.Of(1); }
    internal static class Asks { private static readonly int Number = Own(1); private static int Own(int x) => x + Other; private static readonly int Other = 3; public static int Of(int x) => x + Number; }
    internal static class Shares { private static readonly int[] One = [1, 2, 3]; private static readonly int[] Same = One; public static int Of(int i) => One[i] + Same[i]; }
    internal static class Capacity { private static readonly int Limit = 3; private static readonly List<int> Items = new(-1); public static int Of(int x) => x + Limit; public static int Count() => Items.Count; }
    internal static class Endless { private static readonly int Number = Count(); private static int Count() { int n = 0; while (n >= 0) n = (n + 1) & 7; return n; } public static int Of() => Number; }
    internal static class Again { private static readonly int Number; static Again() { Number = 1; Number = 2; } public static int Of() => Number; }
    internal static class Variable { private static readonly int First; private static readonly int Second; static Variable() { int n = Math.Abs(-2); First = n; Second = First + n; } public static int Of() => First * Second; }
    internal static class Jumps { private static readonly int First; private static readonly int Second; private static readonly int Third; static Jumps() { First = 3; if (First > 5) Second = 2; Third = 4; } public static int Of() => Second + Third; }
    internal static class OfAThread { [ThreadStatic] private static readonly int s_own; static OfAThread() => s_own = 5; internal static int Own => s_own; }
    internal static class Thread { public static int Of() => OfAThread.Own; }
    internal static class Setter { internal static void Set(out int number) => number = 7; }
    internal static class ByPlace { private static readonly int Number; private static readonly int Other; static ByPlace() { Setter.Set(out Number); Other = 4; } public static int Of() => Number + Other; }
    internal static class Of<T> { private static readonly int Number = 3; public static int Get() => Number; }

    /// <summary>`default` and a write to a field do not run the static constructor of a struct. The first call of a property does, and it fails.</summary>
    internal struct Late
    {
        internal int[] Kept;
        private static readonly int s_quotient;
        static Late() => s_quotient = 7 / int.Parse("0", null);
        internal int[] Items { readonly get => Kept; set => Kept = value; }
        internal static int Quotient => s_quotient;
    }

    internal static class LateProperty
    {
        public static int Gets(ref Late late) => late.Items.Length;
        public static void Sets(ref Late late) => late.Items = new int[3];
        public static bool IsNull(LateRecord? late) => late == null;
        public static bool IsThere(LateRecord? late) => null != late;
        public static int MadeByCompiler() { var made = new LateObject(); made.Number = 1; return made.Number; }
    }

    /// <summary>With this mark it looks like the object that the compiler makes for the variables of a lambda. That one has no static constructor.</summary>
    [System.Runtime.CompilerServices.CompilerGenerated]
    internal sealed class LateObject
    {
        internal int Number;
        private static readonly int s_quotient;
        static LateObject() => s_quotient = 7 / int.Parse("0", null);
        internal static int Quotient => s_quotient;
    }

    /// <summary>The operator of a record is a static method, so it runs the static constructor also when both sides are null.</summary>
    internal sealed record LateRecord(int Number)
    {
        private static readonly int s_quotient;
        static LateRecord() => s_quotient = 7 / int.Parse("0", null);
        internal static int Quotient => s_quotient;
    }
    internal static class Reads { public static int OfGeneric() => Of<int>.Get(); }
}

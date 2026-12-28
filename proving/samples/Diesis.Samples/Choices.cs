// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;

namespace Diesis.Samples;

/// <summary>A variable has one or another array, object, place or delegate, and a number of the input says which.</summary>
internal static class Choices
{
    public static int Either(bool first, int[] a, int[] b) => (first ? a : b)[0];
    public static int ChoiceOfPlaces(bool first, int a, int b) { ref int x = ref first ? ref a : ref b; return x; }
    public static int OneOfTwo(int[] values, bool fresh) { Span<int> one = values; if (fresh) one = new int[4]; one[0] = 5; return values[0]; }
    public static int NewOrBelow(bool below, int amount) { Tariff tariff = new() { Base = 2 }; if (below) tariff = new NightTariff(); return tariff.Price(amount); }
    public static int Method(int x, bool up) { Func<int, int> f = up ? y => y + 1 : y => y - 1; return f(x); }

    public static int WritesToAPlace(bool first, int a, int b)
    {
        ref int x = ref first ? ref a : ref b;
        x += 5;
        b *= 2;
        return a * 1000 + b * 10 + x;
    }

    /// <summary>The caller can hand over one variable twice, so the model asks for two.</summary>
    public static void ByReference(bool first, ref int a, ref int b) { (first ? ref a : ref b) += 7; }

    public static int WritesToAnArray(bool first, int[] a, int[] b, int value)
    {
        int[] one = first ? a : b;
        one[0] += value;
        return a[0] * 3 + b[0];
    }

    /// <summary>What was asked of the first array before the choice still holds after it.</summary>
    public static int NewOrGiven(int[] values, bool isNew)
    {
        int before = values.Length > 1 ? values[1] : -1;
        int[] row = isNew ? new int[3] : values;
        row[1] = 9;
        return values[1] * 10 + before;
    }

    public static int InALoop(int[] a, int[] b, int way)
    {
        int sum = 0;
        for (int i = 0; i < a.Length && i < b.Length; i++)
        {
            int[] one = (way >> i & 1) == 0 ? a : b;
            sum = sum * 7 + one[i];
        }
        return sum;
    }

    public static void WritesInALoop(int[] values, int[] others, bool isOther)
    {
        int[] one = isOther ? others : values;
        for (int i = 0; i < one.Length; i++) one[i] = one[i] * 2 + values.Length;
    }

    /// <summary>The larger one is the first.</summary>
    public static int Ordered(Limits a, Limits b)
    {
        ref Limits low = ref a;
        ref Limits high = ref b;
        if (a.Low > b.Low)
        {
            low = ref b;
            high = ref a;
        }
        low.High++;
        return high.Low - low.Low + a.High * 2 + b.High;
    }

    public static int OfObjects(Barrel one, Barrel other, bool first, int amount)
    {
        Barrel tank = first ? one : other;
        tank.Level += amount;
        return one.Level * 2 - other.Level;
    }

    public static int AfterAnEffect(int[] a, int[] b, int x) => (x++ > 0 && x++ > 5 ? a : b)[0] + x;

    public static int OrNothing(int[] values, int way)
    {
        int[]? one = way == 0 ? null : way == 1 ? values : new int[2];
        return one![0] + way;
    }

    public static int Caught(int[] a, int[] b, bool first, int i)
    {
        int[] one = first ? a : b;
        try
        {
            return one[i] + 1;
        }
        catch (IndexOutOfRangeException)
        {
            return one.Length;
        }
    }

    /// <summary>The delegate has a number of its own.</summary>
    public static int WithANumber(int x, int by, bool up)
    {
        Func<int, int> f = up ? y => y + by : y => y * by;
        return f(x) + f(1);
    }

    public static int FourWays(int[] a, int[] b, int way) { int[] one = (way & 1) == 0 ? a : b, two = (way & 2) == 0 ? a : b; return one[0] * 3 + two[1]; }

    public static int OfASpan(int[] values, bool isBack)
    {
        ReadOnlySpan<int> all = values;
        ReadOnlySpan<int> part = isBack && all.Length > 1 ? all.Slice(1) : all;
        int sum = 0;
        for (int i = 0; i < part.Length; i++) sum = sum * 3 + part[i];
        return sum;
    }

    public static int LengthOfOneOfMany(int way) => NamesOfNumbers.Of(way).Length;
    public static char LastOfOneOfMany(int way) { ReadOnlySpan<char> name = NamesOfNumbers.Of(way); return name[^1]; }

    public static int OfNumbers(int i, bool isLeap)
    {
        ReadOnlySpan<int> days = isLeap ? [0, 31, 60, 91] : [0, 31, 59, 90];
        return days[i & 3];
    }
}

/// <summary>Each of many ways ends at once.</summary>
internal static class NamesOfNumbers
{
    public static ReadOnlySpan<char> Of(int n) => n switch { 0 => "a0", 1 => "b1", 2 => "c2", 3 => "d3", 4 => "e4", 5 => "f5", 6 => "g6", 7 => "h7", 8 => "i8", 9 => "j9", 10 => "k10", 11 => "l11", 12 => "m12", 13 => "n13", 14 => "o14", 15 => "p15", 16 => "q16", 17 => "r17", 18 => "s18", 19 => "t19", _ => "none" };
}

/// <summary>An array that may be missing, read through a span.</summary>
internal sealed class Spares(int count)
{
    private readonly int[]? _data = new int[count & 7];

    public int Second() { ReadOnlySpan<int> all = _data; return all.Length > 1 ? all[1] : -1; }
    public int Sum() { int sum = 0; foreach (int one in _data.AsSpan()) sum += one; return sum; }
}

internal struct Limits
{
    public int Low, High;
}

internal sealed class Barrel
{
    public int Level;
}

internal static class RefusedChoices
{
    /// <summary>Thirty-two ways, and what follows would have to be written for each of them.</summary>
    public static int TooMany(int[] a, int[] b, int way)
    {
        int[] one = (way & 1) == 0 ? a : b, two = (way & 2) == 0 ? a : b, three = (way & 4) == 0 ? a : b, four = (way & 8) == 0 ? a : b, five = (way & 16) == 0 ? a : b;
        return one[0] + two[0] * 2 + three[0] * 3 + four[0] * 5 + five[0] * 7;
    }

    public static int ChangesInALoop(int[] a, int[] b, int n)
    {
        int[] one = a;
        int sum = 0;
        for (int i = 0; i < (n & 7); i++)
        {
            sum += one[0];
            one = b;
        }
        return sum;
    }
}

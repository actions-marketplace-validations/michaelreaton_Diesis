// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;

namespace Diesis.Samples;

internal sealed class Bucket
{
    public int Water;
    public int Spare;
}

internal sealed class Yoke
{
    public Bucket Left = new();
    public Bucket Right = new();
    public int[] Marks = [];
    public int[] Others = [];

    public int Pour(bool isLeft, int amount)
    {
        Bucket one = isLeft ? Left : Right;
        one.Water += amount;
        return Left.Water * 3 - Right.Water;
    }

    public int Mark(bool isFirst, int value)
    {
        int[] one = isFirst ? Marks : Others;
        one[0] = value;
        return Marks[0] + Others[0] * 5;
    }

    public void MakeNew(bool isShort, int value)
    {
        Marks = isShort ? new int[1] : new int[3];
        Marks[0] = value;
    }

    /// <summary>The new array gets a second name first.</summary>
    public int MakeNewWithAName(bool isShort, int value)
    {
        int[] made = isShort ? new int[1] : new int[3];
        Marks = made;
        made[0] = value;
        return Marks[0];
    }

    public int TakeOver(bool isOther, int value)
    {
        int[] one = isOther ? Others : new int[2];
        Marks = one;
        one[0] = value;
        return Others.Length > 0 ? Others[0] : -1;
    }

    public void KeepWhatIsGiven(int[] a, int[] b, bool first) => Marks = first ? a : b;

    /// <summary>The field gets another array after the choice. The variable still has the one from before.</summary>
    public int ReplacedLater(bool isFirst)
    {
        int[] one = isFirst ? Marks : Others;
        Marks = new int[4];
        one[0] = 7;
        return Marks[0] * 10 + one.Length;
    }
}

/// <summary>A choice between places, followed by whatever makes two names of one place matter.</summary>
internal static class AwkwardChoices
{
    private static void Add(int[] to, int value) => to[0] += value;
    private static int AddAndRead(int[] to, int[] from, int value) { to[0] += value; return from[0]; }
    private static void Raise(ref int place) => place++;
    private static void Fill(Bucket bucket, int water) { bucket.Water = water; bucket.Spare++; }

    public static int SameOnBothWays(int[] a, bool first) { int[] one = first ? a : a; one[0] = 4; return a[0]; }
    public static int WithBothTheSame(int[] a, bool first) => Choices.WritesToAnArray(first, a, a, 5);
    public static int WithNewOnes(int n, bool first) { int[] a = [n], b = [n + 1]; return Choices.WritesToAnArray(first, a, b, 5) + a[0] * 7; }

    public static int WritesInEachRound(int[] a, int[] b, int n)
    {
        for (int i = 0; i < (n & 7); i++)
        {
            int[] one = (i & 1) == 0 ? a : b;
            one[0] += i;
            b[0] ^= a[0];
        }
        return a[0] - b[0];
    }

    public static int CalleeWrites(int[] a, int[] b, bool first) { Add(first ? a : b, 5); return a[0] * 3 + b[0]; }
    public static int CalleeReadsTheOther(int[] a, int[] b, bool first) => AddAndRead(first ? a : b, b, 3);
    public static int CalleeGetsNewOnes(int n, bool first) { int[] a = [n], b = [3]; return AddAndRead(first ? a : b, b, 3) + a[0]; }
    public static int CalleeRaises(int a, int b, bool first) { Raise(ref first ? ref a : ref b); return a * 100 + b; }
    public static int CalleeFills(Bucket a, Bucket b, bool first) { Fill(first ? a : b, 9); return a.Water + b.Spare; }

    public static int BothTurned(int[] a, int[] b, bool first)
    {
        int[] one = first ? a : b, other = first ? b : a;
        one[0] = 1;
        other[0] = 2;
        return a[0] * 10 + b[0];
    }

    public static int TwoFields(Bucket bucket, bool isWater)
    {
        ref int place = ref isWater ? ref bucket.Water : ref bucket.Spare;
        bucket.Water = 3;
        place += 4;
        bucket.Spare *= 2;
        return place;
    }

    public static int TwoElements(int[] values, int i, bool isFirst)
    {
        ref int place = ref isFirst ? ref values[0] : ref values[i];
        values[0] = 5;
        place += 2;
        i = 0;
        return values[i] * 10 + place;
    }

    public static int WritesBeforeItFails(int[] a, int[] b, bool first, int i)
    {
        int[] one = first ? a : b;
        try
        {
            one[0] = 8;
            one[i] = 9;
        }
        catch (IndexOutOfRangeException)
        {
            b[0]++;
        }
        return a[0];
    }

    public static int OfLists(List<int> a, bool isNew, int value)
    {
        List<int> one = isNew ? new List<int>() : a;
        one.Add(value);
        one.Add(value + 1);
        return a.Count * 10 + one.Count;
    }

    public static int VariableChangedLater(int n, bool first)
    {
        int kept = n;
        Func<int> f = first ? () => kept : () => kept * 2;
        kept += 5;
        return f() + kept;
    }

    public static int DelegateThatWrites(int n, bool first)
    {
        int kept = n;
        Action f = first ? () => kept++ : () => kept *= 3;
        f();
        f();
        return kept;
    }

    public static int OfAPart(int[] values, bool isPart) { Span<int> one = isPart ? values.AsSpan(1) : values; one[0] = 5; return values[1]; }

    public static int ParameterChanged(int[] a, int[] b, bool isOther) { if (isOther) a = b; a[0] = 1; return b[0]; }

    public static int FourWays(int[] a, int[] b, int way)
    {
        int[] one = (way & 1) == 0 ? a : b, two = (way & 2) == 0 ? a : b;
        one[0] = 3;
        two[0] += one[0];
        return a[0] * 10 + b[0];
    }

    public static int OverALoop(int[] a, int[] b, bool first, int n)
    {
        int[] one = first ? a : b;
        for (int i = 0; i < (n & 7); i++)
        {
            one[0] += b[0];
            a[0]--;
        }
        return one[0];
    }

    public static int IntoAnother(int[] a, int[] b, bool first, bool isFirst)
    {
        int[] one = first ? a : b;
        int[] two = isFirst ? one : a;
        two[0] = 6;
        return one[0] + b[0];
    }

    public static int[] GivenBack(int[] a, bool isNew) { int[] one = isNew ? new int[1] : a; one[0] = 2; return one; }

    public static int IntoAnArrayOfArrays(int n, bool first)
    {
        int[] a = [n], b = [n * 2];
        int[][] all = [first ? a : b];
        all[0][0] = 9;
        return a[0] * 100 + b[0];
    }

    public static int OfStructs(Money a, Money b, bool first)
    {
        ref Money one = ref first ? ref a : ref b;
        Money copy = one;
        one.Amount = 5;
        return copy.Amount + a.Amount * 3 + b.Amount * 7;
    }

    public static int NewBucketOrGiven(Bucket given, bool isNew)
    {
        Bucket one = isNew ? new Bucket { Spare = 4 } : given;
        one.Water = 6;
        given.Spare += one.Water;
        return one.Spare;
    }

    public static int GotoAfterAChoice(int[] a, int[] b, bool first, int n)
    {
        int[] one = first ? a : b;
        n &= 7;
        if (n > 3) goto middle;
    top:
        one[0] += 2;
    middle:
        b[0] ^= n;
        if (n-- > 0) goto top;
        return a[0] + one[0];
    }

    /// <summary>The one that is not chosen is null on one of the ways.</summary>
    public static int WithNull(int[]? a, int[] b, bool first)
    {
        int[]? one = first ? a : b;
        if (one == null) return -1;
        one[0] = 3;
        return b[0];
    }

    /// <summary>What comes back is new or the one that went in.</summary>
    public static int UsesWhatComesBack(int[] a, bool isNew) { int[] one = GivenBack(a, isNew); one[0] = 7; return a[0]; }
    public static int ReadsWhatComesBack(int[] a, bool isNew) { int[] one = GivenBack(a, isNew); a[0] = 7; return one[0]; }
    public static int OfTwoTariffs(Tariff a, Tariff b, bool first, int amount) => (first ? a : b).Price(amount);
    public static int OfTwoNewTariffs(bool isNight, int amount) { Tariff one = isNight ? new NightTariff() : new Tariff { Base = 3 }; int price = one.Price(amount); one.Base++; return price * 100 + one.Price(amount); }
    public static int OnTheStack(int n, bool isShort) { Span<int> one = isShort ? stackalloc int[2] : new int[3]; one[1] = n; return one[1] + one.Length + one[0]; }
    public static int ToADelegate(int[] a, int[] b, bool first) { Func<int[], int> f = x => x[0]++; return f(first ? a : b) + a[0]; }
    public static int DelegateOfAnArray(bool first, int n) { int[] a = [n], b = [n * 2]; int[] one = first ? a : b; Func<int> f = () => one[0]; a[0] = 50; b[0]++; return f(); }
    public static int DelegateOfAnObject(Bucket a, Bucket b, bool first) { Bucket one = first ? a : b; Func<int> f = () => one.Water; a.Water = 5; return f(); }

    /// <summary>The field that one of them has is the other one's.</summary>
    public static int WholeOrPart(Yoke yoke, bool isLeft) { Bucket one = isLeft ? yoke.Left : new Bucket(); yoke.Left = new Bucket { Water = 40 }; one.Water++; return yoke.Left.Water + one.Water; }

    public static int InTwoLoops(int[] a, int[] b, int n)
    {
        int sum = 0;
        for (int i = 0; i < (n & 3); i++)
        {
            int[] one = i == 1 ? a : b;
            for (int j = 0; j < one.Length; j++)
            {
                one[j] += i;
                sum += a.Length > j ? a[j] : 0;
            }
        }
        return sum;
    }

    public static int ByCondition(int[]? a, int[] b) { (a ?? b)[0] = 4; return b[0] + (a?.Length ?? -1); }
}

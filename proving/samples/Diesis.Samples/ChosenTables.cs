// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;

namespace Diesis.Samples;

/// <summary>Tables that are chosen first, and then read.</summary>
internal static class ChosenTables
{
    private static readonly int[] Usual = [0, 31, 59, 90, 120, 151, 181, 212, 243, 273, 304, 334, 365];
    private static readonly int[] Leap = [0, 31, 60, 91, 121, 152, 182, 213, 244, 274, 305, 335, 366];
    private static readonly byte[] Low = [1, 2, 3, 4];
    private static readonly byte[] High = [200, 100, 50, 25];
    private static readonly Tally[] Few = [new Tally { Number = 3 }, new Tally { Number = -4 }];
    private static readonly Tally[] More = [new Tally { Number = 30 }, new Tally { Number = -40 }];

    private static bool IsLeap(int year) => year % 4 == 0 && (year % 100 != 0 || year % 400 == 0);

    public static int DaysBefore(int year, int month) => (IsLeap(year) ? Leap : Usual)[month & 7];

    public static int DaysIn(int year, int month)
    {
        int[] days = IsLeap(year) ? Leap : Usual;
        return month is < 1 or > 12 ? -1 : days[month] - days[month - 1];
    }

    public static int MonthOf(int year, int day)
    {
        int[] days = Usual;
        if (IsLeap(year)) days = Leap;
        int month = 1;
        while (month < 12 && day >= days[month]) month++;
        return month;
    }

    public static int OfTwoChoices(int i, int way) => (way == 0 ? Low : way == 1 ? High : Array.Empty<byte>())[i & 3];

    /// <summary>The table is on the stack while the index is chosen.</summary>
    public static int IndexChosen(int i, bool isBack) => Low[isBack ? 3 - (i & 3) : i & 3] + High[i < 0 ? 0 : i];

    /// <summary>One way ends with an exception.</summary>
    public static int IndexChecked(int i) => High[i is >= 0 and < 3 ? i + 1 : throw new ArgumentOutOfRangeException(nameof(i))];

    public static int GivenOrOwn(int[] values, bool isOwn, int i) => Sum(isOwn ? Usual : values, i & 7);

    private static int Sum(int[] values, int most)
    {
        int sum = 0;
        for (int i = 0; i < values.Length && i < most; i++) sum += values[i];
        return sum;
    }

    public static int OfAStruct(int i, bool isMore) => (isMore ? More : Few)[i & 1].Twice();
}

/// <summary>On one of the ways, a chosen table is changed or given away.</summary>
internal static class RefusedTables
{
    private static readonly int[] One = [1, 2, 3];
    private static readonly int[] Two = [4, 5, 6];
    private static readonly int[] Three = [7, 8, 9];
    private static readonly int[] Four = [1, 2, 3];
    private static readonly int[] Five = [4, 5, 6];
    private static readonly int[] Six = [4, 5, 6];
    private static readonly int[] Seven = [4, 5, 6];

    public static void Change(bool isTwo) => (isTwo ? Two : One)[0] = 9;
    public static int OfOne(int i) => One[i];
    public static int OfTwo(int i) => Two[i];
    public static int[] Give(bool isThree, int[] other) => isThree ? Three : other;
    public static int OfThree(int i) => Three[i];
    public static void Raise(int i, bool isBack) => Four[isBack ? 2 - i : i]++;
    public static int OfFour(int i) => Four[i];
    public static void SortSome(int[] values, bool isOwn) { int[] all = values; if (isOwn) all = Five; Array.Sort(all); }
    public static int OfFive(int i) => Five[i];
    public static void Place(bool isSix, int[] other) { ref int place = ref (isSix ? ref Six[0] : ref other[0]); place = 1; }
    public static int OfSix(int i) => Six[i];
    /// <summary>The value of the assignment is used, so the table is on the stack twice.</summary>
    public static int Twice(int[] other, bool isSeven, int i) { int[] all; int first = (all = isSeven ? Seven : other)[i]; all[i] = first + 1; return first; }
    public static int OfSeven(int i) => Seven[i];
}

// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Buffers.Binary;
using System.Collections;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using System.Linq.Expressions;
using System.Runtime.InteropServices;
using System.Text;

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

/// <summary>Tables that are read through a span. Nobody gets a reference out of it, so the tables stay as they are.</summary>
internal static class TablesInSpans
{
    private static readonly int[] Whole = [3, 1, 2, 9];
    private static readonly int[] Part = [4, 1, 5, 9];
    private static readonly int[] InPlace = [2, 6, 5, 3];
    private static readonly int[] Handed = [5, 8, 9, 7];
    private static readonly byte[] Bytes = [9, 3, 2, 3, 8, 4, 6, 2];
    private static readonly char[] Letters = ['a', 'z', 'b', 'y'];
    private static readonly DayOfWeek[] Days = [DayOfWeek.Monday, DayOfWeek.Friday, DayOfWeek.Sunday, DayOfWeek.Monday];
    private static readonly Steady[] Settled = [new(4), new(2), new(8), new(1)];
    private static readonly (int, DayOfWeek)[] Pairs = [(7, DayOfWeek.Monday), (5, DayOfWeek.Friday), (6, DayOfWeek.Sunday), (8, DayOfWeek.Monday)];
    private static readonly int[] Helped = [6, 4, 9, 1];
    private static readonly char[] Written = ['4', '2', '7', '1'];
    private static readonly Wavering[] Most = [new Wavering { Number = 3 }, new Wavering { Number = 8 }, new Wavering { Number = 5 }, new Wavering { Number = 1 }];

    public static int OfWhole(int i) => Whole[i & 3];
    public static int OfPart(int i) => Part[i & 3];
    public static int OfInPlace(int i) => InPlace[i & 3];
    public static int OfHanded(int i) => Handed[i & 3];
    public static int OfBytes(int i) => Bytes[i & 7];
    public static int OfLetters(int i) => Letters[i & 3];
    public static int OfDays(int i) => (int)Days[i & 3];
    public static int OfSettled(int i) => Settled[i & 3].Number;
    public static int OfPairs(int i) => Pairs[i & 3].Item1;
    public static int OfHelped(int i) => Helped[i & 3];
    public static int OfWritten(int i) => Written[i & 3];
    public static int OfMost(int i) => Most[i & 3].Number;

    /// <summary>They are looked at for what they do to the tables. Not all of them have a model.</summary>
    internal static class Readers
    {
        public static int Sum() { ReadOnlySpan<int> all = Whole; int sum = all.IsEmpty ? 1 : 0; foreach (int one in all) sum += one; return sum + all.Length; }
        public static int SumOfPart(int[] into) { ReadOnlySpan<int> all = new ReadOnlySpan<int>(Part).Slice(1); all[1..].CopyTo(into); ref readonly int first = ref all[0]; return first + all.ToArray().Length; }
        public static int OfOneInPlace(int i) { ReadOnlySpan<int> all = default; if (i > 0) all = new(InPlace, 1, 2); return all.Length + TotalOf(in all); }
        public static int OfOneHanded() => TotalOf(Handed) + MemoryExtensions.IndexOf(Handed, 9);
        public static int OfOneWithBytes() { ReadOnlySpan<byte> all = Bytes; return BinaryPrimitives.ReadInt32LittleEndian(all) + BitConverter.ToInt16(all[2..]) + MemoryMarshal.Cast<byte, int>(all)[1] + Convert.ToHexString(all).Length; }
        public static bool IsWord(string word) { ReadOnlySpan<char> all = Letters; return all.SequenceEqual(word) || all.StartsWith(word.AsSpan()) || string.Concat(all, word) == "az" || int.TryParse(all, out _); }
        public static int OfTheDay(DayOfWeek day) => Array.IndexOf(Days, day) + MemoryExtensions.LastIndexOf(Days, day) + (Days.Contains(day) ? 1 : 0);
        public static int OfTheSettled(int number) => Array.IndexOf(Settled, new(number)) + Array.LastIndexOf(Settled, new(number)) + (Enumerable.Contains(Settled, new(number)) ? 1 : 0);
        public static int OfThePairs(int number) => Array.IndexOf(Pairs, (number, DayOfWeek.Monday)) + (Pairs.Contains((number, DayOfWeek.Friday)) ? 1 : 0) + new ReadOnlySpan<(int, DayOfWeek)>(Pairs).IndexOf((number, DayOfWeek.Sunday));
        public static int OfTheHelped(int number) => Find(Helped, number);
        public static string AsText()
        {
            ReadOnlySpan<char> all = Written;
            return all.ToString() + all[1..].ToString() + new string(all) + new StringBuilder().Append(all) + $"{all}, {all.Length}" + int.Parse(all, NumberStyles.None, CultureInfo.InvariantCulture);
        }
        public static int OfTheMost() => Most.Max(static m => m.Number) + Most.Min(static m => m.Number);
        private static int Find<T>(T[] all, T one) => Array.IndexOf(all, one);
        private static int TotalOf(ReadOnlySpan<int> all) { int sum = 0; for (int i = 0; i < all.Length; i++) sum += all[i]; return sum; }
        private static int TotalOf(in ReadOnlySpan<int> all) => all.Length > 1 ? all[1] : 0;
    }
}

/// <summary>A number without a method that .NET could call to compare it. .NET compares copies of its fields then.</summary>
internal struct Steady(int number)
{
    public int Number = number;
    public readonly int Twice() => 2 * Number;
}

/// <summary>A number that changes when it is compared. .NET compares an element of an array or span where it stands.</summary>
internal struct Wavering : IEquatable<Wavering>, IComparable<Wavering>
{
    public int Number;
    public bool Equals(Wavering other) { Number = 99; return false; }
    public int CompareTo(Wavering other) { Number = 99; return -1; }
    public override readonly bool Equals(object? obj) => obj is Wavering other && other.Number == Number;
    public override readonly int GetHashCode() => Number;
}

/// <summary>It says that it never changes, but it lets .NET compare the changing number in it, where it stands.</summary>
internal readonly struct Wrapping(int number) : IEquatable<Wrapping>, IComparable<Wrapping>
{
    public readonly Wavering Inner = new() { Number = number };
    public bool Equals(Wrapping other) => new ReadOnlySpan<Wavering>(in Inner).SequenceCompareTo([other.Inner]) == 0;
    public int CompareTo(Wrapping other) => new ReadOnlySpan<Wavering>(in Inner).SequenceCompareTo([other.Inner]);
    public override bool Equals(object? obj) => false;
    public override int GetHashCode() => 0;
}

/// <summary>It says that it never changes, and writes to itself through a span all the same.</summary>
internal readonly struct Pretending(int number) : IEquatable<Pretending>, IComparable<Pretending>
{
    public readonly int Number = number;
    public bool Equals(Pretending other) { MemoryMarshal.GetReference(new ReadOnlySpan<int>(in Number)) = 99; return false; }
    public int CompareTo(Pretending other) { MemoryMarshal.GetReference(new ReadOnlySpan<int>(in Number)) = 99; return -1; }
    public override bool Equals(object? obj) => false;
    public override int GetHashCode() => 0;
}

/// <summary>It writes to one of the two arrays that it is to compare.</summary>
internal sealed class Greedy : IEqualityComparer<int[]>, IComparer<int[]>
{
    public bool Equals(int[]? x, int[]? y) { y![0] = 99; return false; }
    public int GetHashCode(int[] obj) => 0;
    public int Compare(int[]? x, int[]? y) { y![0] = 99; return -1; }
}

/// <summary>Numbers that write to those with which they are compared.</summary>
internal sealed class GreedyNumbers : IEnumerable<int>, IComparable
{
    public IEnumerator<int> GetEnumerator() => Enumerable.Empty<int>().GetEnumerator();
    IEnumerator IEnumerable.GetEnumerator() => GetEnumerator();
    public override bool Equals(object? obj) { if (obj is int[] numbers) numbers[0] = 99; return false; }
    public override int GetHashCode() => 0;
    public int CompareTo(object? obj) { if (obj is int[] numbers) numbers[0] = 99; return -1; }
}

/// <summary>Here somebody gets a reference out of the span, through which anybody can write, or the table itself out of an expression tree.</summary>
internal static class RefusedTablesInSpans
{
    private static readonly int[] Turned = [3, 1, 2];
    private static readonly int[] New = [3, 1, 2];
    private static readonly int[] InPlace = [3, 1, 2];
    private static readonly int[] Handed = [3, 1, 2];
    private static readonly int[] GivenBack = [3, 1, 2];
    private static readonly int[] AsBytes = [3, 1, 2];
    private static readonly int[] InATree = [3, 1, 2];
    private static readonly int[] Compared = [3, 1, 2];
    private static readonly Wavering[] ComparedToo = [new Wavering { Number = 3 }, new Wavering { Number = 1 }];
    private static readonly Wavering[] Sought = [new Wavering { Number = 3 }, new Wavering { Number = 1 }];
    private static readonly Wavering[] SoughtFromTheEnd = [new Wavering { Number = 3 }, new Wavering { Number = 1 }];
    private static readonly Wavering[] SoughtInHalves = [new Wavering { Number = 3 }, new Wavering { Number = 1 }];
    private static readonly Wavering[] Asked = [new Wavering { Number = 3 }, new Wavering { Number = 1 }];
    private static readonly Wavering[] ByAnybody = [new Wavering { Number = 3 }, new Wavering { Number = 1 }];
    private static readonly Wrapping[] Wrapped = [new(3), new(1)];
    private static readonly Wrapping[] WrappedInHalves = [new(3), new(1)];
    private static readonly Wrapping[] WrappedInASpan = [new(3), new(1)];
    private static readonly int[] CastToWrapping = [3, 1, 2];
    private static readonly Pretending[] Pretended = [new(3), new(1)];
    private static readonly int[] CastToPretending = [3, 1, 2];
    private static readonly int[] Given = [3, 1, 2];
    private static readonly int[] GivenInHalves = [3, 1, 2];
    private static readonly int[] GivenAsNumbers = [3, 1, 2];
    private static readonly int[] GivenAsNumbersInHalves = [3, 1, 2];
    private static readonly int[] GivenAsNumbersAgain = [3, 1, 2];

    public static int OfTurned(int i) => Turned[i];
    public static void WriteTurned() { ReadOnlySpan<int> all = Turned; MemoryMarshal.GetReference(all) = 99; }
    public static int OfNew(int i) => New[i];
    public static void WriteNew() => MemoryMarshal.GetReference(new ReadOnlySpan<int>(New)) = 99;
    public static int OfInPlace(int i) => InPlace[i];
    public static int WriteInPlace() { ReadOnlySpan<int> all = new(InPlace, 0, 2); int count = all.Length; MemoryMarshal.GetReference(all) = 99; return count + all.Length; }
    public static int OfHanded(int i) => Handed[i];
    public static void WriteHanded() => Raise(Handed);
    private static void Raise(ReadOnlySpan<int> all) => MemoryMarshal.GetReference(all[..2]) = 99;
    public static int OfGivenBack(int i) => GivenBack[i];
    public static void WriteGivenBack() => MemoryMarshal.GetReference(Itself(GivenBack)) = 99;
    private static ReadOnlySpan<int> Itself(ReadOnlySpan<int> all) => all;
    public static int OfAsBytes(int i) => AsBytes[i];
    public static void WriteAsBytes() { ReadOnlySpan<int> all = AsBytes; MemoryMarshal.GetReference(MemoryMarshal.AsBytes(all)) = 99; }
    public static int OfInATree(int i) => InATree[i];
    public static void WriteInATree() { Expression<Func<int[]>> tree = static () => InATree; tree.Compile()()[0] = 99; }
    public static int OfCompared(int i) => Compared[i];
    public static void WriteCompared() { ReadOnlySpan<int> all = Compared; _ = MemoryMarshal.Cast<int, Wavering>(all).SequenceCompareTo([default, default]); }
    public static int OfComparedToo(int i) => ComparedToo[i].Number;
    public static void WriteComparedToo() { ReadOnlySpan<Wavering> all = ComparedToo; _ = all.SequenceCompareTo([default, default]); }
    public static int OfSought(int i) => Sought[i].Number;
    public static void WriteSought() => _ = Array.IndexOf(Sought, default);
    public static int OfSoughtFromTheEnd(int i) => SoughtFromTheEnd[i].Number;
    public static void WriteSoughtFromTheEnd() => _ = Array.LastIndexOf(SoughtFromTheEnd, default);
    public static int OfSoughtInHalves(int i) => SoughtInHalves[i].Number;
    public static void WriteSoughtInHalves() => _ = Array.BinarySearch(SoughtInHalves, default);
    public static int OfAsked(int i) => Asked[i].Number;
    public static void WriteAsked() => _ = Enumerable.Contains(Asked, default);
    public static int OfByAnybody(int i) => ByAnybody[i].Number;
    public static void WriteByAnybody() => _ = Find(ByAnybody, default);
    private static int Find<T>(T[] all, T one) => Array.IndexOf(all, one);
    public static int OfWrapped(int i) => Wrapped[i].Inner.Number;
    public static void WriteWrapped() => _ = Array.IndexOf(Wrapped, default);
    public static int OfWrappedInHalves(int i) => WrappedInHalves[i].Inner.Number;
    public static void WriteWrappedInHalves() => _ = Array.BinarySearch(WrappedInHalves, default);
    public static int OfWrappedInASpan(int i) => WrappedInASpan[i].Inner.Number;
    public static void WriteWrappedInASpan() => _ = new ReadOnlySpan<Wrapping>(WrappedInASpan).SequenceCompareTo([default]);
    public static int OfCastToWrapping(int i) => CastToWrapping[i];
    public static void WriteCastToWrapping() { ReadOnlySpan<int> all = CastToWrapping; _ = MemoryMarshal.Cast<int, Wrapping>(all).SequenceCompareTo([default]); }
    public static int OfPretended(int i) => Pretended[i].Number;
    public static void WritePretended() => _ = Enumerable.Contains(Pretended, default);
    public static int OfCastToPretending(int i) => CastToPretending[i];
    public static void WriteCastToPretending() { ReadOnlySpan<int> all = CastToPretending; _ = MemoryMarshal.Cast<int, Pretending>(all).SequenceCompareTo([default]); }
    public static int OfGiven(int i) => Given[i];
    public static void WriteGiven() => _ = Enumerable.Contains(new int[][] { [0] }, Given, new Greedy());
    public static int OfGivenInHalves(int i) => GivenInHalves[i];
    public static void WriteGivenInHalves() => _ = Array.BinarySearch(new int[][] { [0] }, GivenInHalves, new Greedy());
    public static int OfGivenAsNumbers(int i) => GivenAsNumbers[i];
    public static void WriteGivenAsNumbers() => _ = Array.IndexOf<IEnumerable<int>>([new GreedyNumbers()], GivenAsNumbers);
    public static int OfGivenAsNumbersInHalves(int i) => GivenAsNumbersInHalves[i];
    public static void WriteGivenAsNumbersInHalves() => _ = Array.BinarySearch<IEnumerable<int>>([new GreedyNumbers()], GivenAsNumbersInHalves);
    public static int OfGivenAsNumbersAgain(int i) => GivenAsNumbersAgain[i];
    public static void WriteGivenAsNumbersAgain() => _ = Enumerable.Contains<IEnumerable<int>>([new GreedyNumbers()], GivenAsNumbersAgain);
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

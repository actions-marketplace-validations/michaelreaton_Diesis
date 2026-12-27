// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;

namespace Diesis.Samples;

internal readonly struct Line(int price, int count)
{
    public int Price { get; } = price;
    public int Count { get; } = count;
}

/// <summary>An object that never changes.</summary>
internal sealed class Deal(int price, bool isOpen)
{
    public int Price { get; } = price;
    public bool IsOpen { get; } = isOpen;
}

internal sealed class Cart
{
    private readonly List<Line> _lines = [];
    private int _limit;

    public int Total() => _lines.Sum(l => l.Price * l.Count);
    public int Large() => _lines.Count(l => l.Price > _limit);
    public void Raise(int by) { if (_lines.Any(l => l.Count < 0)) throw new InvalidOperationException(); _limit += by; }
}

/// <summary>LINQ over arrays and lists, as people write it in calculations.</summary>
internal static class Queries
{
    // ---- one method ----
    public static int Added(int[] values) => values.Sum(x => x);
    public static int AddedOfAList(List<int> values) => values.Sum(x => x);
    public static long AddedLong(int[] values) => values.Sum(x => (long)x);
    public static int HowMany(int[] values) { IEnumerable<int> all = values; return all.Count() + values.Count(x => x > 0); }
    public static bool HasSome(List<int> values) { IEnumerable<int> all = values; return all.Any(); }
    public static bool HasNegative(int[] values) => values.Any(x => x < 0);
    public static bool AllPositive(List<int> values) => values.All(x => x > 0);
    public static int Largest(int[] values) => values.Max();
    public static long LargestLong(List<long> values) => values.Max();
    public static int Smallest(List<int> values) => values.Min();
    public static int LargestOf(int[] values, int with) => values.Max(x => x ^ with);
    public static int FirstOne(int[] values) => values.First();
    public static int FirstAbove(int[] values, int limit) => values.First(x => x > limit);
    public static int FirstAboveOrZero(List<int> values, int limit) => values.FirstOrDefault(x => x > limit);
    public static int[] Copied(List<int> values) => values.ToArray();
    public static int ThreeAdded(int a, int b, int c) => new[] { a, b, c }.Sum();

    // ---- several, one after the other ----
    public static int PositiveSum(int[] values) => values.Where(x => x > 0).Sum();
    public static int PositiveSumOfAList(List<int> values) => values.Where(x => x > 0).Sum();
    public static int LargestSquareBelow(int[] values, int limit) => values.Where(x => x < limit).Select(x => x * x).Max();
    public static int SmallestLeft(List<int> values, int limit) => values.Select(x => x % 100).Where(x => x > limit).Min();
    public static int WorthOf(List<Line> lines) => lines.Select(l => l.Price * l.Count).Sum();
    public static int WorthOfLarge(Line[] lines, int least) => lines.Where(l => l.Count >= least).Select(l => l.Price * l.Count).Where(w => w != 0).Sum();
    public static int OpenOffers(List<Deal> offers) => offers.Where(o => o.IsOpen).Sum(o => o.Price);
    public static int CountTwice(int[] values) => values.Where(x => x > 0).Where(x => x < 1000).Count();
    public static int CountSelected(int[] values) => values.Select(x => 100 / x).Count();
    public static int[] Doubled(int[] values) => values.Select(x => x * 2).ToArray();
    public static List<int> Odd(int[] values) => values.Where(x => (x & 1) != 0).ToList();
    public static int[] OddOfAList(List<int> values) => values.Where(x => (x & 1) != 0).Select(x => x >> 1).ToArray();
    public static bool AnyLeft(int[] values, int by) => values.Where(x => x > 0).Select(x => x / by).Any();
    public static bool AllSmall(int[] values, int by) => values.Select(x => x % by).All(x => x < 10);
    public static int ThroughAList(int[] values) => values.Where(x => x > 1).ToList().Count;

    // ---- which lambda fails first ----
    public static int FailsInOrder(int[] values) => values.Where(x => 100 / x >= 0).Select(x => checked(x * 100_000_000)).Sum();
    public static int CountsCalls(int[] values) { int calls = 0; int sum = values.Where(x => { calls++; return x > calls; }).Sum(x => { calls += 2; return x & 0xff; }); return sum ^ calls; }
    public static int StopsEarly(int[] values) { int calls = 0; bool any = values.Any(x => { calls++; return x > 9; }); return any ? calls : -calls; }

    // ---- when it is walked ----
    public static int Later(int[] values, int limit) { IEnumerable<int> large = values.Where(x => x > limit); limit = 5; return large.Sum(); }
    public static int Twice(int[] values) { IEnumerable<int> large = values.Where(x => x > 0); return large.Count() + large.Max(); }
    public static int AfterAChange(int[] values) { IEnumerable<int> positive = values.Where(x => x > 0); if (values.Length > 0) values[0] = 7; return positive.Count(); }
    public static int AfterAnotherOne(List<int> values) { IEnumerable<int> positive = values.Where(x => x > 0); values.Add(3); return positive.Count(); }
    public static int InEachRound(int[] values, int n) { int sum = 0; for (int i = 0; i < (n & 3); i++) sum += values.Count(x => x > i); return sum; }

    public static int AfterAnotherArray(int[] values, int[] others) { int[] some = values; IEnumerable<int> positive = some.Where(x => x > 0); some = others; return positive.Count() * 100 + some.Length; }

    // ---- what comes out belongs to nobody else ----
    public static int ChangesItsCopy(int[] values) { int[] copy = values.ToArray(); if (copy.Length > 0) copy[0] = 77; return copy.Sum(x => x & 0xff) - values.Sum(x => x & 0xff); }
    public static int AddsToTheResult(List<int> values) { List<int> some = values.Where(x => x > 2).ToList(); some.Add(9); return some.Count * 100 + values.Count; }

    // ---- other elements and other delegates ----
    private static bool IsEven(int x) => (x & 1) == 0;
    public static int WithAMethod(int[] values) => values.Where(IsEven).Count() + values.Count(IsEven);
    public static int WithAVariable(int[] values, int by) { Func<int, int> part = x => x % by; return values.Select(part).Select(part).Max(); }
    public static int OfBytes(byte[] values) => values.Where(b => b >= 'a').Select(b => b - 'a').Sum();
    public static byte[] SmallBytes(byte[] values) => values.Where(b => b < 128).Select(b => (byte)(b * 3)).ToArray();
    public static int OfBools(List<bool> values) => values.Count(b => b) + (values.All(b => b) ? 1000 : 0);
    public static char[] Letters(char[] values) => values.Where(c => c is >= 'a' and <= 'z').Select(c => (char)(c - 32)).ToArray();
    public static long InBothSizes(int[] values) => values.Select(x => (long)x * x).Where(x => x > 10).Sum();
    public static Line HeaviestOrNone(Line[] lines, int least) => lines.Where(l => l.Count > least).FirstOrDefault();

    // ---- through an interface ----
    public static int OfReadOnly(IReadOnlyList<int> values) => values.Where(x => x > 0).Sum();
    public static int OfAny(IEnumerable<int> values) => values.Where(x => x != 0).Select(x => 100 / x).Sum();
    public static bool SameLength(int[] values) { IEnumerable<int> all = values; return all.Count() == values.Length; }
}

/// <summary>The same with <c>double</c> and <c>decimal</c>, of which the kernel knows only which calculations are made.</summary>
internal static class QueriesOfReals
{
    public static double Added(double[] values) => values.Sum();
    public static double AddedOfAList(List<double> values) => values.Where(x => x > 0).Sum();
    public static decimal AddedExactly(List<decimal> values) => values.Sum();
    public static decimal Largest(decimal[] values) => values.Max();
    public static decimal SmallestLeft(List<decimal> values) => values.Where(x => x > 1).Min();
    public static decimal Worth(List<Line> lines, decimal rate) => lines.Select(l => l.Price * rate).Sum();
    public static double MeanOf(int[] values) => values.Average();
    public static double MeanOfReals(List<double> values) => values.Average();
    public static double MeanOfPositive(double[] values) => values.Where(x => x > 0).Average();
    public static double MeanPrice(List<Line> lines) => lines.Average(l => l.Price);
    public static double MeanOfLongs(int[] values) => values.Select(x => (long)x << 31).Where(x => x > 3).Average();
    public static decimal ExactMean(decimal[] values) => values.Average();
    public static decimal ExactMeanOfHalves(List<decimal> values) => values.Average(x => x / 2);
    public static double Mean(int[] values) => values.Length == 0 ? 0 : values.Sum(x => (double)x) / values.Length;
}

/// <summary>An object with a list that it walks itself, while a lambda may change it.</summary>
internal sealed class Busy
{
    private readonly List<int> _values = [];
    private int[] _table = [1, 2, 3];
    private int _calls;

    public void Add(int value) => _values.Add(value);
    public int Calls => _calls;
    public int CountsItsCalls() => _values.Count(x => { _calls++; return x > _calls; });
    public int ChangesItsOwnList() => _values.Count(x => { _values.Add(x); return x > 0; });
    public int ChangesItsOwnArray() => _table.Count(x => { _table[2] = 9; return x > 3; });
    public int TakesAnotherArray() => _table.Count(x => { _table = [5]; return x > 3; });
    public int ReadsItsOwnList() => _values.Count(x => x == _values.Count);
}

internal sealed class Meter
{
    public int Level { get; private set; }
    public void Up() => Level++;
}

internal static class RefusedQueries
{
    public static int ChangesAnElement(Meter[] meters) { Meter first = meters.First(); first.Up(); return meters[0].Level; }
    public static int ChangesAnElementOfTheCopy(List<Meter> meters) { Meter[] copy = meters.ToArray(); if (copy.Length > 0) copy[0].Up(); return meters.Count(m => m.Level > 0); }
    public static int ChangesEachElement(Meter[] meters) => meters.Count(m => { m.Up(); return m.Level > 3; });
    public static int AfterAnotherParameter(int[] values, int[] others) { IEnumerable<int> positive = values.Where(x => x > 0); values = others; return positive.Count() * 100 + values.Length; }
    public static int? OfMaybe(List<int?> values) => values.Sum();
    private static int Taken(IEnumerable<int> values) => values.Count();
    public static int PlainSum(int[] values) => values.Sum();
    public static long PlainSumOfAList(List<long> values) => values.Sum();
    public static double MeanOfLongs(long[] values) => values.Average();
    public static bool AnySelected(int[] values) => values.Select(x => 1 / x).Any();
    public static IEnumerable<int> Given(int[] values) => values.Where(x => x > 0);
    public static int HandedOn(int[] values) => Taken(values.Where(x => x > 0));
    public static int WalkedByHand(int[] values) { int sum = 0; foreach (int x in values.Where(x => x > 0)) sum += x; return sum; }
    public static int WithIndex(int[] values) => values.Where((x, i) => x > i).Count();
    public static int CapturesAnArray(int[] values, int[] table) { int n = values.Select(x => table[x & 3]).Count(); table[0] = n; return n; }
    public static double LargestRealOfAList(List<double> values) => values.Max();
    public static int LastOne(int[] values) => values.Where(x => x > 0).Last();
    public static int Ordered(int[] values) => values.Select(x => x + 1).OrderBy(x => x).First();
    public static double LargestReal(double[] values) => values.Max();
    public static int MadeOutsideOfTheLoop(int[] values, int n) { IEnumerable<int> some = values.Where(x => x > 0); int sum = 0; for (int i = 0; i < n; i++) sum += some.Count(); return sum; }
    public static int EitherOne(int[] values, bool up) { IEnumerable<int> some = up ? values.Where(x => x > 0) : values.Where(x => x < 0); return some.Count(); }
    public static int ChangesItsList(List<int> values) => values.Count(x => { values.Add(x); return x > 0; });
    public static int ChangesItsArray(int[] values) => values.Count(x => { values[0] = 1; return x > 0; });
    public static int Unknown(int[] values, Func<int, bool> test) => values.Count(test);
}

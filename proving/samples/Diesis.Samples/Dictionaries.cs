// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;

namespace Diesis.Samples;

internal enum Grade { Low, High = 7 }

/// <summary>Methods that write into a dictionary. A model has the pairs, in the order in which they were written.</summary>
internal static class Dictionaries
{
    public static Dictionary<string, int> WithoutAName(int x) => new() { [string.Empty] = x, ["a"] = 2 };
    public static void Put(IDictionary<string, long[]> lines, long[] values)
    {
        var sums = new long[values.Length];
        long sum = 0;
        for (int i = 0; i < values.Length; i++) sums[i] = sum += values[i];
        lines["sums"] = sums;
    }

    public static void Halves(IDictionary<string, double[]> lines, double[] values, bool both)
    {
        var first = new double[values.Length];
        if (both) lines["first"] = first;
        lines["zero"] = new double[2];
    }

    public static void Letters(IDictionary<string, int> numbers, int value)
    {
        numbers[""] = value;
        numbers["a \"quoted\" \\ text"] = value + 1;
        numbers["line\nand\ttab\0"] = value + 2;
        numbers["{0} größer als ≤ 😀"] = value + 3;
    }

    public static void SameKey(IDictionary<string, int> numbers, int value) { numbers["n"] = value; numbers["N"] = 1; numbers["n"] = value * 2; }

    public static int[] ReadsWhatItPut(IDictionary<string, int[]> lines, int[] values)
    {
        var copy = new int[values.Length];
        for (int i = 0; i < copy.Length; i++) copy[i] = values[i] ^ i;
        lines["copy"] = copy;
        int sum = 0;
        foreach (int value in copy) sum += value;
        return [sum, copy.Length];
    }

    public static void EachRound(IDictionary<string, int[]> lines, int rounds)
    {
        for (int i = 0; i < (rounds & 3); i++)
        {
            var one = new int[i + 1];
            one[i] = rounds;
            lines["round"] = one;
        }
    }

    public static void StopsBetween(IDictionary<string, int> numbers, int a, int b) { numbers["before"] = a; numbers["ratio"] = a / b; numbers["after"] = b; }

    /// <summary>The value is calculated before anything is written.</summary>
    public static void StopsBefore(IDictionary<string, int[]> lines, int length) => lines["empty"] = new int[length % 5];

    public static int Through(IDictionary<string, long[]> lines, long[] values) { Put(lines, values); lines["more"] = Twice(values); Put(lines, values); return values.Length; }

    private static long[] Twice(long[] values) { var twice = new long[values.Length]; for (int i = 0; i < twice.Length; i++) twice[i] = values[i] * 2; return twice; }

    public static Dictionary<string, int> Made(int x) { var made = new Dictionary<string, int> { ["x"] = x }; if (x > 3) made["large"] = x - 3; return made; }

    public static Dictionary<int, long> WithRoom(int room, long value) => new(room % 16) { [room] = value, [~room] = 2 };

    public static void ByNumber(IDictionary<int, long> squares, int count) { for (int i = 0; i < (count & 7); i++) squares[i * count] = (long)i * i; }

    public static void ByGrade(IDictionary<Grade, bool> passed, Grade grade, bool isGood) { passed[grade] = isGood; }

    public static void ByLetter(IDictionary<char, sbyte> values, char letter, sbyte value) { values[letter] = value; values['x'] = -1; }

    public static void ByAnswer(IDictionary<bool, byte> votes, byte yes, byte no) { votes[true] = yes; votes[false] = no; }

    public static void Spots(IDictionary<string, Spot> spots, int x, int y) { spots["here"] = new Spot(x, y); spots["there"] = new Spot(y, x); }

    public static void Rows(IDictionary<string, List<int>> rows, int n) { var row = new List<int>(); for (int i = 0; i < (n & 7); i++) row.Add(i * n); rows["row"] = row; rows["none"] = []; }

    public static void Reals(Dictionary<string, decimal> prices, decimal price) { prices["net"] = price; prices["fixed"] = 1.50m; }

    public static void TableOf(IDictionary<string, List<int[]>> tables, int n)
    {
        var table = new List<int[]>();
        for (int i = 0; i < (n & 3); i++) { var row = new int[2]; row[1] = n + i; table.Add(row); }
        tables["table"] = table;
    }

    /// <summary>A list is given arrays in the same way.</summary>
    public static int Append(List<int[]> rows, int n) { var row = new int[3]; row[0] = n; rows.Add(row); rows.Add(new int[1]); return row[0] + row.Length; }
}

/// <summary>An object that keeps its results by name.</summary>
internal sealed class Results
{
    private readonly Dictionary<string, int[]> _lines = [];
    private int _writes;

    public Results(int n) { _lines["n"] = new int[n & 3]; _writes = 1; }

    public int Keep(int[] values) { var copy = new int[values.Length]; for (int i = 0; i < copy.Length; i++) copy[i] = values[i]; _lines["values"] = copy; return ++_writes; }
}

internal static class RefusedDictionaries
{
    public static void OfTheCaller(IDictionary<string, int[]> lines, int[] values) => lines["values"] = values;
    public static void TwoKeys(IDictionary<string, int[]> lines, int n) { var one = new int[n & 3]; lines["a"] = one; lines["b"] = one; }
    public static void ChangedLater(IDictionary<string, int[]> lines, int n) { var one = new int[2]; lines["a"] = one; one[0] = n; }
    public static void ChangedNextRound(IDictionary<string, int[]> lines, int n) { var one = new int[2]; for (int i = 0; i < n; i++) { one[0] = i; lines["a"] = one; } }
    public static void MaybeChangedLater(IDictionary<string, int[]> lines, int n) { var one = new int[2]; if (n > 0) lines["a"] = one; one[0] = n; }
    public static void ChangedByACall(IDictionary<string, int[]> lines) { var one = new int[2]; lines["a"] = one; First(one); }
    private static void First(int[] of) => of[0] = 1;
    public static void ChangedInAField(IDictionary<string, List<int>> lists, Gauge gauge) { var one = new List<int>(); lists["a"] = one; gauge.Results = one; }
    public static void Nothing(IDictionary<string, int[]> lines) => lines["a"] = null!;
    public static void KeyOfTheCaller(IDictionary<string, int> numbers, string key) => numbers[key] = 1;
    public static void EitherKey(IDictionary<string, int> numbers, bool first) => numbers[first ? "first" : "second"] = 1;
    public static void KeyOfTheRound(IDictionary<string, int> numbers, int n) { string key = "a"; for (int i = 0; i < n; i++) { numbers[key] = i; key = "b"; } }
    public static void KeyOfOneWay(IDictionary<string, int> numbers, int n, int d) { string key = "a"; if (n > 3) { n /= d; key = "b"; } numbers[key] = n; }
    public static void HalfALetter(IDictionary<string, int> numbers) => numbers["\ud83d"] = 1;
    public static void ByDouble(IDictionary<double, int> numbers) => numbers[0.5] = 1;
    public static bool IsThereBehindTheInterface(IDictionary<string, int> numbers) => numbers.ContainsKey("a");
    public static int GetBehindTheInterface(IDictionary<string, int> numbers) => numbers["a"];
    public static void AddOneBehindTheInterface(IDictionary<string, int> numbers) => numbers.Add("a", 1);
    public static int GetByAnyKey(Dictionary<string, int> numbers, string key) => numbers[key];
    public static int GetFromAnArray(Dictionary<int, int[]> rows, int key) => rows[key][0];
    public static int GetFromAnObject(Dictionary<int, Gauge> gauges, int key) => gauges.TryGetValue(key, out Gauge? one) ? one.Results.Count : 0;
    public static int GetFromAFixedObject(Dictionary<int, Spot> spots, int key) => spots[key].Across;
    public static bool Take(Dictionary<int, int> numbers, int key) => numbers.Remove(key);
    public static int NobodyToSayIt() => InAField(new Holder());
    private static int InAField(Holder of) => of.Numbers["a"];
    internal sealed class Holder { public Dictionary<string, int> Numbers = new() { ["a"] = 1 }; }
    private static readonly Dictionary<string, int> s_known = new(StringComparer.OrdinalIgnoreCase) { ["a"] = 1 };
    public static int OfAStaticField() => s_known["A"];
    public static int All(IDictionary<string, int> numbers) => numbers.Count;
    public static Dictionary<string, int> WithComparer() => new(StringComparer.OrdinalIgnoreCase) { ["a"] = 1 };
    /// <summary>The dictionary may have the array already.</summary>
    public static void ChangesOneInside(IDictionary<string, int[]> lines, int[] values) => values[0] = 1;
    public static void UsesWhatIsKept(IDictionary<string, int[]> lines) => Kept(lines)[0] = 1;
    private static int[] Kept(IDictionary<string, int[]> lines) { var one = new int[2]; lines["a"] = one; return one; }
    public static void RowChangedLater(List<int[]> rows) { var row = new int[1]; rows.Add(row); row[0] = 1; }
    public static void RowOfTheCaller(List<int[]> rows, int[] row) => rows.Add(row);
}

/// <summary>An object with a dictionary of lists, which writes arrays into another dictionary. In a model a list and an array have one type, and here nothing can be both dictionaries.</summary>
internal sealed class Report
{
    private readonly Dictionary<string, List<int>> _series = [];
    private readonly int[] _values;

    public Report(int first) { _values = [first, first + 1]; _series["first"] = new List<int> { first }; }

    public void Write(IDictionary<string, int[]> lines, int by)
    {
        var output = new int[_values.Length];
        for (int i = 0; i < output.Length; i++) output[i] = _values[i] * by;
        lines["value"] = output;
    }

    public void WriteOwn(int value) => _series["own"] = new List<int> { value };
}

/// <summary>Here it can be the object's own.</summary>
internal sealed class SharedReport
{
    private readonly Dictionary<string, int[]> _lines = [];
    public void Write(IDictionary<string, int[]> lines, int by) { lines["value"] = new int[by & 3]; _lines["other"] = new int[1]; }
}

/// <summary>Here the object's own list can be the one in its dictionary.</summary>
internal sealed class ListedReport
{
    private readonly Dictionary<string, List<int>> _series = [];
    private readonly List<int> _values = new() { 1 };
    public void Raise(int by) { _values.Add(by); _series["own"] = new List<int> { by }; }
}

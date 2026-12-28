// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Diagnostics.CodeAnalysis;

namespace Diesis.Samples;

/// <summary>Keeps buckets, one of them perhaps not.</summary>
internal sealed class Shed
{
    public Bucket First = new();
    [AllowNull] public Bucket Second { get; set; } = new();
    public List<int> Numbers = [];
    public List<int> More = [];
}

/// <summary>
/// A choice between things that are in something else, or are a part of it, and a choice that is handed to a method which writes and puts back. What is chosen has a second name in each of them.
/// </summary>
internal static class ChoicesWithin
{
    private static int Peek(Bucket one, Bucket other) { int old = one.Water; one.Water = 77; int seen = other.Water; one.Water = old; return seen; }
    private static int PeekAt(int[] one, int[] other) { if (one.Length == 0 || other.Length == 0) return -1; int old = one[0]; one[0] = 77; int seen = other[0]; one[0] = old; return seen; }
    private static int Both(ref int one, ref int other) { one = 5; other++; return one; }
    private static void Pour(Bucket into, int amount) => into.Water += amount;
    private static T Chosen<T>(T one, T other, bool first) => first ? one : other;

    // ---- elements of a container ----
    public static int OfAList(List<Bucket> all, bool first) { if (all.Count < 2) return -1; Bucket one = first ? all[0] : all[1]; one.Water = 5; return all[0].Water * 3 + all[1].Water; }
    public static int OfAnArray(Bucket[] all, bool first) { if (all.Length < 2) return -1; Bucket one = first ? all[0] : all[1]; one.Water = 5; return all[0].Water * 3 + all[1].Water; }
    public static int OfAnArrayOrGiven(Bucket[] all, Bucket given, bool first) { if (all.Length < 1) return -1; Bucket one = first ? all[0] : given; one.Water = 5; return all[0].Water * 3 + given.Water; }
    public static int OfRows(int[][] rows, bool first) { if (rows.Length < 2 || rows[0].Length == 0 || rows[1].Length == 0) return -1; int[] one = first ? rows[0] : rows[1]; one[0] = 5; return rows[0][0] * 3 + rows[1][0]; }
    public static int OfRowsAtPlaces(int[][] rows, int i, int j, bool first) { int[] one = first ? rows[i] : rows[j]; int before = rows[i][0]; one[0] = before + 1; return rows[i][0] - before; }
    public static int PutIntoAList(int x, bool first) { var a = new Bucket { Water = x }; var b = new Bucket { Water = 3 }; var all = new List<Bucket> { first ? a : b }; a.Water = 50; b.Water = 60; return all[0].Water; }
    public static int ReadsOfAList(List<Bucket> all, bool first) => all.Count < 2 ? -1 : (first ? all[0] : all[1]).Water;
    public static int OfTwoLists(Shed shed, bool first) { List<int> one = first ? shed.Numbers : shed.More; one.Add(5); return shed.Numbers.Count * 100 + shed.More.Count; }
    public static int OfTwoListsWalked(Shed shed, bool first) { List<int> one = first ? shed.Numbers : shed.More; int all = 0; foreach (int n in one) all += n; one.Clear(); return all + shed.Numbers.Count; }
    public static int AddedToTheOther(List<int> a, List<int> b, bool first) { List<int> one = first ? a : b; one.AddRange(b); return a.Count * 100 + b.Count; }

    // ---- fields that may be null ----
    public static int OfAFieldThatMayBeNull(Shed shed, bool first) { Bucket one = first ? shed.First : shed.Second; if (one is null) return -1; one.Water = 5; return shed.First.Water * 3 + (shed.Second?.Water ?? -7); }
    public static int WithoutAsking(Shed shed, bool first) => (first ? shed.First : shed.Second).Water;
    public static int ReplacedByNull(Shed shed, bool first) { Bucket one = first ? shed.First : new Bucket { Water = 9 }; shed.Second = null; one.Water++; return shed.First.Water + (shed.Second is null ? 100 : 0); }

    // ---- handed to a method that writes and puts back ----
    public static int PutBack(Bucket a, Bucket b, bool first) => Peek(first ? a : b, a);
    public static int PutBackBoth(Bucket a, Bucket b, bool first) => Peek(first ? a : b, first ? b : a);
    public static int PutBackTheSame(Bucket a, Bucket b, bool first) => Peek(first ? a : b, first ? a : b);
    public static int PutBackOfAField(Shed shed, Bucket given, bool first) => Peek(first ? shed.First : given, given);
    public static int PutBackOfNew(int x, bool first) { var a = new Bucket { Water = x }; var b = new Bucket { Water = 3 }; return Peek(first ? a : b, b); }
    public static int PutBackOfTwoNew(int x, bool first) { var a = new Bucket { Water = x }; var b = new Bucket { Water = 3 }; return Peek(first ? a : b, first ? b : a) * 10 + Peek(a, b); }
    public static int PutBackInAnArray(int[] a, int[] b, bool first) => PeekAt(first ? a : b, b);
    public static int PutBackInAnElement(Bucket[] all, Bucket given, bool first) => all.Length < 1 ? -1 : Peek(first ? all[0] : given, given);
    public static int TwoPlaces(int[] a, int i, int j, bool first) => Both(ref first ? ref a[i] : ref a[j], ref a[i]);
    public static int TwoPlacesOfOneBucket(Bucket a, bool first) { int seen = Both(ref first ? ref a.Water : ref a.Spare, ref a.Water); return seen * 100 + a.Water; }
    public static int TwoPlacesOfTwoBuckets(Bucket a, Bucket b, bool first) { int seen = Both(ref first ? ref a.Water : ref b.Water, ref a.Spare); return seen * 100 + a.Water + b.Water; }

    // ---- parts ----
    public static int OfTwoParts(int[] values, bool first) { if (values.Length < 3) return -1; ReadOnlySpan<int> one = first ? values.AsSpan(1) : values.AsSpan(2); int seen = one[0]; values[1] = 40; return seen + one[0]; }
    public static int OfTwoPartsOnlyRead(int[] values, bool first) { if (values.Length < 3) return -1; ReadOnlySpan<int> one = first ? values.AsSpan(1) : values.AsSpan(2); return one[0] + one.Length; }
    public static int WrittenThroughAPart(int[] a, int[] b, bool first) { if (a.Length < 2 || b.Length < 2) return -1; Span<int> one = first ? a.AsSpan(1) : b.AsSpan(0, 1); one[0] = 6; return a[1] * 3 + b[0]; }
    public static int WholeSpans(int[] a, int[] b, bool first) { Span<int> one = first ? a : b; if (one.Length == 0) return -1; one[0] = 6; return (a.Length > 0 ? a[0] : 1) + (b.Length > 0 ? b[0] : 2); }

    // ---- functions and generic code ----
    public static int ByAGenericMethod(Bucket a, Bucket b, bool first) { Chosen(a, b, first).Water = 5; return a.Water + b.Water; }
    public static int FunctionThatWrites(int[] a, int[] b, bool first, int x) { Action<int> f = first ? y => a[0] = y : y => b[0] = y; f(x); return a[0] * 3 + b[0]; }
    public static int FunctionOfAChoice(int x, bool first) { var a = new Bucket(); var b = new Bucket(); Action<Bucket> f = first ? static c => c.Water = 4 : static c => c.Spare = 5; f(first ? b : a); return a.Water + 10 * a.Spare + 100 * b.Water + x; }
    public static int PouredTwice(Bucket a, Bucket b, bool first) { Bucket one = first ? a : b, other = first ? b : a; Pour(one, 3); Pour(other, 4); Pour(one, 5); return a.Water * 1000 + b.Water; }
    public static int AfterACaughtFault(Bucket a, Bucket b, bool first, int x) { Bucket one = first ? a : b; try { one.Water = 5; one.Spare = 100 / x; } catch (DivideByZeroException) { return a.Water + one.Water; } return a.Spare + b.Spare; }
    public static int OverPairsOfLoops(Bucket a, Bucket b, int x)
    {
        Bucket one = a;
        for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) { if (i * j == x) goto next; if (i + j == x) { one = b; goto next; } }
        next:
        one.Water = 7;
        for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) if (i * j == one.Water) goto last;
        last:
        return a.Water * 3 + b.Water;
    }
}

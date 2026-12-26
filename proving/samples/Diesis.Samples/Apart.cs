// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Collections.Generic;

namespace Diesis.Samples;

/// <summary>An object with two arrays, which can be one.</summary>
internal sealed class TwoRows
{
    public int[] Upper = [];
    public int[] Lower = [];
}

internal sealed class Rack
{
    public int[] Items = [];
}

/// <summary>Helpers that write to one of two places. What they do depends on whether the two are one, so only their callers can have a model.</summary>
internal static class Helpers
{
    internal static void Into(int[] from, int[] into) { for (int i = 0; i < from.Length; i++) into[i] = from[i] + i; }
    internal static void Append(List<int> from, List<int> into) { foreach (int value in from) into.Add(value); }
    internal static void Exchange(ref int a, ref int b) { a ^= b; b ^= a; a ^= b; }
    internal static int Further(int[] from, int[] into, int more) { Into(from, into); into[0] += more; return from[0]; }
    internal static void Between(int[] from, int[] into) => Into(from, into);
    internal static void SetBoth(int[] a, int[] b) { a[0] = 1; b[0] = 2; }
    internal static void Lift(Rack rack, int[] by) { for (int i = 0; i < by.Length; i++) rack.Items[i] += by[i]; }
}

/// <summary>Methods that give a helper two places which cannot be one.</summary>
internal static class Apart
{
    public static int[] Copied(int[] values) { var copy = new int[values.Length]; Helpers.Into(values, copy); return copy; }
    public static int[] TooShort(int[] values) { var copy = new int[3]; Helpers.Into(values, copy); return copy; }
    public static int[] OverTwoCalls(int[] values, int more) { var copy = new int[values.Length + 1]; copy[0] = Helpers.Further(values, copy, more); return copy; }
    public static List<int> OfLists(List<int> values) { var copy = new List<int>(); Helpers.Append(values, copy); Helpers.Append(values, copy); return copy; }
    public static int OfVariables(int x, int y) { Helpers.Exchange(ref x, ref y); return x - y; }
    public static int[] OfOneNewObject(int[] values) { var both = new TwoRows { Upper = new int[2], Lower = new int[4] }; both.Upper[0] = values.Length; Helpers.Into(both.Upper, both.Lower); return both.Lower; }
    public static int WithANewArray(Rack rack, int by) { var each = new int[2]; each[0] = by; each[1] = by * 2; Helpers.Lift(rack, each); return each[0]; }
    public static int BothAreNew() { int[] a = new int[1], b = new int[1]; Helpers.SetBoth(a, b); return a[0]; }
    private static int[] Fresh(int[] values) { var copy = new int[values.Length]; Helpers.Between(values, copy); return copy; }
    public static int[] OfAResult(int[] values) { int[] first = Fresh(values), second = Fresh(first); Helpers.Into(first, second); return second; }
}

internal static class RefusedApart
{
    public static void OneArray(int[] values) => Helpers.Into(values, values);
    public static void TwoOfTheCaller(int[] from, int[] into) => Helpers.Into(from, into);
    public static void AFieldAndAnArray(TwoRows rows, int[] into) => Helpers.Into(rows.Upper, into);
    public static void OneOfTwoFields(TwoRows rows, int by) { rows.Upper[0] += by; }
    public static void TwoFields(TwoRows rows) => Helpers.Into(rows.Upper, rows.Lower);
    public static void TheOldArray(TwoRows rows, int[] into) { int[] old = rows.Upper; rows.Upper = new int[1]; Helpers.Into(old, into); }
    public static int OneVariable(int x) { Helpers.Exchange(ref x, ref x); return x; }
    public static void TwoElements(int[] values) => Helpers.Exchange(ref values[0], ref values[1]);
    public static int ElementsOfANewArray(int x, int i, int j) { int[] made = [x, 2]; Helpers.Exchange(ref made[i & 1], ref made[j & 1]); return made[0]; }
    public static int[] ANewArrayTwice(int n) { var one = new int[3]; one[0] = n; Helpers.Into(one, one); return one; }
}

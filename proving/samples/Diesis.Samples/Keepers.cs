// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Linq;

namespace Diesis.Samples;

/// <summary>Keeps the array that it is given, and no copy of it.</summary>
internal sealed class Keepsake
{
    private int[] _items;

    public Keepsake(int[] items) { _items = items; }

    /// <param name="items">What it keeps.</param>
    /// <param name="extra">What is added to their sum.</param>
    public Keepsake(int[] items, int extra) : this(items) { Extra = extra; }

    public int Extra { get; }

    public int First => _items.Length > 0 ? _items[0] : -1;

    public void Exchange(int[] items) => _items = items;

    public Keepsake With(int[] items) { _items = items; return this; }

    public int Sum() { int sum = Extra; foreach (int item in _items) sum = unchecked(sum + item); return sum; }
}

/// <summary>Methods in which an array or object has two names. One array is one array, whatever name it is written by.</summary>
internal static class Keepers
{
    public static void KeepsAnother(Holder holder, Counter counter) => holder.Inner = counter;
    public static void OfTheCaller(Drawer drawer, int[] row) => drawer.Row = row;
    public static int WithAnArrayOfTheCaller(int[] values, int x) { Func<int, int> f = y => values[y]; return f(x); }
    public static int CapturesAnArray(int[] values, int[] table) => table.Length < 4 ? -1 : values.Select(x => table[x & 3]).Count();
    public static int SumOfThose(int[] values, int[] table) => table.Length < 4 ? -1 : values.Where(x => table[x & 3] > 0).Count();
    public static int SumOf(int[] items) => new Keepsake(items).Sum();
    public static int SumWith(int[] items, int extra) => new Keepsake(items, extra).Sum();
    public static int SumOfBoth(int[] items) { var keepsake = new Keepsake(items); return unchecked(keepsake.Sum() + items.Length); }
    public static int WrittenLater(int first, int then) { int[] items = [first, 2]; var keepsake = new Keepsake(items); items[0] = then; return keepsake.First; }
    public static int WrittenAfterAnExchange(int first, int then) { int[] items = [first, 2]; var keepsake = new Keepsake([7]); keepsake.Exchange(items); items[0] = then; return keepsake.Sum(); }
    public static int WrittenAfterACall(int first, int then) { int[] items = [first, 2]; Keepsake keepsake = new Keepsake([7]).With(items); items[1] = then; return keepsake.Sum(); }
}

/// <summary>What is kept in a way that no model speaks about.</summary>
internal static class RefusedKeepers
{
    public static int NoLongerKept(int first, int then) { int[] items = [first, 2]; var keepsake = new Keepsake(items); keepsake.Exchange([5]); return unchecked(items[0] + keepsake.First + then); }
    public static void InTwoFields(Holder one, Holder other, Counter counter) { one.Inner = counter; other.Inner = counter; }
    public static void Sometimes(Holder holder, Counter counter, bool isKept) { if (isKept) holder.Inner = counter; }
    public static void NotForLong(Holder holder, Counter counter) { holder.Inner = counter; holder.Inner = new Counter(); }
    public static Keepsake GivenBack(int[] items) => new(items);
    public static int WrittenByTheName(int[] items) { var keepsake = new Keepsake(items); items[0] = 1; return keepsake.First; }
    public static int WrittenByACall(int[] items) { var keepsake = new Keepsake(items); Clear(items); return keepsake.First; }
    private static void Clear(int[] items) { if (items.Length > 0) items[0] = 0; }
}

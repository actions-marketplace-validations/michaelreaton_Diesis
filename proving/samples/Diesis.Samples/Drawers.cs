// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Collections.Generic;

namespace Diesis.Samples;

/// <summary>A class with properties for an array and a list.</summary>
internal class Drawer
{
    private long[] _marks = [];
    public int[] Row { get; set; } = [];
    public List<int> Items { get; set; } = [];
    public long[] Marks { get => _marks; set { _marks = value; } }
    public int Width { get; set; }
}

/// <summary>Methods that put a new array or list into a property, of the class itself or of its base class.</summary>
internal sealed class TopDrawer : Drawer
{
    private static List<int> Counted(int n) { var fresh = new List<int>(); for (int i = 0; i < (n & 7); i++) fresh.Add(i * n); return fresh; }
    public void Restart(int n) { List<int> fresh = Counted(n); Items = fresh; }
    public int Refill(int n) { Row = new int[n & 7]; if (Row.Length > 2) Row[1] = Width; Marks = [n, Row.Length]; return (int)Marks[1]; }
    public int UsedAfterwards(int n) { var fresh = new List<int> { n }; Items = fresh; fresh.Add(Width); return Items.Count + Items[1]; }
    public int TheOldOne(int n) { int[] old = Row; Row = [n, n, n]; if (old.Length > 0) old[0]++; return Row[0] + old.Length; }
    public int Twice(int n) { Row = new int[2]; Row[0] = n; Row = new int[3]; return Row[0] + Row.Length; }
    public void InARound(int n) { for (int i = 0; i < (n & 3); i++) Row = [i, n]; }
    public void OneOrTheOther(int n) { if (n > 0) Row = [n]; else Items = []; }
}

/// <summary>The same with an object of the caller.</summary>
internal static class Drawers
{
    public static void Fill(Drawer drawer, int n) { drawer.Row = [n, 1]; drawer.Width = drawer.Row.Length; }
    public static Drawer Made(int n) => new() { Row = [n], Items = new List<int> { n, n }, Width = n };
}

internal class OpenDrawer
{
    public int[] Upper { get; set; } = [];
    public int[] Lower { get; set; } = [];
    public virtual int[] Row { get; set; } = [];
    public int[] Guarded { get; set { if (value.Length > 0) field = value; } } = [];
}

internal static class RefusedDrawers
{
    public static void OfTheCaller(Drawer drawer, int[] row) { drawer.Row = row; if (row.Length > 0) row[0] = 1; }
    public static void OfAnother(Drawer one, Drawer other) { one.Row = new int[1]; one.Row = other.Row; }
    public static void InTwoPlaces(Drawer drawer, Drawer other, int n) { int[] row = [n]; drawer.Row = row; other.Row = row; }
    public static void MayBeAnother(OpenDrawer drawer, int n) => drawer.Row = [n];
    public static void OneOfTwo(OpenDrawer drawer, int n) { drawer.Upper = new int[2]; drawer.Upper[0] = n; }
    public static void MoreThanAField(OpenDrawer drawer, int n) => drawer.Guarded = [n];
}

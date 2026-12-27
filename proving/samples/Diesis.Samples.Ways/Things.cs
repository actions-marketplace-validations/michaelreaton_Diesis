// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;

namespace Diesis.Samples.Ways;

internal sealed class Thing { public int X; }

internal sealed class Holder
{
    public List<Thing> All = [];
    public Holder() { }
    public Holder(List<Thing> from) => All = new List<Thing>(from);
    public void Take(List<Thing> from) => All = new List<Thing>(from);
}

internal sealed class Keeper(List<Thing> all) { public readonly List<Thing> All = all; }

internal sealed class Outer { public Holder In = new(); }

internal sealed class One { public Thing It = new(); }

internal sealed class Two { public List<Thing> A = []; public List<Thing> B = []; }

internal sealed class Maybe { public List<Thing>? All; public Thing? It; }

internal sealed record Rec(List<Thing> All, int N);

internal sealed record RecOne(Thing It, int N);

internal struct Cell(List<Thing> from) { public List<Thing> All = new List<Thing>(from); }

internal struct CellOne { public Thing It; }

/// <summary>Called with two objects, which can be one. The second one is written to.</summary>
internal static class Methods
{
    public static int PutBack(Thing a, Thing b) { int old = b.X; b.X = 99; int seen = a.X; b.X = old; return seen; }
    public static int Write(Thing a, Thing b) { b.X = 99; return a.X; }
    public static int Throws(Thing a, Thing b) { int old = b.X; b.X = 99; if (a.X != old) throw new InvalidOperationException(); return a.X; }

    public static int PutBackBesideAll(IReadOnlyList<Thing> a, Thing b) { if (a.Count == 0) return -2; int old = b.X; b.X = 99; int seen = a[0].X; b.X = old; return seen; }
    public static int PutBackBesideAll(Thing[] a, Thing b) { if (a.Length == 0) return -2; int old = b.X; b.X = 99; int seen = a[0].X; b.X = old; return seen; }

    public static void Set(Thing b) => b.X = 99;

    public static List<Thing> Copy(List<Thing> from) => new List<Thing>(from);
    public static Thing[] CopyToArray(List<Thing> from) => from.ToArray();
    public static void CopyOut(List<Thing> from, out List<Thing> to) => to = new List<Thing>(from);
    public static void CopyRef(List<Thing> from, ref List<Thing> to) => to = new List<Thing>(from);
    public static void Fill(List<Thing> to, List<Thing> from) => to.AddRange(from);
    public static List<List<Thing>> Nested(List<Thing> from) => new List<List<Thing>> { new List<Thing>(from) };
    public static List<Thing> Clones(List<Thing> from) { var c = new List<Thing>(); foreach (Thing x in from) c.Add(new Thing { X = x.X }); return c; }
    public static List<Thing> Fresh(int n) { var c = new List<Thing>(); for (int i = 0; i < n; i++) c.Add(new Thing { X = i }); return c; }
}

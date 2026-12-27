// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Runtime.InteropServices;

namespace Diesis.Samples;

internal struct Boxed { public Settled It; }
internal sealed class Keeps<T> { public T It = default!; }
internal sealed class KeepsPerhaps<T> { public T? It; }
internal struct KeepsInside<T> { public T It; }
internal sealed class KeepsRow<T> { public T[] Row = []; }
internal sealed class KeepsDeeper<T>(T one) { public Keeps<T> In = new() { It = one }; public KeepsInside<T> Struct = new() { It = one }; }

/// <summary>
/// What <c>ref</c>, <c>in</c> and <c>out</c> refer to can be a field, an element or another variable that the method has as well, whatever stands there. Each class has one type for it. Its methods write there and
/// look at the same place by its other name, and each <c>Is</c> beside them says whether .NET sees the change.
/// </summary>
internal static class PlaceOfAll
{
    public static bool Is<T>(T seen, T wanted) => EqualityComparer<T>.Default.Equals(seen, wanted);
}

internal static class PlaceForNumber
{
    private static int At(Dictionary<int, int> c) => c.TryGetValue(0, out int it) ? it : 1;
    public static int WrittenInAnother(ref int c, ref int r, int v) { r = v; return c; }
    public static bool WrittenInAnotherIs() { int c = 1; return PlaceOfAll.Is(WrittenInAnother(ref c, ref c, 2), 2); }
    public static int GivenOutInAnother(ref int c, out int r, int v) { r = v; return c; }
    public static bool GivenOutInAnotherIs() { int c = 1; return PlaceOfAll.Is(GivenOutInAnother(ref c, out c, 2), 2); }
    public static int LookedAtInAnother(ref int c, in int r, int v) { c = v; return r; }
    public static bool LookedAtInAnotherIs() { int c = 1; return PlaceOfAll.Is(LookedAtInAnother(ref c, in c, 2), 2); }
    public static int WrittenInARow(int[] c, ref int r, int v) { if (c.Length == 0) return v; r = v; return c[0]; }
    public static bool WrittenInARowIs() { int[] c = [1]; return PlaceOfAll.Is(WrittenInARow(c, ref c[0], 2), 2); }
    public static int GivenOutInARow(int[] c, out int r, int v) { if (c.Length == 0) { r = v; return v; } r = v; return c[0]; }
    public static bool GivenOutInARowIs() { int[] c = [1]; return PlaceOfAll.Is(GivenOutInARow(c, out c[0], 2), 2); }
    public static int LookedAtInARow(int[] c, in int r, int v) { if (c.Length == 0) return v; c[0] = v; return r; }
    public static bool LookedAtInARowIs() { int[] c = [1]; return PlaceOfAll.Is(LookedAtInARow(c, in c[0], 2), 2); }
    public static int WrittenInAList(List<int> c, ref int r, int v) { if (c.Count == 0) return v; r = v; return c[0]; }
    public static bool WrittenInAListIs() { List<int> c = [1]; return PlaceOfAll.Is(WrittenInAList(c, ref CollectionsMarshal.AsSpan(c)[0], 2), 2); }
    public static int GivenOutInAList(List<int> c, out int r, int v) { if (c.Count == 0) { r = v; return v; } r = v; return c[0]; }
    public static bool GivenOutInAListIs() { List<int> c = [1]; return PlaceOfAll.Is(GivenOutInAList(c, out CollectionsMarshal.AsSpan(c)[0], 2), 2); }
    public static int LookedAtInAList(List<int> c, in int r, int v) { if (c.Count == 0) return v; c[0] = v; return r; }
    public static bool LookedAtInAListIs() { List<int> c = [1]; return PlaceOfAll.Is(LookedAtInAList(c, in CollectionsMarshal.AsSpan(c)[0], 2), 2); }
    public static int WrittenInAMap(Dictionary<int, int> c, ref int r, int v) { r = v; return At(c); }
    public static bool WrittenInAMapIs() { Dictionary<int, int> c = new() { [0] = 1 }; return PlaceOfAll.Is(WrittenInAMap(c, ref CollectionsMarshal.GetValueRefOrNullRef(c, 0), 2), 2); }
    public static int GivenOutInAMap(Dictionary<int, int> c, out int r, int v) { r = v; return At(c); }
    public static bool GivenOutInAMapIs() { Dictionary<int, int> c = new() { [0] = 1 }; return PlaceOfAll.Is(GivenOutInAMap(c, out CollectionsMarshal.GetValueRefOrNullRef(c, 0), 2), 2); }
    public static int LookedAtInAMap(Dictionary<int, int> c, in int r, int v) { c[0] = v; return r; }
    public static bool LookedAtInAMapIs() { Dictionary<int, int> c = new() { [0] = 1 }; return PlaceOfAll.Is(LookedAtInAMap(c, in CollectionsMarshal.GetValueRefOrNullRef(c, 0), 2), 2); }
    public static int WrittenInAField(Keeps<int> c, ref int r, int v) { r = v; return c.It; }
    public static bool WrittenInAFieldIs() { var c = new Keeps<int> { It = 1 }; return PlaceOfAll.Is(WrittenInAField(c, ref c.It, 2), 2); }
    public static int GivenOutInAField(Keeps<int> c, out int r, int v) { r = v; return c.It; }
    public static bool GivenOutInAFieldIs() { var c = new Keeps<int> { It = 1 }; return PlaceOfAll.Is(GivenOutInAField(c, out c.It, 2), 2); }
    public static int LookedAtInAField(Keeps<int> c, in int r, int v) { c.It = v; return r; }
    public static bool LookedAtInAFieldIs() { var c = new Keeps<int> { It = 1 }; return PlaceOfAll.Is(LookedAtInAField(c, in c.It, 2), 2); }
    public static int WrittenInAFieldOrNull(KeepsPerhaps<int> c, ref int r, int v) { r = v; return c.It; }
    public static bool WrittenInAFieldOrNullIs() { var c = new KeepsPerhaps<int> { It = 1 }; return PlaceOfAll.Is(WrittenInAFieldOrNull(c, ref c.It!, 2), 2); }
    public static int GivenOutInAFieldOrNull(KeepsPerhaps<int> c, out int r, int v) { r = v; return c.It; }
    public static bool GivenOutInAFieldOrNullIs() { var c = new KeepsPerhaps<int> { It = 1 }; return PlaceOfAll.Is(GivenOutInAFieldOrNull(c, out c.It!, 2), 2); }
    public static int LookedAtInAFieldOrNull(KeepsPerhaps<int> c, in int r, int v) { c.It = v; return r; }
    public static bool LookedAtInAFieldOrNullIs() { var c = new KeepsPerhaps<int> { It = 1 }; return PlaceOfAll.Is(LookedAtInAFieldOrNull(c, in c.It!, 2), 2); }
    public static int WrittenInAStruct(ref KeepsInside<int> c, ref int r, int v) { r = v; return c.It; }
    public static bool WrittenInAStructIs() { var c = new KeepsInside<int> { It = 1 }; return PlaceOfAll.Is(WrittenInAStruct(ref c, ref c.It, 2), 2); }
    public static int GivenOutInAStruct(ref KeepsInside<int> c, out int r, int v) { r = v; return c.It; }
    public static bool GivenOutInAStructIs() { var c = new KeepsInside<int> { It = 1 }; return PlaceOfAll.Is(GivenOutInAStruct(ref c, out c.It, 2), 2); }
    public static int LookedAtInAStruct(ref KeepsInside<int> c, in int r, int v) { c.It = v; return r; }
    public static bool LookedAtInAStructIs() { var c = new KeepsInside<int> { It = 1 }; return PlaceOfAll.Is(LookedAtInAStruct(ref c, in c.It, 2), 2); }
    public static int WrittenInAnObjectInside(KeepsDeeper<int> c, ref int r, int v) { r = v; return c.In.It; }
    public static bool WrittenInAnObjectInsideIs() { var c = new KeepsDeeper<int>(1); return PlaceOfAll.Is(WrittenInAnObjectInside(c, ref c.In.It, 2), 2); }
    public static int GivenOutInAnObjectInside(KeepsDeeper<int> c, out int r, int v) { r = v; return c.In.It; }
    public static bool GivenOutInAnObjectInsideIs() { var c = new KeepsDeeper<int>(1); return PlaceOfAll.Is(GivenOutInAnObjectInside(c, out c.In.It, 2), 2); }
    public static int LookedAtInAnObjectInside(KeepsDeeper<int> c, in int r, int v) { c.In.It = v; return r; }
    public static bool LookedAtInAnObjectInsideIs() { var c = new KeepsDeeper<int>(1); return PlaceOfAll.Is(LookedAtInAnObjectInside(c, in c.In.It, 2), 2); }
    public static int WrittenInAStructInside(KeepsDeeper<int> c, ref int r, int v) { r = v; return c.Struct.It; }
    public static bool WrittenInAStructInsideIs() { var c = new KeepsDeeper<int>(1); return PlaceOfAll.Is(WrittenInAStructInside(c, ref c.Struct.It, 2), 2); }
    public static int GivenOutInAStructInside(KeepsDeeper<int> c, out int r, int v) { r = v; return c.Struct.It; }
    public static bool GivenOutInAStructInsideIs() { var c = new KeepsDeeper<int>(1); return PlaceOfAll.Is(GivenOutInAStructInside(c, out c.Struct.It, 2), 2); }
    public static int LookedAtInAStructInside(KeepsDeeper<int> c, in int r, int v) { c.Struct.It = v; return r; }
    public static bool LookedAtInAStructInsideIs() { var c = new KeepsDeeper<int>(1); return PlaceOfAll.Is(LookedAtInAStructInside(c, in c.Struct.It, 2), 2); }
    public static int WrittenInARowOfStructs(KeepsInside<int>[] c, ref int r, int v) { if (c.Length == 0) return v; r = v; return c[0].It; }
    public static bool WrittenInARowOfStructsIs() { KeepsInside<int>[] c = [new() { It = 1 }]; return PlaceOfAll.Is(WrittenInARowOfStructs(c, ref c[0].It, 2), 2); }
    public static int GivenOutInARowOfStructs(KeepsInside<int>[] c, out int r, int v) { if (c.Length == 0) { r = v; return v; } r = v; return c[0].It; }
    public static bool GivenOutInARowOfStructsIs() { KeepsInside<int>[] c = [new() { It = 1 }]; return PlaceOfAll.Is(GivenOutInARowOfStructs(c, out c[0].It, 2), 2); }
    public static int LookedAtInARowOfStructs(KeepsInside<int>[] c, in int r, int v) { if (c.Length == 0) return v; c[0].It = v; return r; }
    public static bool LookedAtInARowOfStructsIs() { KeepsInside<int>[] c = [new() { It = 1 }]; return PlaceOfAll.Is(LookedAtInARowOfStructs(c, in c[0].It, 2), 2); }
    public static int WrittenInARowInside(KeepsRow<int> c, ref int r, int v) { if (c.Row.Length == 0) return v; r = v; return c.Row[0]; }
    public static bool WrittenInARowInsideIs() { var c = new KeepsRow<int> { Row = [1] }; return PlaceOfAll.Is(WrittenInARowInside(c, ref c.Row[0], 2), 2); }
    public static int GivenOutInARowInside(KeepsRow<int> c, out int r, int v) { if (c.Row.Length == 0) { r = v; return v; } r = v; return c.Row[0]; }
    public static bool GivenOutInARowInsideIs() { var c = new KeepsRow<int> { Row = [1] }; return PlaceOfAll.Is(GivenOutInARowInside(c, out c.Row[0], 2), 2); }
    public static int LookedAtInARowInside(KeepsRow<int> c, in int r, int v) { if (c.Row.Length == 0) return v; c.Row[0] = v; return r; }
    public static bool LookedAtInARowInsideIs() { var c = new KeepsRow<int> { Row = [1] }; return PlaceOfAll.Is(LookedAtInARowInside(c, in c.Row[0], 2), 2); }
}

internal static class PlaceForTruth
{
    private static bool At(Dictionary<int, bool> c) => c.TryGetValue(0, out bool it) ? it : true;
    public static bool WrittenInAnother(ref bool c, ref bool r, bool v) { r = v; return c; }
    public static bool WrittenInAnotherIs() { bool c = true; return PlaceOfAll.Is(WrittenInAnother(ref c, ref c, false), false); }
    public static bool GivenOutInAnother(ref bool c, out bool r, bool v) { r = v; return c; }
    public static bool GivenOutInAnotherIs() { bool c = true; return PlaceOfAll.Is(GivenOutInAnother(ref c, out c, false), false); }
    public static bool LookedAtInAnother(ref bool c, in bool r, bool v) { c = v; return r; }
    public static bool LookedAtInAnotherIs() { bool c = true; return PlaceOfAll.Is(LookedAtInAnother(ref c, in c, false), false); }
    public static bool WrittenInARow(bool[] c, ref bool r, bool v) { if (c.Length == 0) return v; r = v; return c[0]; }
    public static bool WrittenInARowIs() { bool[] c = [true]; return PlaceOfAll.Is(WrittenInARow(c, ref c[0], false), false); }
    public static bool GivenOutInARow(bool[] c, out bool r, bool v) { if (c.Length == 0) { r = v; return v; } r = v; return c[0]; }
    public static bool GivenOutInARowIs() { bool[] c = [true]; return PlaceOfAll.Is(GivenOutInARow(c, out c[0], false), false); }
    public static bool LookedAtInARow(bool[] c, in bool r, bool v) { if (c.Length == 0) return v; c[0] = v; return r; }
    public static bool LookedAtInARowIs() { bool[] c = [true]; return PlaceOfAll.Is(LookedAtInARow(c, in c[0], false), false); }
    public static bool WrittenInAList(List<bool> c, ref bool r, bool v) { if (c.Count == 0) return v; r = v; return c[0]; }
    public static bool WrittenInAListIs() { List<bool> c = [true]; return PlaceOfAll.Is(WrittenInAList(c, ref CollectionsMarshal.AsSpan(c)[0], false), false); }
    public static bool GivenOutInAList(List<bool> c, out bool r, bool v) { if (c.Count == 0) { r = v; return v; } r = v; return c[0]; }
    public static bool GivenOutInAListIs() { List<bool> c = [true]; return PlaceOfAll.Is(GivenOutInAList(c, out CollectionsMarshal.AsSpan(c)[0], false), false); }
    public static bool LookedAtInAList(List<bool> c, in bool r, bool v) { if (c.Count == 0) return v; c[0] = v; return r; }
    public static bool LookedAtInAListIs() { List<bool> c = [true]; return PlaceOfAll.Is(LookedAtInAList(c, in CollectionsMarshal.AsSpan(c)[0], false), false); }
    public static bool WrittenInAMap(Dictionary<int, bool> c, ref bool r, bool v) { r = v; return At(c); }
    public static bool WrittenInAMapIs() { Dictionary<int, bool> c = new() { [0] = true }; return PlaceOfAll.Is(WrittenInAMap(c, ref CollectionsMarshal.GetValueRefOrNullRef(c, 0), false), false); }
    public static bool GivenOutInAMap(Dictionary<int, bool> c, out bool r, bool v) { r = v; return At(c); }
    public static bool GivenOutInAMapIs() { Dictionary<int, bool> c = new() { [0] = true }; return PlaceOfAll.Is(GivenOutInAMap(c, out CollectionsMarshal.GetValueRefOrNullRef(c, 0), false), false); }
    public static bool LookedAtInAMap(Dictionary<int, bool> c, in bool r, bool v) { c[0] = v; return r; }
    public static bool LookedAtInAMapIs() { Dictionary<int, bool> c = new() { [0] = true }; return PlaceOfAll.Is(LookedAtInAMap(c, in CollectionsMarshal.GetValueRefOrNullRef(c, 0), false), false); }
    public static bool WrittenInAField(Keeps<bool> c, ref bool r, bool v) { r = v; return c.It; }
    public static bool WrittenInAFieldIs() { var c = new Keeps<bool> { It = true }; return PlaceOfAll.Is(WrittenInAField(c, ref c.It, false), false); }
    public static bool GivenOutInAField(Keeps<bool> c, out bool r, bool v) { r = v; return c.It; }
    public static bool GivenOutInAFieldIs() { var c = new Keeps<bool> { It = true }; return PlaceOfAll.Is(GivenOutInAField(c, out c.It, false), false); }
    public static bool LookedAtInAField(Keeps<bool> c, in bool r, bool v) { c.It = v; return r; }
    public static bool LookedAtInAFieldIs() { var c = new Keeps<bool> { It = true }; return PlaceOfAll.Is(LookedAtInAField(c, in c.It, false), false); }
    public static bool WrittenInAFieldOrNull(KeepsPerhaps<bool> c, ref bool r, bool v) { r = v; return c.It; }
    public static bool WrittenInAFieldOrNullIs() { var c = new KeepsPerhaps<bool> { It = true }; return PlaceOfAll.Is(WrittenInAFieldOrNull(c, ref c.It!, false), false); }
    public static bool GivenOutInAFieldOrNull(KeepsPerhaps<bool> c, out bool r, bool v) { r = v; return c.It; }
    public static bool GivenOutInAFieldOrNullIs() { var c = new KeepsPerhaps<bool> { It = true }; return PlaceOfAll.Is(GivenOutInAFieldOrNull(c, out c.It!, false), false); }
    public static bool LookedAtInAFieldOrNull(KeepsPerhaps<bool> c, in bool r, bool v) { c.It = v; return r; }
    public static bool LookedAtInAFieldOrNullIs() { var c = new KeepsPerhaps<bool> { It = true }; return PlaceOfAll.Is(LookedAtInAFieldOrNull(c, in c.It!, false), false); }
    public static bool WrittenInAStruct(ref KeepsInside<bool> c, ref bool r, bool v) { r = v; return c.It; }
    public static bool WrittenInAStructIs() { var c = new KeepsInside<bool> { It = true }; return PlaceOfAll.Is(WrittenInAStruct(ref c, ref c.It, false), false); }
    public static bool GivenOutInAStruct(ref KeepsInside<bool> c, out bool r, bool v) { r = v; return c.It; }
    public static bool GivenOutInAStructIs() { var c = new KeepsInside<bool> { It = true }; return PlaceOfAll.Is(GivenOutInAStruct(ref c, out c.It, false), false); }
    public static bool LookedAtInAStruct(ref KeepsInside<bool> c, in bool r, bool v) { c.It = v; return r; }
    public static bool LookedAtInAStructIs() { var c = new KeepsInside<bool> { It = true }; return PlaceOfAll.Is(LookedAtInAStruct(ref c, in c.It, false), false); }
    public static bool WrittenInAnObjectInside(KeepsDeeper<bool> c, ref bool r, bool v) { r = v; return c.In.It; }
    public static bool WrittenInAnObjectInsideIs() { var c = new KeepsDeeper<bool>(true); return PlaceOfAll.Is(WrittenInAnObjectInside(c, ref c.In.It, false), false); }
    public static bool GivenOutInAnObjectInside(KeepsDeeper<bool> c, out bool r, bool v) { r = v; return c.In.It; }
    public static bool GivenOutInAnObjectInsideIs() { var c = new KeepsDeeper<bool>(true); return PlaceOfAll.Is(GivenOutInAnObjectInside(c, out c.In.It, false), false); }
    public static bool LookedAtInAnObjectInside(KeepsDeeper<bool> c, in bool r, bool v) { c.In.It = v; return r; }
    public static bool LookedAtInAnObjectInsideIs() { var c = new KeepsDeeper<bool>(true); return PlaceOfAll.Is(LookedAtInAnObjectInside(c, in c.In.It, false), false); }
    public static bool WrittenInAStructInside(KeepsDeeper<bool> c, ref bool r, bool v) { r = v; return c.Struct.It; }
    public static bool WrittenInAStructInsideIs() { var c = new KeepsDeeper<bool>(true); return PlaceOfAll.Is(WrittenInAStructInside(c, ref c.Struct.It, false), false); }
    public static bool GivenOutInAStructInside(KeepsDeeper<bool> c, out bool r, bool v) { r = v; return c.Struct.It; }
    public static bool GivenOutInAStructInsideIs() { var c = new KeepsDeeper<bool>(true); return PlaceOfAll.Is(GivenOutInAStructInside(c, out c.Struct.It, false), false); }
    public static bool LookedAtInAStructInside(KeepsDeeper<bool> c, in bool r, bool v) { c.Struct.It = v; return r; }
    public static bool LookedAtInAStructInsideIs() { var c = new KeepsDeeper<bool>(true); return PlaceOfAll.Is(LookedAtInAStructInside(c, in c.Struct.It, false), false); }
    public static bool WrittenInARowOfStructs(KeepsInside<bool>[] c, ref bool r, bool v) { if (c.Length == 0) return v; r = v; return c[0].It; }
    public static bool WrittenInARowOfStructsIs() { KeepsInside<bool>[] c = [new() { It = true }]; return PlaceOfAll.Is(WrittenInARowOfStructs(c, ref c[0].It, false), false); }
    public static bool GivenOutInARowOfStructs(KeepsInside<bool>[] c, out bool r, bool v) { if (c.Length == 0) { r = v; return v; } r = v; return c[0].It; }
    public static bool GivenOutInARowOfStructsIs() { KeepsInside<bool>[] c = [new() { It = true }]; return PlaceOfAll.Is(GivenOutInARowOfStructs(c, out c[0].It, false), false); }
    public static bool LookedAtInARowOfStructs(KeepsInside<bool>[] c, in bool r, bool v) { if (c.Length == 0) return v; c[0].It = v; return r; }
    public static bool LookedAtInARowOfStructsIs() { KeepsInside<bool>[] c = [new() { It = true }]; return PlaceOfAll.Is(LookedAtInARowOfStructs(c, in c[0].It, false), false); }
    public static bool WrittenInARowInside(KeepsRow<bool> c, ref bool r, bool v) { if (c.Row.Length == 0) return v; r = v; return c.Row[0]; }
    public static bool WrittenInARowInsideIs() { var c = new KeepsRow<bool> { Row = [true] }; return PlaceOfAll.Is(WrittenInARowInside(c, ref c.Row[0], false), false); }
    public static bool GivenOutInARowInside(KeepsRow<bool> c, out bool r, bool v) { if (c.Row.Length == 0) { r = v; return v; } r = v; return c.Row[0]; }
    public static bool GivenOutInARowInsideIs() { var c = new KeepsRow<bool> { Row = [true] }; return PlaceOfAll.Is(GivenOutInARowInside(c, out c.Row[0], false), false); }
    public static bool LookedAtInARowInside(KeepsRow<bool> c, in bool r, bool v) { if (c.Row.Length == 0) return v; c.Row[0] = v; return r; }
    public static bool LookedAtInARowInsideIs() { var c = new KeepsRow<bool> { Row = [true] }; return PlaceOfAll.Is(LookedAtInARowInside(c, in c.Row[0], false), false); }
}

internal static class PlaceForText
{
    private static string At(Dictionary<int, string> c) => c.TryGetValue(0, out string? it) ? it : "a";
    public static string WrittenInAnother(ref string c, ref string r, string v) { r = v; return c; }
    public static bool WrittenInAnotherIs() { string c = "a"; return PlaceOfAll.Is(WrittenInAnother(ref c, ref c, "bc"), "bc"); }
    public static string GivenOutInAnother(ref string c, out string r, string v) { r = v; return c; }
    public static bool GivenOutInAnotherIs() { string c = "a"; return PlaceOfAll.Is(GivenOutInAnother(ref c, out c, "bc"), "bc"); }
    public static string LookedAtInAnother(ref string c, in string r, string v) { c = v; return r; }
    public static bool LookedAtInAnotherIs() { string c = "a"; return PlaceOfAll.Is(LookedAtInAnother(ref c, in c, "bc"), "bc"); }
    public static string WrittenInARow(string[] c, ref string r, string v) { if (c.Length == 0) return v; r = v; return c[0]; }
    public static bool WrittenInARowIs() { string[] c = ["a"]; return PlaceOfAll.Is(WrittenInARow(c, ref c[0], "bc"), "bc"); }
    public static string GivenOutInARow(string[] c, out string r, string v) { if (c.Length == 0) { r = v; return v; } r = v; return c[0]; }
    public static bool GivenOutInARowIs() { string[] c = ["a"]; return PlaceOfAll.Is(GivenOutInARow(c, out c[0], "bc"), "bc"); }
    public static string LookedAtInARow(string[] c, in string r, string v) { if (c.Length == 0) return v; c[0] = v; return r; }
    public static bool LookedAtInARowIs() { string[] c = ["a"]; return PlaceOfAll.Is(LookedAtInARow(c, in c[0], "bc"), "bc"); }
    public static string WrittenInAList(List<string> c, ref string r, string v) { if (c.Count == 0) return v; r = v; return c[0]; }
    public static bool WrittenInAListIs() { List<string> c = ["a"]; return PlaceOfAll.Is(WrittenInAList(c, ref CollectionsMarshal.AsSpan(c)[0], "bc"), "bc"); }
    public static string GivenOutInAList(List<string> c, out string r, string v) { if (c.Count == 0) { r = v; return v; } r = v; return c[0]; }
    public static bool GivenOutInAListIs() { List<string> c = ["a"]; return PlaceOfAll.Is(GivenOutInAList(c, out CollectionsMarshal.AsSpan(c)[0], "bc"), "bc"); }
    public static string LookedAtInAList(List<string> c, in string r, string v) { if (c.Count == 0) return v; c[0] = v; return r; }
    public static bool LookedAtInAListIs() { List<string> c = ["a"]; return PlaceOfAll.Is(LookedAtInAList(c, in CollectionsMarshal.AsSpan(c)[0], "bc"), "bc"); }
    public static string WrittenInAMap(Dictionary<int, string> c, ref string r, string v) { r = v; return At(c); }
    public static bool WrittenInAMapIs() { Dictionary<int, string> c = new() { [0] = "a" }; return PlaceOfAll.Is(WrittenInAMap(c, ref CollectionsMarshal.GetValueRefOrNullRef(c, 0), "bc"), "bc"); }
    public static string GivenOutInAMap(Dictionary<int, string> c, out string r, string v) { r = v; return At(c); }
    public static bool GivenOutInAMapIs() { Dictionary<int, string> c = new() { [0] = "a" }; return PlaceOfAll.Is(GivenOutInAMap(c, out CollectionsMarshal.GetValueRefOrNullRef(c, 0), "bc"), "bc"); }
    public static string LookedAtInAMap(Dictionary<int, string> c, in string r, string v) { c[0] = v; return r; }
    public static bool LookedAtInAMapIs() { Dictionary<int, string> c = new() { [0] = "a" }; return PlaceOfAll.Is(LookedAtInAMap(c, in CollectionsMarshal.GetValueRefOrNullRef(c, 0), "bc"), "bc"); }
    public static string WrittenInAField(Keeps<string> c, ref string r, string v) { r = v; return c.It; }
    public static bool WrittenInAFieldIs() { var c = new Keeps<string> { It = "a" }; return PlaceOfAll.Is(WrittenInAField(c, ref c.It, "bc"), "bc"); }
    public static string GivenOutInAField(Keeps<string> c, out string r, string v) { r = v; return c.It; }
    public static bool GivenOutInAFieldIs() { var c = new Keeps<string> { It = "a" }; return PlaceOfAll.Is(GivenOutInAField(c, out c.It, "bc"), "bc"); }
    public static string LookedAtInAField(Keeps<string> c, in string r, string v) { c.It = v; return r; }
    public static bool LookedAtInAFieldIs() { var c = new Keeps<string> { It = "a" }; return PlaceOfAll.Is(LookedAtInAField(c, in c.It, "bc"), "bc"); }
    public static string WrittenInAFieldOrNull(KeepsPerhaps<string> c, ref string r, string v) { r = v; return c.It ?? v; }
    public static bool WrittenInAFieldOrNullIs() { var c = new KeepsPerhaps<string> { It = "a" }; return PlaceOfAll.Is(WrittenInAFieldOrNull(c, ref c.It!, "bc"), "bc"); }
    public static string GivenOutInAFieldOrNull(KeepsPerhaps<string> c, out string r, string v) { r = v; return c.It ?? v; }
    public static bool GivenOutInAFieldOrNullIs() { var c = new KeepsPerhaps<string> { It = "a" }; return PlaceOfAll.Is(GivenOutInAFieldOrNull(c, out c.It!, "bc"), "bc"); }
    public static string LookedAtInAFieldOrNull(KeepsPerhaps<string> c, in string r, string v) { c.It = v; return r; }
    public static bool LookedAtInAFieldOrNullIs() { var c = new KeepsPerhaps<string> { It = "a" }; return PlaceOfAll.Is(LookedAtInAFieldOrNull(c, in c.It!, "bc"), "bc"); }
    public static string WrittenInAStruct(ref KeepsInside<string> c, ref string r, string v) { r = v; return c.It; }
    public static bool WrittenInAStructIs() { var c = new KeepsInside<string> { It = "a" }; return PlaceOfAll.Is(WrittenInAStruct(ref c, ref c.It, "bc"), "bc"); }
    public static string GivenOutInAStruct(ref KeepsInside<string> c, out string r, string v) { r = v; return c.It; }
    public static bool GivenOutInAStructIs() { var c = new KeepsInside<string> { It = "a" }; return PlaceOfAll.Is(GivenOutInAStruct(ref c, out c.It, "bc"), "bc"); }
    public static string LookedAtInAStruct(ref KeepsInside<string> c, in string r, string v) { c.It = v; return r; }
    public static bool LookedAtInAStructIs() { var c = new KeepsInside<string> { It = "a" }; return PlaceOfAll.Is(LookedAtInAStruct(ref c, in c.It, "bc"), "bc"); }
    public static string WrittenInAnObjectInside(KeepsDeeper<string> c, ref string r, string v) { r = v; return c.In.It; }
    public static bool WrittenInAnObjectInsideIs() { var c = new KeepsDeeper<string>("a"); return PlaceOfAll.Is(WrittenInAnObjectInside(c, ref c.In.It, "bc"), "bc"); }
    public static string GivenOutInAnObjectInside(KeepsDeeper<string> c, out string r, string v) { r = v; return c.In.It; }
    public static bool GivenOutInAnObjectInsideIs() { var c = new KeepsDeeper<string>("a"); return PlaceOfAll.Is(GivenOutInAnObjectInside(c, out c.In.It, "bc"), "bc"); }
    public static string LookedAtInAnObjectInside(KeepsDeeper<string> c, in string r, string v) { c.In.It = v; return r; }
    public static bool LookedAtInAnObjectInsideIs() { var c = new KeepsDeeper<string>("a"); return PlaceOfAll.Is(LookedAtInAnObjectInside(c, in c.In.It, "bc"), "bc"); }
    public static string WrittenInAStructInside(KeepsDeeper<string> c, ref string r, string v) { r = v; return c.Struct.It; }
    public static bool WrittenInAStructInsideIs() { var c = new KeepsDeeper<string>("a"); return PlaceOfAll.Is(WrittenInAStructInside(c, ref c.Struct.It, "bc"), "bc"); }
    public static string GivenOutInAStructInside(KeepsDeeper<string> c, out string r, string v) { r = v; return c.Struct.It; }
    public static bool GivenOutInAStructInsideIs() { var c = new KeepsDeeper<string>("a"); return PlaceOfAll.Is(GivenOutInAStructInside(c, out c.Struct.It, "bc"), "bc"); }
    public static string LookedAtInAStructInside(KeepsDeeper<string> c, in string r, string v) { c.Struct.It = v; return r; }
    public static bool LookedAtInAStructInsideIs() { var c = new KeepsDeeper<string>("a"); return PlaceOfAll.Is(LookedAtInAStructInside(c, in c.Struct.It, "bc"), "bc"); }
    public static string WrittenInARowOfStructs(KeepsInside<string>[] c, ref string r, string v) { if (c.Length == 0) return v; r = v; return c[0].It; }
    public static bool WrittenInARowOfStructsIs() { KeepsInside<string>[] c = [new() { It = "a" }]; return PlaceOfAll.Is(WrittenInARowOfStructs(c, ref c[0].It, "bc"), "bc"); }
    public static string GivenOutInARowOfStructs(KeepsInside<string>[] c, out string r, string v) { if (c.Length == 0) { r = v; return v; } r = v; return c[0].It; }
    public static bool GivenOutInARowOfStructsIs() { KeepsInside<string>[] c = [new() { It = "a" }]; return PlaceOfAll.Is(GivenOutInARowOfStructs(c, out c[0].It, "bc"), "bc"); }
    public static string LookedAtInARowOfStructs(KeepsInside<string>[] c, in string r, string v) { if (c.Length == 0) return v; c[0].It = v; return r; }
    public static bool LookedAtInARowOfStructsIs() { KeepsInside<string>[] c = [new() { It = "a" }]; return PlaceOfAll.Is(LookedAtInARowOfStructs(c, in c[0].It, "bc"), "bc"); }
    public static string WrittenInARowInside(KeepsRow<string> c, ref string r, string v) { if (c.Row.Length == 0) return v; r = v; return c.Row[0]; }
    public static bool WrittenInARowInsideIs() { var c = new KeepsRow<string> { Row = ["a"] }; return PlaceOfAll.Is(WrittenInARowInside(c, ref c.Row[0], "bc"), "bc"); }
    public static string GivenOutInARowInside(KeepsRow<string> c, out string r, string v) { if (c.Row.Length == 0) { r = v; return v; } r = v; return c.Row[0]; }
    public static bool GivenOutInARowInsideIs() { var c = new KeepsRow<string> { Row = ["a"] }; return PlaceOfAll.Is(GivenOutInARowInside(c, out c.Row[0], "bc"), "bc"); }
    public static string LookedAtInARowInside(KeepsRow<string> c, in string r, string v) { if (c.Row.Length == 0) return v; c.Row[0] = v; return r; }
    public static bool LookedAtInARowInsideIs() { var c = new KeepsRow<string> { Row = ["a"] }; return PlaceOfAll.Is(LookedAtInARowInside(c, in c.Row[0], "bc"), "bc"); }
}

internal static class PlaceForTextOrNull
{
    private static string? At(Dictionary<int, string?> c) => c.TryGetValue(0, out string? it) ? it : "a";
    public static string? WrittenInAnother(ref string? c, ref string? r, string? v) { r = v; return c; }
    public static bool WrittenInAnotherIs() { string? c = "a"; return PlaceOfAll.Is(WrittenInAnother(ref c, ref c, "bc"), "bc"); }
    public static string? GivenOutInAnother(ref string? c, out string? r, string? v) { r = v; return c; }
    public static bool GivenOutInAnotherIs() { string? c = "a"; return PlaceOfAll.Is(GivenOutInAnother(ref c, out c, "bc"), "bc"); }
    public static string? LookedAtInAnother(ref string? c, in string? r, string? v) { c = v; return r; }
    public static bool LookedAtInAnotherIs() { string? c = "a"; return PlaceOfAll.Is(LookedAtInAnother(ref c, in c, "bc"), "bc"); }
    public static string? WrittenInARow(string?[] c, ref string? r, string? v) { if (c.Length == 0) return v; r = v; return c[0]; }
    public static bool WrittenInARowIs() { string?[] c = ["a"]; return PlaceOfAll.Is(WrittenInARow(c, ref c[0], "bc"), "bc"); }
    public static string? GivenOutInARow(string?[] c, out string? r, string? v) { if (c.Length == 0) { r = v; return v; } r = v; return c[0]; }
    public static bool GivenOutInARowIs() { string?[] c = ["a"]; return PlaceOfAll.Is(GivenOutInARow(c, out c[0], "bc"), "bc"); }
    public static string? LookedAtInARow(string?[] c, in string? r, string? v) { if (c.Length == 0) return v; c[0] = v; return r; }
    public static bool LookedAtInARowIs() { string?[] c = ["a"]; return PlaceOfAll.Is(LookedAtInARow(c, in c[0], "bc"), "bc"); }
    public static string? WrittenInAList(List<string?> c, ref string? r, string? v) { if (c.Count == 0) return v; r = v; return c[0]; }
    public static bool WrittenInAListIs() { List<string?> c = ["a"]; return PlaceOfAll.Is(WrittenInAList(c, ref CollectionsMarshal.AsSpan(c)[0], "bc"), "bc"); }
    public static string? GivenOutInAList(List<string?> c, out string? r, string? v) { if (c.Count == 0) { r = v; return v; } r = v; return c[0]; }
    public static bool GivenOutInAListIs() { List<string?> c = ["a"]; return PlaceOfAll.Is(GivenOutInAList(c, out CollectionsMarshal.AsSpan(c)[0], "bc"), "bc"); }
    public static string? LookedAtInAList(List<string?> c, in string? r, string? v) { if (c.Count == 0) return v; c[0] = v; return r; }
    public static bool LookedAtInAListIs() { List<string?> c = ["a"]; return PlaceOfAll.Is(LookedAtInAList(c, in CollectionsMarshal.AsSpan(c)[0], "bc"), "bc"); }
    public static string? WrittenInAMap(Dictionary<int, string?> c, ref string? r, string? v) { r = v; return At(c); }
    public static bool WrittenInAMapIs() { Dictionary<int, string?> c = new() { [0] = "a" }; return PlaceOfAll.Is(WrittenInAMap(c, ref CollectionsMarshal.GetValueRefOrNullRef(c, 0), "bc"), "bc"); }
    public static string? GivenOutInAMap(Dictionary<int, string?> c, out string? r, string? v) { r = v; return At(c); }
    public static bool GivenOutInAMapIs() { Dictionary<int, string?> c = new() { [0] = "a" }; return PlaceOfAll.Is(GivenOutInAMap(c, out CollectionsMarshal.GetValueRefOrNullRef(c, 0), "bc"), "bc"); }
    public static string? LookedAtInAMap(Dictionary<int, string?> c, in string? r, string? v) { c[0] = v; return r; }
    public static bool LookedAtInAMapIs() { Dictionary<int, string?> c = new() { [0] = "a" }; return PlaceOfAll.Is(LookedAtInAMap(c, in CollectionsMarshal.GetValueRefOrNullRef(c, 0), "bc"), "bc"); }
    public static string? WrittenInAField(Keeps<string?> c, ref string? r, string? v) { r = v; return c.It; }
    public static bool WrittenInAFieldIs() { var c = new Keeps<string?> { It = "a" }; return PlaceOfAll.Is(WrittenInAField(c, ref c.It, "bc"), "bc"); }
    public static string? GivenOutInAField(Keeps<string?> c, out string? r, string? v) { r = v; return c.It; }
    public static bool GivenOutInAFieldIs() { var c = new Keeps<string?> { It = "a" }; return PlaceOfAll.Is(GivenOutInAField(c, out c.It, "bc"), "bc"); }
    public static string? LookedAtInAField(Keeps<string?> c, in string? r, string? v) { c.It = v; return r; }
    public static bool LookedAtInAFieldIs() { var c = new Keeps<string?> { It = "a" }; return PlaceOfAll.Is(LookedAtInAField(c, in c.It, "bc"), "bc"); }
    public static string? WrittenInAFieldOrNull(KeepsPerhaps<string> c, ref string? r, string? v) { r = v; return c.It ?? v; }
    public static bool WrittenInAFieldOrNullIs() { var c = new KeepsPerhaps<string> { It = "a" }; return PlaceOfAll.Is(WrittenInAFieldOrNull(c, ref c.It!, "bc"), "bc"); }
    public static string? GivenOutInAFieldOrNull(KeepsPerhaps<string> c, out string? r, string? v) { r = v; return c.It ?? v; }
    public static bool GivenOutInAFieldOrNullIs() { var c = new KeepsPerhaps<string> { It = "a" }; return PlaceOfAll.Is(GivenOutInAFieldOrNull(c, out c.It!, "bc"), "bc"); }
    public static string? LookedAtInAFieldOrNull(KeepsPerhaps<string> c, in string? r, string? v) { c.It = v; return r; }
    public static bool LookedAtInAFieldOrNullIs() { var c = new KeepsPerhaps<string> { It = "a" }; return PlaceOfAll.Is(LookedAtInAFieldOrNull(c, in c.It!, "bc"), "bc"); }
    public static string? WrittenInAStruct(ref KeepsInside<string?> c, ref string? r, string? v) { r = v; return c.It; }
    public static bool WrittenInAStructIs() { var c = new KeepsInside<string?> { It = "a" }; return PlaceOfAll.Is(WrittenInAStruct(ref c, ref c.It, "bc"), "bc"); }
    public static string? GivenOutInAStruct(ref KeepsInside<string?> c, out string? r, string? v) { r = v; return c.It; }
    public static bool GivenOutInAStructIs() { var c = new KeepsInside<string?> { It = "a" }; return PlaceOfAll.Is(GivenOutInAStruct(ref c, out c.It, "bc"), "bc"); }
    public static string? LookedAtInAStruct(ref KeepsInside<string?> c, in string? r, string? v) { c.It = v; return r; }
    public static bool LookedAtInAStructIs() { var c = new KeepsInside<string?> { It = "a" }; return PlaceOfAll.Is(LookedAtInAStruct(ref c, in c.It, "bc"), "bc"); }
    public static string? WrittenInAnObjectInside(KeepsDeeper<string?> c, ref string? r, string? v) { r = v; return c.In.It; }
    public static bool WrittenInAnObjectInsideIs() { var c = new KeepsDeeper<string?>("a"); return PlaceOfAll.Is(WrittenInAnObjectInside(c, ref c.In.It, "bc"), "bc"); }
    public static string? GivenOutInAnObjectInside(KeepsDeeper<string?> c, out string? r, string? v) { r = v; return c.In.It; }
    public static bool GivenOutInAnObjectInsideIs() { var c = new KeepsDeeper<string?>("a"); return PlaceOfAll.Is(GivenOutInAnObjectInside(c, out c.In.It, "bc"), "bc"); }
    public static string? LookedAtInAnObjectInside(KeepsDeeper<string?> c, in string? r, string? v) { c.In.It = v; return r; }
    public static bool LookedAtInAnObjectInsideIs() { var c = new KeepsDeeper<string?>("a"); return PlaceOfAll.Is(LookedAtInAnObjectInside(c, in c.In.It, "bc"), "bc"); }
    public static string? WrittenInAStructInside(KeepsDeeper<string?> c, ref string? r, string? v) { r = v; return c.Struct.It; }
    public static bool WrittenInAStructInsideIs() { var c = new KeepsDeeper<string?>("a"); return PlaceOfAll.Is(WrittenInAStructInside(c, ref c.Struct.It, "bc"), "bc"); }
    public static string? GivenOutInAStructInside(KeepsDeeper<string?> c, out string? r, string? v) { r = v; return c.Struct.It; }
    public static bool GivenOutInAStructInsideIs() { var c = new KeepsDeeper<string?>("a"); return PlaceOfAll.Is(GivenOutInAStructInside(c, out c.Struct.It, "bc"), "bc"); }
    public static string? LookedAtInAStructInside(KeepsDeeper<string?> c, in string? r, string? v) { c.Struct.It = v; return r; }
    public static bool LookedAtInAStructInsideIs() { var c = new KeepsDeeper<string?>("a"); return PlaceOfAll.Is(LookedAtInAStructInside(c, in c.Struct.It, "bc"), "bc"); }
    public static string? WrittenInARowOfStructs(KeepsInside<string?>[] c, ref string? r, string? v) { if (c.Length == 0) return v; r = v; return c[0].It; }
    public static bool WrittenInARowOfStructsIs() { KeepsInside<string?>[] c = [new() { It = "a" }]; return PlaceOfAll.Is(WrittenInARowOfStructs(c, ref c[0].It, "bc"), "bc"); }
    public static string? GivenOutInARowOfStructs(KeepsInside<string?>[] c, out string? r, string? v) { if (c.Length == 0) { r = v; return v; } r = v; return c[0].It; }
    public static bool GivenOutInARowOfStructsIs() { KeepsInside<string?>[] c = [new() { It = "a" }]; return PlaceOfAll.Is(GivenOutInARowOfStructs(c, out c[0].It, "bc"), "bc"); }
    public static string? LookedAtInARowOfStructs(KeepsInside<string?>[] c, in string? r, string? v) { if (c.Length == 0) return v; c[0].It = v; return r; }
    public static bool LookedAtInARowOfStructsIs() { KeepsInside<string?>[] c = [new() { It = "a" }]; return PlaceOfAll.Is(LookedAtInARowOfStructs(c, in c[0].It, "bc"), "bc"); }
    public static string? WrittenInARowInside(KeepsRow<string?> c, ref string? r, string? v) { if (c.Row.Length == 0) return v; r = v; return c.Row[0]; }
    public static bool WrittenInARowInsideIs() { var c = new KeepsRow<string?> { Row = ["a"] }; return PlaceOfAll.Is(WrittenInARowInside(c, ref c.Row[0], "bc"), "bc"); }
    public static string? GivenOutInARowInside(KeepsRow<string?> c, out string? r, string? v) { if (c.Row.Length == 0) { r = v; return v; } r = v; return c.Row[0]; }
    public static bool GivenOutInARowInsideIs() { var c = new KeepsRow<string?> { Row = ["a"] }; return PlaceOfAll.Is(GivenOutInARowInside(c, out c.Row[0], "bc"), "bc"); }
    public static string? LookedAtInARowInside(KeepsRow<string?> c, in string? r, string? v) { if (c.Row.Length == 0) return v; c.Row[0] = v; return r; }
    public static bool LookedAtInARowInsideIs() { var c = new KeepsRow<string?> { Row = ["a"] }; return PlaceOfAll.Is(LookedAtInARowInside(c, in c.Row[0], "bc"), "bc"); }
}

internal static class PlaceForSettled
{
    private static Settled At(Dictionary<int, Settled> c) => c.TryGetValue(0, out Settled? it) ? it : new Settled(1);
    public static Settled WrittenInAnother(ref Settled c, ref Settled r, Settled v) { ByAnyReference.Assign(ref r, v); return ByAnyReference.Read(ref c); }
    public static bool WrittenInAnotherIs() { Settled c = new Settled(1); return PlaceOfAll.Is(WrittenInAnother(ref c, ref c, new Settled(2)), new Settled(2)); }
    public static Settled GivenOutInAnother(ref Settled c, out Settled r, Settled v) { ByAnyReference.Out(out r, in v); return ByAnyReference.Read(ref c); }
    public static bool GivenOutInAnotherIs() { Settled c = new Settled(1); return PlaceOfAll.Is(GivenOutInAnother(ref c, out c, new Settled(2)), new Settled(2)); }
    public static Settled LookedAtInAnother(ref Settled c, in Settled r, Settled v) { ByAnyReference.Assign(ref c, v); return ByAnyReference.ReadOnly(in r); }
    public static bool LookedAtInAnotherIs() { Settled c = new Settled(1); return PlaceOfAll.Is(LookedAtInAnother(ref c, in c, new Settled(2)), new Settled(2)); }
    public static Settled WrittenInARow(Settled[] c, ref Settled r, Settled v) { if (c.Length == 0) return v; ByAnyReference.Assign(ref r, v); return c[0]; }
    public static bool WrittenInARowIs() { Settled[] c = [new Settled(1)]; return PlaceOfAll.Is(WrittenInARow(c, ref c[0], new Settled(2)), new Settled(2)); }
    public static Settled GivenOutInARow(Settled[] c, out Settled r, Settled v) { if (c.Length == 0) { ByAnyReference.Out(out r, in v); return v; } ByAnyReference.Out(out r, in v); return c[0]; }
    public static bool GivenOutInARowIs() { Settled[] c = [new Settled(1)]; return PlaceOfAll.Is(GivenOutInARow(c, out c[0], new Settled(2)), new Settled(2)); }
    public static Settled LookedAtInARow(Settled[] c, in Settled r, Settled v) { if (c.Length == 0) return v; ByAnyReference.Put(c, 0, v); return ByAnyReference.ReadOnly(in r); }
    public static bool LookedAtInARowIs() { Settled[] c = [new Settled(1)]; return PlaceOfAll.Is(LookedAtInARow(c, in c[0], new Settled(2)), new Settled(2)); }
    public static Settled WrittenInAList(List<Settled> c, ref Settled r, Settled v) { if (c.Count == 0) return v; ByAnyReference.Assign(ref r, v); return c[0]; }
    public static bool WrittenInAListIs() { List<Settled> c = [new Settled(1)]; return PlaceOfAll.Is(WrittenInAList(c, ref CollectionsMarshal.AsSpan(c)[0], new Settled(2)), new Settled(2)); }
    public static Settled GivenOutInAList(List<Settled> c, out Settled r, Settled v) { if (c.Count == 0) { ByAnyReference.Out(out r, in v); return v; } ByAnyReference.Out(out r, in v); return c[0]; }
    public static bool GivenOutInAListIs() { List<Settled> c = [new Settled(1)]; return PlaceOfAll.Is(GivenOutInAList(c, out CollectionsMarshal.AsSpan(c)[0], new Settled(2)), new Settled(2)); }
    public static Settled LookedAtInAList(List<Settled> c, in Settled r, Settled v) { if (c.Count == 0) return v; c[0] = v; return ByAnyReference.ReadOnly(in r); }
    public static bool LookedAtInAListIs() { List<Settled> c = [new Settled(1)]; return PlaceOfAll.Is(LookedAtInAList(c, in CollectionsMarshal.AsSpan(c)[0], new Settled(2)), new Settled(2)); }
    public static Settled WrittenInAMap(Dictionary<int, Settled> c, ref Settled r, Settled v) { ByAnyReference.Assign(ref r, v); return At(c); }
    public static bool WrittenInAMapIs() { Dictionary<int, Settled> c = new() { [0] = new Settled(1) }; return PlaceOfAll.Is(WrittenInAMap(c, ref CollectionsMarshal.GetValueRefOrNullRef(c, 0), new Settled(2)), new Settled(2)); }
    public static Settled GivenOutInAMap(Dictionary<int, Settled> c, out Settled r, Settled v) { ByAnyReference.Out(out r, in v); return At(c); }
    public static bool GivenOutInAMapIs() { Dictionary<int, Settled> c = new() { [0] = new Settled(1) }; return PlaceOfAll.Is(GivenOutInAMap(c, out CollectionsMarshal.GetValueRefOrNullRef(c, 0), new Settled(2)), new Settled(2)); }
    public static Settled LookedAtInAMap(Dictionary<int, Settled> c, in Settled r, Settled v) { c[0] = v; return ByAnyReference.ReadOnly(in r); }
    public static bool LookedAtInAMapIs() { Dictionary<int, Settled> c = new() { [0] = new Settled(1) }; return PlaceOfAll.Is(LookedAtInAMap(c, in CollectionsMarshal.GetValueRefOrNullRef(c, 0), new Settled(2)), new Settled(2)); }
    public static Settled WrittenInAField(Keeps<Settled> c, ref Settled r, Settled v) { ByAnyReference.Assign(ref r, v); return c.It; }
    public static bool WrittenInAFieldIs() { var c = new Keeps<Settled> { It = new Settled(1) }; return PlaceOfAll.Is(WrittenInAField(c, ref c.It, new Settled(2)), new Settled(2)); }
    public static Settled GivenOutInAField(Keeps<Settled> c, out Settled r, Settled v) { ByAnyReference.Out(out r, in v); return c.It; }
    public static bool GivenOutInAFieldIs() { var c = new Keeps<Settled> { It = new Settled(1) }; return PlaceOfAll.Is(GivenOutInAField(c, out c.It, new Settled(2)), new Settled(2)); }
    public static Settled LookedAtInAField(Keeps<Settled> c, in Settled r, Settled v) { c.It = v; return ByAnyReference.ReadOnly(in r); }
    public static bool LookedAtInAFieldIs() { var c = new Keeps<Settled> { It = new Settled(1) }; return PlaceOfAll.Is(LookedAtInAField(c, in c.It, new Settled(2)), new Settled(2)); }
    public static Settled WrittenInAFieldOrNull(KeepsPerhaps<Settled> c, ref Settled r, Settled v) { ByAnyReference.Assign(ref r, v); return c.It ?? v; }
    public static bool WrittenInAFieldOrNullIs() { var c = new KeepsPerhaps<Settled> { It = new Settled(1) }; return PlaceOfAll.Is(WrittenInAFieldOrNull(c, ref c.It!, new Settled(2)), new Settled(2)); }
    public static Settled GivenOutInAFieldOrNull(KeepsPerhaps<Settled> c, out Settled r, Settled v) { ByAnyReference.Out(out r, in v); return c.It ?? v; }
    public static bool GivenOutInAFieldOrNullIs() { var c = new KeepsPerhaps<Settled> { It = new Settled(1) }; return PlaceOfAll.Is(GivenOutInAFieldOrNull(c, out c.It!, new Settled(2)), new Settled(2)); }
    public static Settled LookedAtInAFieldOrNull(KeepsPerhaps<Settled> c, in Settled r, Settled v) { c.It = v; return ByAnyReference.ReadOnly(in r); }
    public static bool LookedAtInAFieldOrNullIs() { var c = new KeepsPerhaps<Settled> { It = new Settled(1) }; return PlaceOfAll.Is(LookedAtInAFieldOrNull(c, in c.It!, new Settled(2)), new Settled(2)); }
    public static Settled WrittenInAStruct(ref KeepsInside<Settled> c, ref Settled r, Settled v) { ByAnyReference.Assign(ref r, v); return c.It; }
    public static bool WrittenInAStructIs() { var c = new KeepsInside<Settled> { It = new Settled(1) }; return PlaceOfAll.Is(WrittenInAStruct(ref c, ref c.It, new Settled(2)), new Settled(2)); }
    public static Settled GivenOutInAStruct(ref KeepsInside<Settled> c, out Settled r, Settled v) { ByAnyReference.Out(out r, in v); return c.It; }
    public static bool GivenOutInAStructIs() { var c = new KeepsInside<Settled> { It = new Settled(1) }; return PlaceOfAll.Is(GivenOutInAStruct(ref c, out c.It, new Settled(2)), new Settled(2)); }
    public static Settled LookedAtInAStruct(ref KeepsInside<Settled> c, in Settled r, Settled v) { c.It = v; return ByAnyReference.ReadOnly(in r); }
    public static bool LookedAtInAStructIs() { var c = new KeepsInside<Settled> { It = new Settled(1) }; return PlaceOfAll.Is(LookedAtInAStruct(ref c, in c.It, new Settled(2)), new Settled(2)); }
    public static Settled WrittenInAnObjectInside(KeepsDeeper<Settled> c, ref Settled r, Settled v) { ByAnyReference.Assign(ref r, v); return c.In.It; }
    public static bool WrittenInAnObjectInsideIs() { var c = new KeepsDeeper<Settled>(new Settled(1)); return PlaceOfAll.Is(WrittenInAnObjectInside(c, ref c.In.It, new Settled(2)), new Settled(2)); }
    public static Settled GivenOutInAnObjectInside(KeepsDeeper<Settled> c, out Settled r, Settled v) { ByAnyReference.Out(out r, in v); return c.In.It; }
    public static bool GivenOutInAnObjectInsideIs() { var c = new KeepsDeeper<Settled>(new Settled(1)); return PlaceOfAll.Is(GivenOutInAnObjectInside(c, out c.In.It, new Settled(2)), new Settled(2)); }
    public static Settled LookedAtInAnObjectInside(KeepsDeeper<Settled> c, in Settled r, Settled v) { c.In.It = v; return ByAnyReference.ReadOnly(in r); }
    public static bool LookedAtInAnObjectInsideIs() { var c = new KeepsDeeper<Settled>(new Settled(1)); return PlaceOfAll.Is(LookedAtInAnObjectInside(c, in c.In.It, new Settled(2)), new Settled(2)); }
    public static Settled WrittenInAStructInside(KeepsDeeper<Settled> c, ref Settled r, Settled v) { ByAnyReference.Assign(ref r, v); return c.Struct.It; }
    public static bool WrittenInAStructInsideIs() { var c = new KeepsDeeper<Settled>(new Settled(1)); return PlaceOfAll.Is(WrittenInAStructInside(c, ref c.Struct.It, new Settled(2)), new Settled(2)); }
    public static Settled GivenOutInAStructInside(KeepsDeeper<Settled> c, out Settled r, Settled v) { ByAnyReference.Out(out r, in v); return c.Struct.It; }
    public static bool GivenOutInAStructInsideIs() { var c = new KeepsDeeper<Settled>(new Settled(1)); return PlaceOfAll.Is(GivenOutInAStructInside(c, out c.Struct.It, new Settled(2)), new Settled(2)); }
    public static Settled LookedAtInAStructInside(KeepsDeeper<Settled> c, in Settled r, Settled v) { c.Struct.It = v; return ByAnyReference.ReadOnly(in r); }
    public static bool LookedAtInAStructInsideIs() { var c = new KeepsDeeper<Settled>(new Settled(1)); return PlaceOfAll.Is(LookedAtInAStructInside(c, in c.Struct.It, new Settled(2)), new Settled(2)); }
    public static Settled WrittenInARowOfStructs(KeepsInside<Settled>[] c, ref Settled r, Settled v) { if (c.Length == 0) return v; ByAnyReference.Assign(ref r, v); return c[0].It; }
    public static bool WrittenInARowOfStructsIs() { KeepsInside<Settled>[] c = [new() { It = new Settled(1) }]; return PlaceOfAll.Is(WrittenInARowOfStructs(c, ref c[0].It, new Settled(2)), new Settled(2)); }
    public static Settled GivenOutInARowOfStructs(KeepsInside<Settled>[] c, out Settled r, Settled v) { if (c.Length == 0) { ByAnyReference.Out(out r, in v); return v; } ByAnyReference.Out(out r, in v); return c[0].It; }
    public static bool GivenOutInARowOfStructsIs() { KeepsInside<Settled>[] c = [new() { It = new Settled(1) }]; return PlaceOfAll.Is(GivenOutInARowOfStructs(c, out c[0].It, new Settled(2)), new Settled(2)); }
    public static Settled LookedAtInARowOfStructs(KeepsInside<Settled>[] c, in Settled r, Settled v) { if (c.Length == 0) return v; c[0].It = v; return ByAnyReference.ReadOnly(in r); }
    public static bool LookedAtInARowOfStructsIs() { KeepsInside<Settled>[] c = [new() { It = new Settled(1) }]; return PlaceOfAll.Is(LookedAtInARowOfStructs(c, in c[0].It, new Settled(2)), new Settled(2)); }
    public static Settled WrittenInARowInside(KeepsRow<Settled> c, ref Settled r, Settled v) { if (c.Row.Length == 0) return v; ByAnyReference.Assign(ref r, v); return c.Row[0]; }
    public static bool WrittenInARowInsideIs() { var c = new KeepsRow<Settled> { Row = [new Settled(1)] }; return PlaceOfAll.Is(WrittenInARowInside(c, ref c.Row[0], new Settled(2)), new Settled(2)); }
    public static Settled GivenOutInARowInside(KeepsRow<Settled> c, out Settled r, Settled v) { if (c.Row.Length == 0) { ByAnyReference.Out(out r, in v); return v; } ByAnyReference.Out(out r, in v); return c.Row[0]; }
    public static bool GivenOutInARowInsideIs() { var c = new KeepsRow<Settled> { Row = [new Settled(1)] }; return PlaceOfAll.Is(GivenOutInARowInside(c, out c.Row[0], new Settled(2)), new Settled(2)); }
    public static Settled LookedAtInARowInside(KeepsRow<Settled> c, in Settled r, Settled v) { if (c.Row.Length == 0) return v; ByAnyReference.Put(c.Row, 0, v); return ByAnyReference.ReadOnly(in r); }
    public static bool LookedAtInARowInsideIs() { var c = new KeepsRow<Settled> { Row = [new Settled(1)] }; return PlaceOfAll.Is(LookedAtInARowInside(c, in c.Row[0], new Settled(2)), new Settled(2)); }
}

internal static class PlaceForSettledOrNull
{
    private static Settled? At(Dictionary<int, Settled?> c) => c.TryGetValue(0, out Settled? it) ? it : new Settled(1);
    public static Settled? WrittenInAnother(ref Settled? c, ref Settled? r, Settled? v) { ByAnyReference.Assign(ref r, v); return ByAnyReference.Read(ref c); }
    public static bool WrittenInAnotherIs() { Settled? c = new Settled(1); return PlaceOfAll.Is(WrittenInAnother(ref c, ref c, new Settled(2)), new Settled(2)); }
    public static Settled? GivenOutInAnother(ref Settled? c, out Settled? r, Settled? v) { ByAnyReference.Out(out r, in v); return ByAnyReference.Read(ref c); }
    public static bool GivenOutInAnotherIs() { Settled? c = new Settled(1); return PlaceOfAll.Is(GivenOutInAnother(ref c, out c, new Settled(2)), new Settled(2)); }
    public static Settled? LookedAtInAnother(ref Settled? c, in Settled? r, Settled? v) { ByAnyReference.Assign(ref c, v); return ByAnyReference.ReadOnly(in r); }
    public static bool LookedAtInAnotherIs() { Settled? c = new Settled(1); return PlaceOfAll.Is(LookedAtInAnother(ref c, in c, new Settled(2)), new Settled(2)); }
    public static Settled? WrittenInARow(Settled?[] c, ref Settled? r, Settled? v) { if (c.Length == 0) return v; ByAnyReference.Assign(ref r, v); return c[0]; }
    public static bool WrittenInARowIs() { Settled?[] c = [new Settled(1)]; return PlaceOfAll.Is(WrittenInARow(c, ref c[0], new Settled(2)), new Settled(2)); }
    public static Settled? GivenOutInARow(Settled?[] c, out Settled? r, Settled? v) { if (c.Length == 0) { ByAnyReference.Out(out r, in v); return v; } ByAnyReference.Out(out r, in v); return c[0]; }
    public static bool GivenOutInARowIs() { Settled?[] c = [new Settled(1)]; return PlaceOfAll.Is(GivenOutInARow(c, out c[0], new Settled(2)), new Settled(2)); }
    public static Settled? LookedAtInARow(Settled?[] c, in Settled? r, Settled? v) { if (c.Length == 0) return v; ByAnyReference.Put(c, 0, v); return ByAnyReference.ReadOnly(in r); }
    public static bool LookedAtInARowIs() { Settled?[] c = [new Settled(1)]; return PlaceOfAll.Is(LookedAtInARow(c, in c[0], new Settled(2)), new Settled(2)); }
    public static Settled? WrittenInAList(List<Settled?> c, ref Settled? r, Settled? v) { if (c.Count == 0) return v; ByAnyReference.Assign(ref r, v); return c[0]; }
    public static bool WrittenInAListIs() { List<Settled?> c = [new Settled(1)]; return PlaceOfAll.Is(WrittenInAList(c, ref CollectionsMarshal.AsSpan(c)[0], new Settled(2)), new Settled(2)); }
    public static Settled? GivenOutInAList(List<Settled?> c, out Settled? r, Settled? v) { if (c.Count == 0) { ByAnyReference.Out(out r, in v); return v; } ByAnyReference.Out(out r, in v); return c[0]; }
    public static bool GivenOutInAListIs() { List<Settled?> c = [new Settled(1)]; return PlaceOfAll.Is(GivenOutInAList(c, out CollectionsMarshal.AsSpan(c)[0], new Settled(2)), new Settled(2)); }
    public static Settled? LookedAtInAList(List<Settled?> c, in Settled? r, Settled? v) { if (c.Count == 0) return v; c[0] = v; return ByAnyReference.ReadOnly(in r); }
    public static bool LookedAtInAListIs() { List<Settled?> c = [new Settled(1)]; return PlaceOfAll.Is(LookedAtInAList(c, in CollectionsMarshal.AsSpan(c)[0], new Settled(2)), new Settled(2)); }
    public static Settled? WrittenInAMap(Dictionary<int, Settled?> c, ref Settled? r, Settled? v) { ByAnyReference.Assign(ref r, v); return At(c); }
    public static bool WrittenInAMapIs() { Dictionary<int, Settled?> c = new() { [0] = new Settled(1) }; return PlaceOfAll.Is(WrittenInAMap(c, ref CollectionsMarshal.GetValueRefOrNullRef(c, 0), new Settled(2)), new Settled(2)); }
    public static Settled? GivenOutInAMap(Dictionary<int, Settled?> c, out Settled? r, Settled? v) { ByAnyReference.Out(out r, in v); return At(c); }
    public static bool GivenOutInAMapIs() { Dictionary<int, Settled?> c = new() { [0] = new Settled(1) }; return PlaceOfAll.Is(GivenOutInAMap(c, out CollectionsMarshal.GetValueRefOrNullRef(c, 0), new Settled(2)), new Settled(2)); }
    public static Settled? LookedAtInAMap(Dictionary<int, Settled?> c, in Settled? r, Settled? v) { c[0] = v; return ByAnyReference.ReadOnly(in r); }
    public static bool LookedAtInAMapIs() { Dictionary<int, Settled?> c = new() { [0] = new Settled(1) }; return PlaceOfAll.Is(LookedAtInAMap(c, in CollectionsMarshal.GetValueRefOrNullRef(c, 0), new Settled(2)), new Settled(2)); }
    public static Settled? WrittenInAField(Keeps<Settled?> c, ref Settled? r, Settled? v) { ByAnyReference.Assign(ref r, v); return c.It; }
    public static bool WrittenInAFieldIs() { var c = new Keeps<Settled?> { It = new Settled(1) }; return PlaceOfAll.Is(WrittenInAField(c, ref c.It, new Settled(2)), new Settled(2)); }
    public static Settled? GivenOutInAField(Keeps<Settled?> c, out Settled? r, Settled? v) { ByAnyReference.Out(out r, in v); return c.It; }
    public static bool GivenOutInAFieldIs() { var c = new Keeps<Settled?> { It = new Settled(1) }; return PlaceOfAll.Is(GivenOutInAField(c, out c.It, new Settled(2)), new Settled(2)); }
    public static Settled? LookedAtInAField(Keeps<Settled?> c, in Settled? r, Settled? v) { c.It = v; return ByAnyReference.ReadOnly(in r); }
    public static bool LookedAtInAFieldIs() { var c = new Keeps<Settled?> { It = new Settled(1) }; return PlaceOfAll.Is(LookedAtInAField(c, in c.It, new Settled(2)), new Settled(2)); }
    public static Settled? WrittenInAFieldOrNull(KeepsPerhaps<Settled> c, ref Settled? r, Settled? v) { ByAnyReference.Assign(ref r, v); return c.It ?? v; }
    public static bool WrittenInAFieldOrNullIs() { var c = new KeepsPerhaps<Settled> { It = new Settled(1) }; return PlaceOfAll.Is(WrittenInAFieldOrNull(c, ref c.It!, new Settled(2)), new Settled(2)); }
    public static Settled? GivenOutInAFieldOrNull(KeepsPerhaps<Settled> c, out Settled? r, Settled? v) { ByAnyReference.Out(out r, in v); return c.It ?? v; }
    public static bool GivenOutInAFieldOrNullIs() { var c = new KeepsPerhaps<Settled> { It = new Settled(1) }; return PlaceOfAll.Is(GivenOutInAFieldOrNull(c, out c.It!, new Settled(2)), new Settled(2)); }
    public static Settled? LookedAtInAFieldOrNull(KeepsPerhaps<Settled> c, in Settled? r, Settled? v) { c.It = v; return ByAnyReference.ReadOnly(in r); }
    public static bool LookedAtInAFieldOrNullIs() { var c = new KeepsPerhaps<Settled> { It = new Settled(1) }; return PlaceOfAll.Is(LookedAtInAFieldOrNull(c, in c.It!, new Settled(2)), new Settled(2)); }
    public static Settled? WrittenInAStruct(ref KeepsInside<Settled?> c, ref Settled? r, Settled? v) { ByAnyReference.Assign(ref r, v); return c.It; }
    public static bool WrittenInAStructIs() { var c = new KeepsInside<Settled?> { It = new Settled(1) }; return PlaceOfAll.Is(WrittenInAStruct(ref c, ref c.It, new Settled(2)), new Settled(2)); }
    public static Settled? GivenOutInAStruct(ref KeepsInside<Settled?> c, out Settled? r, Settled? v) { ByAnyReference.Out(out r, in v); return c.It; }
    public static bool GivenOutInAStructIs() { var c = new KeepsInside<Settled?> { It = new Settled(1) }; return PlaceOfAll.Is(GivenOutInAStruct(ref c, out c.It, new Settled(2)), new Settled(2)); }
    public static Settled? LookedAtInAStruct(ref KeepsInside<Settled?> c, in Settled? r, Settled? v) { c.It = v; return ByAnyReference.ReadOnly(in r); }
    public static bool LookedAtInAStructIs() { var c = new KeepsInside<Settled?> { It = new Settled(1) }; return PlaceOfAll.Is(LookedAtInAStruct(ref c, in c.It, new Settled(2)), new Settled(2)); }
    public static Settled? WrittenInAnObjectInside(KeepsDeeper<Settled?> c, ref Settled? r, Settled? v) { ByAnyReference.Assign(ref r, v); return c.In.It; }
    public static bool WrittenInAnObjectInsideIs() { var c = new KeepsDeeper<Settled?>(new Settled(1)); return PlaceOfAll.Is(WrittenInAnObjectInside(c, ref c.In.It, new Settled(2)), new Settled(2)); }
    public static Settled? GivenOutInAnObjectInside(KeepsDeeper<Settled?> c, out Settled? r, Settled? v) { ByAnyReference.Out(out r, in v); return c.In.It; }
    public static bool GivenOutInAnObjectInsideIs() { var c = new KeepsDeeper<Settled?>(new Settled(1)); return PlaceOfAll.Is(GivenOutInAnObjectInside(c, out c.In.It, new Settled(2)), new Settled(2)); }
    public static Settled? LookedAtInAnObjectInside(KeepsDeeper<Settled?> c, in Settled? r, Settled? v) { c.In.It = v; return ByAnyReference.ReadOnly(in r); }
    public static bool LookedAtInAnObjectInsideIs() { var c = new KeepsDeeper<Settled?>(new Settled(1)); return PlaceOfAll.Is(LookedAtInAnObjectInside(c, in c.In.It, new Settled(2)), new Settled(2)); }
    public static Settled? WrittenInAStructInside(KeepsDeeper<Settled?> c, ref Settled? r, Settled? v) { ByAnyReference.Assign(ref r, v); return c.Struct.It; }
    public static bool WrittenInAStructInsideIs() { var c = new KeepsDeeper<Settled?>(new Settled(1)); return PlaceOfAll.Is(WrittenInAStructInside(c, ref c.Struct.It, new Settled(2)), new Settled(2)); }
    public static Settled? GivenOutInAStructInside(KeepsDeeper<Settled?> c, out Settled? r, Settled? v) { ByAnyReference.Out(out r, in v); return c.Struct.It; }
    public static bool GivenOutInAStructInsideIs() { var c = new KeepsDeeper<Settled?>(new Settled(1)); return PlaceOfAll.Is(GivenOutInAStructInside(c, out c.Struct.It, new Settled(2)), new Settled(2)); }
    public static Settled? LookedAtInAStructInside(KeepsDeeper<Settled?> c, in Settled? r, Settled? v) { c.Struct.It = v; return ByAnyReference.ReadOnly(in r); }
    public static bool LookedAtInAStructInsideIs() { var c = new KeepsDeeper<Settled?>(new Settled(1)); return PlaceOfAll.Is(LookedAtInAStructInside(c, in c.Struct.It, new Settled(2)), new Settled(2)); }
    public static Settled? WrittenInARowOfStructs(KeepsInside<Settled?>[] c, ref Settled? r, Settled? v) { if (c.Length == 0) return v; ByAnyReference.Assign(ref r, v); return c[0].It; }
    public static bool WrittenInARowOfStructsIs() { KeepsInside<Settled?>[] c = [new() { It = new Settled(1) }]; return PlaceOfAll.Is(WrittenInARowOfStructs(c, ref c[0].It, new Settled(2)), new Settled(2)); }
    public static Settled? GivenOutInARowOfStructs(KeepsInside<Settled?>[] c, out Settled? r, Settled? v) { if (c.Length == 0) { ByAnyReference.Out(out r, in v); return v; } ByAnyReference.Out(out r, in v); return c[0].It; }
    public static bool GivenOutInARowOfStructsIs() { KeepsInside<Settled?>[] c = [new() { It = new Settled(1) }]; return PlaceOfAll.Is(GivenOutInARowOfStructs(c, out c[0].It, new Settled(2)), new Settled(2)); }
    public static Settled? LookedAtInARowOfStructs(KeepsInside<Settled?>[] c, in Settled? r, Settled? v) { if (c.Length == 0) return v; c[0].It = v; return ByAnyReference.ReadOnly(in r); }
    public static bool LookedAtInARowOfStructsIs() { KeepsInside<Settled?>[] c = [new() { It = new Settled(1) }]; return PlaceOfAll.Is(LookedAtInARowOfStructs(c, in c[0].It, new Settled(2)), new Settled(2)); }
    public static Settled? WrittenInARowInside(KeepsRow<Settled?> c, ref Settled? r, Settled? v) { if (c.Row.Length == 0) return v; ByAnyReference.Assign(ref r, v); return c.Row[0]; }
    public static bool WrittenInARowInsideIs() { var c = new KeepsRow<Settled?> { Row = [new Settled(1)] }; return PlaceOfAll.Is(WrittenInARowInside(c, ref c.Row[0], new Settled(2)), new Settled(2)); }
    public static Settled? GivenOutInARowInside(KeepsRow<Settled?> c, out Settled? r, Settled? v) { if (c.Row.Length == 0) { ByAnyReference.Out(out r, in v); return v; } ByAnyReference.Out(out r, in v); return c.Row[0]; }
    public static bool GivenOutInARowInsideIs() { var c = new KeepsRow<Settled?> { Row = [new Settled(1)] }; return PlaceOfAll.Is(GivenOutInARowInside(c, out c.Row[0], new Settled(2)), new Settled(2)); }
    public static Settled? LookedAtInARowInside(KeepsRow<Settled?> c, in Settled? r, Settled? v) { if (c.Row.Length == 0) return v; ByAnyReference.Put(c.Row, 0, v); return ByAnyReference.ReadOnly(in r); }
    public static bool LookedAtInARowInsideIs() { var c = new KeepsRow<Settled?> { Row = [new Settled(1)] }; return PlaceOfAll.Is(LookedAtInARowInside(c, in c.Row[0], new Settled(2)), new Settled(2)); }
}

internal static class PlaceForPair
{
    private static (int, int) At(Dictionary<int, (int, int)> c) => c.TryGetValue(0, out (int, int) it) ? it : (1, 1);
    public static (int, int) WrittenInAnother(ref (int, int) c, ref (int, int) r, (int, int) v) { r = v; return c; }
    public static bool WrittenInAnotherIs() { (int, int) c = (1, 1); return PlaceOfAll.Is(WrittenInAnother(ref c, ref c, (2, 2)), (2, 2)); }
    public static (int, int) GivenOutInAnother(ref (int, int) c, out (int, int) r, (int, int) v) { r = v; return c; }
    public static bool GivenOutInAnotherIs() { (int, int) c = (1, 1); return PlaceOfAll.Is(GivenOutInAnother(ref c, out c, (2, 2)), (2, 2)); }
    public static (int, int) LookedAtInAnother(ref (int, int) c, in (int, int) r, (int, int) v) { c = v; return r; }
    public static bool LookedAtInAnotherIs() { (int, int) c = (1, 1); return PlaceOfAll.Is(LookedAtInAnother(ref c, in c, (2, 2)), (2, 2)); }
    public static (int, int) WrittenInARow((int, int)[] c, ref (int, int) r, (int, int) v) { if (c.Length == 0) return v; r = v; return c[0]; }
    public static bool WrittenInARowIs() { (int, int)[] c = [(1, 1)]; return PlaceOfAll.Is(WrittenInARow(c, ref c[0], (2, 2)), (2, 2)); }
    public static (int, int) GivenOutInARow((int, int)[] c, out (int, int) r, (int, int) v) { if (c.Length == 0) { r = v; return v; } r = v; return c[0]; }
    public static bool GivenOutInARowIs() { (int, int)[] c = [(1, 1)]; return PlaceOfAll.Is(GivenOutInARow(c, out c[0], (2, 2)), (2, 2)); }
    public static (int, int) LookedAtInARow((int, int)[] c, in (int, int) r, (int, int) v) { if (c.Length == 0) return v; c[0] = v; return r; }
    public static bool LookedAtInARowIs() { (int, int)[] c = [(1, 1)]; return PlaceOfAll.Is(LookedAtInARow(c, in c[0], (2, 2)), (2, 2)); }
    public static (int, int) WrittenInAList(List<(int, int)> c, ref (int, int) r, (int, int) v) { if (c.Count == 0) return v; r = v; return c[0]; }
    public static bool WrittenInAListIs() { List<(int, int)> c = [(1, 1)]; return PlaceOfAll.Is(WrittenInAList(c, ref CollectionsMarshal.AsSpan(c)[0], (2, 2)), (2, 2)); }
    public static (int, int) GivenOutInAList(List<(int, int)> c, out (int, int) r, (int, int) v) { if (c.Count == 0) { r = v; return v; } r = v; return c[0]; }
    public static bool GivenOutInAListIs() { List<(int, int)> c = [(1, 1)]; return PlaceOfAll.Is(GivenOutInAList(c, out CollectionsMarshal.AsSpan(c)[0], (2, 2)), (2, 2)); }
    public static (int, int) LookedAtInAList(List<(int, int)> c, in (int, int) r, (int, int) v) { if (c.Count == 0) return v; c[0] = v; return r; }
    public static bool LookedAtInAListIs() { List<(int, int)> c = [(1, 1)]; return PlaceOfAll.Is(LookedAtInAList(c, in CollectionsMarshal.AsSpan(c)[0], (2, 2)), (2, 2)); }
    public static (int, int) WrittenInAMap(Dictionary<int, (int, int)> c, ref (int, int) r, (int, int) v) { r = v; return At(c); }
    public static bool WrittenInAMapIs() { Dictionary<int, (int, int)> c = new() { [0] = (1, 1) }; return PlaceOfAll.Is(WrittenInAMap(c, ref CollectionsMarshal.GetValueRefOrNullRef(c, 0), (2, 2)), (2, 2)); }
    public static (int, int) GivenOutInAMap(Dictionary<int, (int, int)> c, out (int, int) r, (int, int) v) { r = v; return At(c); }
    public static bool GivenOutInAMapIs() { Dictionary<int, (int, int)> c = new() { [0] = (1, 1) }; return PlaceOfAll.Is(GivenOutInAMap(c, out CollectionsMarshal.GetValueRefOrNullRef(c, 0), (2, 2)), (2, 2)); }
    public static (int, int) LookedAtInAMap(Dictionary<int, (int, int)> c, in (int, int) r, (int, int) v) { c[0] = v; return r; }
    public static bool LookedAtInAMapIs() { Dictionary<int, (int, int)> c = new() { [0] = (1, 1) }; return PlaceOfAll.Is(LookedAtInAMap(c, in CollectionsMarshal.GetValueRefOrNullRef(c, 0), (2, 2)), (2, 2)); }
    public static (int, int) WrittenInAField(Keeps<(int, int)> c, ref (int, int) r, (int, int) v) { r = v; return c.It; }
    public static bool WrittenInAFieldIs() { var c = new Keeps<(int, int)> { It = (1, 1) }; return PlaceOfAll.Is(WrittenInAField(c, ref c.It, (2, 2)), (2, 2)); }
    public static (int, int) GivenOutInAField(Keeps<(int, int)> c, out (int, int) r, (int, int) v) { r = v; return c.It; }
    public static bool GivenOutInAFieldIs() { var c = new Keeps<(int, int)> { It = (1, 1) }; return PlaceOfAll.Is(GivenOutInAField(c, out c.It, (2, 2)), (2, 2)); }
    public static (int, int) LookedAtInAField(Keeps<(int, int)> c, in (int, int) r, (int, int) v) { c.It = v; return r; }
    public static bool LookedAtInAFieldIs() { var c = new Keeps<(int, int)> { It = (1, 1) }; return PlaceOfAll.Is(LookedAtInAField(c, in c.It, (2, 2)), (2, 2)); }
    public static (int, int) WrittenInAFieldOrNull(KeepsPerhaps<(int, int)> c, ref (int, int) r, (int, int) v) { r = v; return c.It; }
    public static bool WrittenInAFieldOrNullIs() { var c = new KeepsPerhaps<(int, int)> { It = (1, 1) }; return PlaceOfAll.Is(WrittenInAFieldOrNull(c, ref c.It!, (2, 2)), (2, 2)); }
    public static (int, int) GivenOutInAFieldOrNull(KeepsPerhaps<(int, int)> c, out (int, int) r, (int, int) v) { r = v; return c.It; }
    public static bool GivenOutInAFieldOrNullIs() { var c = new KeepsPerhaps<(int, int)> { It = (1, 1) }; return PlaceOfAll.Is(GivenOutInAFieldOrNull(c, out c.It!, (2, 2)), (2, 2)); }
    public static (int, int) LookedAtInAFieldOrNull(KeepsPerhaps<(int, int)> c, in (int, int) r, (int, int) v) { c.It = v; return r; }
    public static bool LookedAtInAFieldOrNullIs() { var c = new KeepsPerhaps<(int, int)> { It = (1, 1) }; return PlaceOfAll.Is(LookedAtInAFieldOrNull(c, in c.It!, (2, 2)), (2, 2)); }
    public static (int, int) WrittenInAStruct(ref KeepsInside<(int, int)> c, ref (int, int) r, (int, int) v) { r = v; return c.It; }
    public static bool WrittenInAStructIs() { var c = new KeepsInside<(int, int)> { It = (1, 1) }; return PlaceOfAll.Is(WrittenInAStruct(ref c, ref c.It, (2, 2)), (2, 2)); }
    public static (int, int) GivenOutInAStruct(ref KeepsInside<(int, int)> c, out (int, int) r, (int, int) v) { r = v; return c.It; }
    public static bool GivenOutInAStructIs() { var c = new KeepsInside<(int, int)> { It = (1, 1) }; return PlaceOfAll.Is(GivenOutInAStruct(ref c, out c.It, (2, 2)), (2, 2)); }
    public static (int, int) LookedAtInAStruct(ref KeepsInside<(int, int)> c, in (int, int) r, (int, int) v) { c.It = v; return r; }
    public static bool LookedAtInAStructIs() { var c = new KeepsInside<(int, int)> { It = (1, 1) }; return PlaceOfAll.Is(LookedAtInAStruct(ref c, in c.It, (2, 2)), (2, 2)); }
    public static (int, int) WrittenInAnObjectInside(KeepsDeeper<(int, int)> c, ref (int, int) r, (int, int) v) { r = v; return c.In.It; }
    public static bool WrittenInAnObjectInsideIs() { var c = new KeepsDeeper<(int, int)>((1, 1)); return PlaceOfAll.Is(WrittenInAnObjectInside(c, ref c.In.It, (2, 2)), (2, 2)); }
    public static (int, int) GivenOutInAnObjectInside(KeepsDeeper<(int, int)> c, out (int, int) r, (int, int) v) { r = v; return c.In.It; }
    public static bool GivenOutInAnObjectInsideIs() { var c = new KeepsDeeper<(int, int)>((1, 1)); return PlaceOfAll.Is(GivenOutInAnObjectInside(c, out c.In.It, (2, 2)), (2, 2)); }
    public static (int, int) LookedAtInAnObjectInside(KeepsDeeper<(int, int)> c, in (int, int) r, (int, int) v) { c.In.It = v; return r; }
    public static bool LookedAtInAnObjectInsideIs() { var c = new KeepsDeeper<(int, int)>((1, 1)); return PlaceOfAll.Is(LookedAtInAnObjectInside(c, in c.In.It, (2, 2)), (2, 2)); }
    public static (int, int) WrittenInAStructInside(KeepsDeeper<(int, int)> c, ref (int, int) r, (int, int) v) { r = v; return c.Struct.It; }
    public static bool WrittenInAStructInsideIs() { var c = new KeepsDeeper<(int, int)>((1, 1)); return PlaceOfAll.Is(WrittenInAStructInside(c, ref c.Struct.It, (2, 2)), (2, 2)); }
    public static (int, int) GivenOutInAStructInside(KeepsDeeper<(int, int)> c, out (int, int) r, (int, int) v) { r = v; return c.Struct.It; }
    public static bool GivenOutInAStructInsideIs() { var c = new KeepsDeeper<(int, int)>((1, 1)); return PlaceOfAll.Is(GivenOutInAStructInside(c, out c.Struct.It, (2, 2)), (2, 2)); }
    public static (int, int) LookedAtInAStructInside(KeepsDeeper<(int, int)> c, in (int, int) r, (int, int) v) { c.Struct.It = v; return r; }
    public static bool LookedAtInAStructInsideIs() { var c = new KeepsDeeper<(int, int)>((1, 1)); return PlaceOfAll.Is(LookedAtInAStructInside(c, in c.Struct.It, (2, 2)), (2, 2)); }
    public static (int, int) WrittenInARowOfStructs(KeepsInside<(int, int)>[] c, ref (int, int) r, (int, int) v) { if (c.Length == 0) return v; r = v; return c[0].It; }
    public static bool WrittenInARowOfStructsIs() { KeepsInside<(int, int)>[] c = [new() { It = (1, 1) }]; return PlaceOfAll.Is(WrittenInARowOfStructs(c, ref c[0].It, (2, 2)), (2, 2)); }
    public static (int, int) GivenOutInARowOfStructs(KeepsInside<(int, int)>[] c, out (int, int) r, (int, int) v) { if (c.Length == 0) { r = v; return v; } r = v; return c[0].It; }
    public static bool GivenOutInARowOfStructsIs() { KeepsInside<(int, int)>[] c = [new() { It = (1, 1) }]; return PlaceOfAll.Is(GivenOutInARowOfStructs(c, out c[0].It, (2, 2)), (2, 2)); }
    public static (int, int) LookedAtInARowOfStructs(KeepsInside<(int, int)>[] c, in (int, int) r, (int, int) v) { if (c.Length == 0) return v; c[0].It = v; return r; }
    public static bool LookedAtInARowOfStructsIs() { KeepsInside<(int, int)>[] c = [new() { It = (1, 1) }]; return PlaceOfAll.Is(LookedAtInARowOfStructs(c, in c[0].It, (2, 2)), (2, 2)); }
    public static (int, int) WrittenInARowInside(KeepsRow<(int, int)> c, ref (int, int) r, (int, int) v) { if (c.Row.Length == 0) return v; r = v; return c.Row[0]; }
    public static bool WrittenInARowInsideIs() { var c = new KeepsRow<(int, int)> { Row = [(1, 1)] }; return PlaceOfAll.Is(WrittenInARowInside(c, ref c.Row[0], (2, 2)), (2, 2)); }
    public static (int, int) GivenOutInARowInside(KeepsRow<(int, int)> c, out (int, int) r, (int, int) v) { if (c.Row.Length == 0) { r = v; return v; } r = v; return c.Row[0]; }
    public static bool GivenOutInARowInsideIs() { var c = new KeepsRow<(int, int)> { Row = [(1, 1)] }; return PlaceOfAll.Is(GivenOutInARowInside(c, out c.Row[0], (2, 2)), (2, 2)); }
    public static (int, int) LookedAtInARowInside(KeepsRow<(int, int)> c, in (int, int) r, (int, int) v) { if (c.Row.Length == 0) return v; c.Row[0] = v; return r; }
    public static bool LookedAtInARowInsideIs() { var c = new KeepsRow<(int, int)> { Row = [(1, 1)] }; return PlaceOfAll.Is(LookedAtInARowInside(c, in c.Row[0], (2, 2)), (2, 2)); }
}

internal static class PlaceForNumberOrNull
{
    private static int? At(Dictionary<int, int?> c) => c.TryGetValue(0, out int? it) ? it : 1;
    public static int? WrittenInAnother(ref int? c, ref int? r, int? v) { r = v; return c; }
    public static bool WrittenInAnotherIs() { int? c = 1; return PlaceOfAll.Is(WrittenInAnother(ref c, ref c, 2), 2); }
    public static int? GivenOutInAnother(ref int? c, out int? r, int? v) { r = v; return c; }
    public static bool GivenOutInAnotherIs() { int? c = 1; return PlaceOfAll.Is(GivenOutInAnother(ref c, out c, 2), 2); }
    public static int? LookedAtInAnother(ref int? c, in int? r, int? v) { c = v; return r; }
    public static bool LookedAtInAnotherIs() { int? c = 1; return PlaceOfAll.Is(LookedAtInAnother(ref c, in c, 2), 2); }
    public static int? WrittenInARow(int?[] c, ref int? r, int? v) { if (c.Length == 0) return v; r = v; return c[0]; }
    public static bool WrittenInARowIs() { int?[] c = [1]; return PlaceOfAll.Is(WrittenInARow(c, ref c[0], 2), 2); }
    public static int? GivenOutInARow(int?[] c, out int? r, int? v) { if (c.Length == 0) { r = v; return v; } r = v; return c[0]; }
    public static bool GivenOutInARowIs() { int?[] c = [1]; return PlaceOfAll.Is(GivenOutInARow(c, out c[0], 2), 2); }
    public static int? LookedAtInARow(int?[] c, in int? r, int? v) { if (c.Length == 0) return v; c[0] = v; return r; }
    public static bool LookedAtInARowIs() { int?[] c = [1]; return PlaceOfAll.Is(LookedAtInARow(c, in c[0], 2), 2); }
    public static int? WrittenInAList(List<int?> c, ref int? r, int? v) { if (c.Count == 0) return v; r = v; return c[0]; }
    public static bool WrittenInAListIs() { List<int?> c = [1]; return PlaceOfAll.Is(WrittenInAList(c, ref CollectionsMarshal.AsSpan(c)[0], 2), 2); }
    public static int? GivenOutInAList(List<int?> c, out int? r, int? v) { if (c.Count == 0) { r = v; return v; } r = v; return c[0]; }
    public static bool GivenOutInAListIs() { List<int?> c = [1]; return PlaceOfAll.Is(GivenOutInAList(c, out CollectionsMarshal.AsSpan(c)[0], 2), 2); }
    public static int? LookedAtInAList(List<int?> c, in int? r, int? v) { if (c.Count == 0) return v; c[0] = v; return r; }
    public static bool LookedAtInAListIs() { List<int?> c = [1]; return PlaceOfAll.Is(LookedAtInAList(c, in CollectionsMarshal.AsSpan(c)[0], 2), 2); }
    public static int? WrittenInAMap(Dictionary<int, int?> c, ref int? r, int? v) { r = v; return At(c); }
    public static bool WrittenInAMapIs() { Dictionary<int, int?> c = new() { [0] = 1 }; return PlaceOfAll.Is(WrittenInAMap(c, ref CollectionsMarshal.GetValueRefOrNullRef(c, 0), 2), 2); }
    public static int? GivenOutInAMap(Dictionary<int, int?> c, out int? r, int? v) { r = v; return At(c); }
    public static bool GivenOutInAMapIs() { Dictionary<int, int?> c = new() { [0] = 1 }; return PlaceOfAll.Is(GivenOutInAMap(c, out CollectionsMarshal.GetValueRefOrNullRef(c, 0), 2), 2); }
    public static int? LookedAtInAMap(Dictionary<int, int?> c, in int? r, int? v) { c[0] = v; return r; }
    public static bool LookedAtInAMapIs() { Dictionary<int, int?> c = new() { [0] = 1 }; return PlaceOfAll.Is(LookedAtInAMap(c, in CollectionsMarshal.GetValueRefOrNullRef(c, 0), 2), 2); }
    public static int? WrittenInAField(Keeps<int?> c, ref int? r, int? v) { r = v; return c.It; }
    public static bool WrittenInAFieldIs() { var c = new Keeps<int?> { It = 1 }; return PlaceOfAll.Is(WrittenInAField(c, ref c.It, 2), 2); }
    public static int? GivenOutInAField(Keeps<int?> c, out int? r, int? v) { r = v; return c.It; }
    public static bool GivenOutInAFieldIs() { var c = new Keeps<int?> { It = 1 }; return PlaceOfAll.Is(GivenOutInAField(c, out c.It, 2), 2); }
    public static int? LookedAtInAField(Keeps<int?> c, in int? r, int? v) { c.It = v; return r; }
    public static bool LookedAtInAFieldIs() { var c = new Keeps<int?> { It = 1 }; return PlaceOfAll.Is(LookedAtInAField(c, in c.It, 2), 2); }
    public static int? WrittenInAFieldOrNull(KeepsPerhaps<int?> c, ref int? r, int? v) { r = v; return c.It; }
    public static bool WrittenInAFieldOrNullIs() { var c = new KeepsPerhaps<int?> { It = 1 }; return PlaceOfAll.Is(WrittenInAFieldOrNull(c, ref c.It!, 2), 2); }
    public static int? GivenOutInAFieldOrNull(KeepsPerhaps<int?> c, out int? r, int? v) { r = v; return c.It; }
    public static bool GivenOutInAFieldOrNullIs() { var c = new KeepsPerhaps<int?> { It = 1 }; return PlaceOfAll.Is(GivenOutInAFieldOrNull(c, out c.It!, 2), 2); }
    public static int? LookedAtInAFieldOrNull(KeepsPerhaps<int?> c, in int? r, int? v) { c.It = v; return r; }
    public static bool LookedAtInAFieldOrNullIs() { var c = new KeepsPerhaps<int?> { It = 1 }; return PlaceOfAll.Is(LookedAtInAFieldOrNull(c, in c.It!, 2), 2); }
    public static int? WrittenInAStruct(ref KeepsInside<int?> c, ref int? r, int? v) { r = v; return c.It; }
    public static bool WrittenInAStructIs() { var c = new KeepsInside<int?> { It = 1 }; return PlaceOfAll.Is(WrittenInAStruct(ref c, ref c.It, 2), 2); }
    public static int? GivenOutInAStruct(ref KeepsInside<int?> c, out int? r, int? v) { r = v; return c.It; }
    public static bool GivenOutInAStructIs() { var c = new KeepsInside<int?> { It = 1 }; return PlaceOfAll.Is(GivenOutInAStruct(ref c, out c.It, 2), 2); }
    public static int? LookedAtInAStruct(ref KeepsInside<int?> c, in int? r, int? v) { c.It = v; return r; }
    public static bool LookedAtInAStructIs() { var c = new KeepsInside<int?> { It = 1 }; return PlaceOfAll.Is(LookedAtInAStruct(ref c, in c.It, 2), 2); }
    public static int? WrittenInAnObjectInside(KeepsDeeper<int?> c, ref int? r, int? v) { r = v; return c.In.It; }
    public static bool WrittenInAnObjectInsideIs() { var c = new KeepsDeeper<int?>(1); return PlaceOfAll.Is(WrittenInAnObjectInside(c, ref c.In.It, 2), 2); }
    public static int? GivenOutInAnObjectInside(KeepsDeeper<int?> c, out int? r, int? v) { r = v; return c.In.It; }
    public static bool GivenOutInAnObjectInsideIs() { var c = new KeepsDeeper<int?>(1); return PlaceOfAll.Is(GivenOutInAnObjectInside(c, out c.In.It, 2), 2); }
    public static int? LookedAtInAnObjectInside(KeepsDeeper<int?> c, in int? r, int? v) { c.In.It = v; return r; }
    public static bool LookedAtInAnObjectInsideIs() { var c = new KeepsDeeper<int?>(1); return PlaceOfAll.Is(LookedAtInAnObjectInside(c, in c.In.It, 2), 2); }
    public static int? WrittenInAStructInside(KeepsDeeper<int?> c, ref int? r, int? v) { r = v; return c.Struct.It; }
    public static bool WrittenInAStructInsideIs() { var c = new KeepsDeeper<int?>(1); return PlaceOfAll.Is(WrittenInAStructInside(c, ref c.Struct.It, 2), 2); }
    public static int? GivenOutInAStructInside(KeepsDeeper<int?> c, out int? r, int? v) { r = v; return c.Struct.It; }
    public static bool GivenOutInAStructInsideIs() { var c = new KeepsDeeper<int?>(1); return PlaceOfAll.Is(GivenOutInAStructInside(c, out c.Struct.It, 2), 2); }
    public static int? LookedAtInAStructInside(KeepsDeeper<int?> c, in int? r, int? v) { c.Struct.It = v; return r; }
    public static bool LookedAtInAStructInsideIs() { var c = new KeepsDeeper<int?>(1); return PlaceOfAll.Is(LookedAtInAStructInside(c, in c.Struct.It, 2), 2); }
    public static int? WrittenInARowOfStructs(KeepsInside<int?>[] c, ref int? r, int? v) { if (c.Length == 0) return v; r = v; return c[0].It; }
    public static bool WrittenInARowOfStructsIs() { KeepsInside<int?>[] c = [new() { It = 1 }]; return PlaceOfAll.Is(WrittenInARowOfStructs(c, ref c[0].It, 2), 2); }
    public static int? GivenOutInARowOfStructs(KeepsInside<int?>[] c, out int? r, int? v) { if (c.Length == 0) { r = v; return v; } r = v; return c[0].It; }
    public static bool GivenOutInARowOfStructsIs() { KeepsInside<int?>[] c = [new() { It = 1 }]; return PlaceOfAll.Is(GivenOutInARowOfStructs(c, out c[0].It, 2), 2); }
    public static int? LookedAtInARowOfStructs(KeepsInside<int?>[] c, in int? r, int? v) { if (c.Length == 0) return v; c[0].It = v; return r; }
    public static bool LookedAtInARowOfStructsIs() { KeepsInside<int?>[] c = [new() { It = 1 }]; return PlaceOfAll.Is(LookedAtInARowOfStructs(c, in c[0].It, 2), 2); }
    public static int? WrittenInARowInside(KeepsRow<int?> c, ref int? r, int? v) { if (c.Row.Length == 0) return v; r = v; return c.Row[0]; }
    public static bool WrittenInARowInsideIs() { var c = new KeepsRow<int?> { Row = [1] }; return PlaceOfAll.Is(WrittenInARowInside(c, ref c.Row[0], 2), 2); }
    public static int? GivenOutInARowInside(KeepsRow<int?> c, out int? r, int? v) { if (c.Row.Length == 0) { r = v; return v; } r = v; return c.Row[0]; }
    public static bool GivenOutInARowInsideIs() { var c = new KeepsRow<int?> { Row = [1] }; return PlaceOfAll.Is(GivenOutInARowInside(c, out c.Row[0], 2), 2); }
    public static int? LookedAtInARowInside(KeepsRow<int?> c, in int? r, int? v) { if (c.Row.Length == 0) return v; c.Row[0] = v; return r; }
    public static bool LookedAtInARowInsideIs() { var c = new KeepsRow<int?> { Row = [1] }; return PlaceOfAll.Is(LookedAtInARowInside(c, in c.Row[0], 2), 2); }
}

internal static class PlaceForDecimal
{
    private static decimal At(Dictionary<int, decimal> c) => c.TryGetValue(0, out decimal it) ? it : 1m;
    public static decimal WrittenInAnother(ref decimal c, ref decimal r, decimal v) { r = v; return c; }
    public static bool WrittenInAnotherIs() { decimal c = 1m; return PlaceOfAll.Is(WrittenInAnother(ref c, ref c, 2m), 2m); }
    public static decimal GivenOutInAnother(ref decimal c, out decimal r, decimal v) { r = v; return c; }
    public static bool GivenOutInAnotherIs() { decimal c = 1m; return PlaceOfAll.Is(GivenOutInAnother(ref c, out c, 2m), 2m); }
    public static decimal LookedAtInAnother(ref decimal c, in decimal r, decimal v) { c = v; return r; }
    public static bool LookedAtInAnotherIs() { decimal c = 1m; return PlaceOfAll.Is(LookedAtInAnother(ref c, in c, 2m), 2m); }
    public static decimal WrittenInARow(decimal[] c, ref decimal r, decimal v) { if (c.Length == 0) return v; r = v; return c[0]; }
    public static bool WrittenInARowIs() { decimal[] c = [1m]; return PlaceOfAll.Is(WrittenInARow(c, ref c[0], 2m), 2m); }
    public static decimal GivenOutInARow(decimal[] c, out decimal r, decimal v) { if (c.Length == 0) { r = v; return v; } r = v; return c[0]; }
    public static bool GivenOutInARowIs() { decimal[] c = [1m]; return PlaceOfAll.Is(GivenOutInARow(c, out c[0], 2m), 2m); }
    public static decimal LookedAtInARow(decimal[] c, in decimal r, decimal v) { if (c.Length == 0) return v; c[0] = v; return r; }
    public static bool LookedAtInARowIs() { decimal[] c = [1m]; return PlaceOfAll.Is(LookedAtInARow(c, in c[0], 2m), 2m); }
    public static decimal WrittenInAList(List<decimal> c, ref decimal r, decimal v) { if (c.Count == 0) return v; r = v; return c[0]; }
    public static bool WrittenInAListIs() { List<decimal> c = [1m]; return PlaceOfAll.Is(WrittenInAList(c, ref CollectionsMarshal.AsSpan(c)[0], 2m), 2m); }
    public static decimal GivenOutInAList(List<decimal> c, out decimal r, decimal v) { if (c.Count == 0) { r = v; return v; } r = v; return c[0]; }
    public static bool GivenOutInAListIs() { List<decimal> c = [1m]; return PlaceOfAll.Is(GivenOutInAList(c, out CollectionsMarshal.AsSpan(c)[0], 2m), 2m); }
    public static decimal LookedAtInAList(List<decimal> c, in decimal r, decimal v) { if (c.Count == 0) return v; c[0] = v; return r; }
    public static bool LookedAtInAListIs() { List<decimal> c = [1m]; return PlaceOfAll.Is(LookedAtInAList(c, in CollectionsMarshal.AsSpan(c)[0], 2m), 2m); }
    public static decimal WrittenInAMap(Dictionary<int, decimal> c, ref decimal r, decimal v) { r = v; return At(c); }
    public static bool WrittenInAMapIs() { Dictionary<int, decimal> c = new() { [0] = 1m }; return PlaceOfAll.Is(WrittenInAMap(c, ref CollectionsMarshal.GetValueRefOrNullRef(c, 0), 2m), 2m); }
    public static decimal GivenOutInAMap(Dictionary<int, decimal> c, out decimal r, decimal v) { r = v; return At(c); }
    public static bool GivenOutInAMapIs() { Dictionary<int, decimal> c = new() { [0] = 1m }; return PlaceOfAll.Is(GivenOutInAMap(c, out CollectionsMarshal.GetValueRefOrNullRef(c, 0), 2m), 2m); }
    public static decimal LookedAtInAMap(Dictionary<int, decimal> c, in decimal r, decimal v) { c[0] = v; return r; }
    public static bool LookedAtInAMapIs() { Dictionary<int, decimal> c = new() { [0] = 1m }; return PlaceOfAll.Is(LookedAtInAMap(c, in CollectionsMarshal.GetValueRefOrNullRef(c, 0), 2m), 2m); }
    public static decimal WrittenInAField(Keeps<decimal> c, ref decimal r, decimal v) { r = v; return c.It; }
    public static bool WrittenInAFieldIs() { var c = new Keeps<decimal> { It = 1m }; return PlaceOfAll.Is(WrittenInAField(c, ref c.It, 2m), 2m); }
    public static decimal GivenOutInAField(Keeps<decimal> c, out decimal r, decimal v) { r = v; return c.It; }
    public static bool GivenOutInAFieldIs() { var c = new Keeps<decimal> { It = 1m }; return PlaceOfAll.Is(GivenOutInAField(c, out c.It, 2m), 2m); }
    public static decimal LookedAtInAField(Keeps<decimal> c, in decimal r, decimal v) { c.It = v; return r; }
    public static bool LookedAtInAFieldIs() { var c = new Keeps<decimal> { It = 1m }; return PlaceOfAll.Is(LookedAtInAField(c, in c.It, 2m), 2m); }
    public static decimal WrittenInAFieldOrNull(KeepsPerhaps<decimal> c, ref decimal r, decimal v) { r = v; return c.It; }
    public static bool WrittenInAFieldOrNullIs() { var c = new KeepsPerhaps<decimal> { It = 1m }; return PlaceOfAll.Is(WrittenInAFieldOrNull(c, ref c.It!, 2m), 2m); }
    public static decimal GivenOutInAFieldOrNull(KeepsPerhaps<decimal> c, out decimal r, decimal v) { r = v; return c.It; }
    public static bool GivenOutInAFieldOrNullIs() { var c = new KeepsPerhaps<decimal> { It = 1m }; return PlaceOfAll.Is(GivenOutInAFieldOrNull(c, out c.It!, 2m), 2m); }
    public static decimal LookedAtInAFieldOrNull(KeepsPerhaps<decimal> c, in decimal r, decimal v) { c.It = v; return r; }
    public static bool LookedAtInAFieldOrNullIs() { var c = new KeepsPerhaps<decimal> { It = 1m }; return PlaceOfAll.Is(LookedAtInAFieldOrNull(c, in c.It!, 2m), 2m); }
    public static decimal WrittenInAStruct(ref KeepsInside<decimal> c, ref decimal r, decimal v) { r = v; return c.It; }
    public static bool WrittenInAStructIs() { var c = new KeepsInside<decimal> { It = 1m }; return PlaceOfAll.Is(WrittenInAStruct(ref c, ref c.It, 2m), 2m); }
    public static decimal GivenOutInAStruct(ref KeepsInside<decimal> c, out decimal r, decimal v) { r = v; return c.It; }
    public static bool GivenOutInAStructIs() { var c = new KeepsInside<decimal> { It = 1m }; return PlaceOfAll.Is(GivenOutInAStruct(ref c, out c.It, 2m), 2m); }
    public static decimal LookedAtInAStruct(ref KeepsInside<decimal> c, in decimal r, decimal v) { c.It = v; return r; }
    public static bool LookedAtInAStructIs() { var c = new KeepsInside<decimal> { It = 1m }; return PlaceOfAll.Is(LookedAtInAStruct(ref c, in c.It, 2m), 2m); }
    public static decimal WrittenInAnObjectInside(KeepsDeeper<decimal> c, ref decimal r, decimal v) { r = v; return c.In.It; }
    public static bool WrittenInAnObjectInsideIs() { var c = new KeepsDeeper<decimal>(1m); return PlaceOfAll.Is(WrittenInAnObjectInside(c, ref c.In.It, 2m), 2m); }
    public static decimal GivenOutInAnObjectInside(KeepsDeeper<decimal> c, out decimal r, decimal v) { r = v; return c.In.It; }
    public static bool GivenOutInAnObjectInsideIs() { var c = new KeepsDeeper<decimal>(1m); return PlaceOfAll.Is(GivenOutInAnObjectInside(c, out c.In.It, 2m), 2m); }
    public static decimal LookedAtInAnObjectInside(KeepsDeeper<decimal> c, in decimal r, decimal v) { c.In.It = v; return r; }
    public static bool LookedAtInAnObjectInsideIs() { var c = new KeepsDeeper<decimal>(1m); return PlaceOfAll.Is(LookedAtInAnObjectInside(c, in c.In.It, 2m), 2m); }
    public static decimal WrittenInAStructInside(KeepsDeeper<decimal> c, ref decimal r, decimal v) { r = v; return c.Struct.It; }
    public static bool WrittenInAStructInsideIs() { var c = new KeepsDeeper<decimal>(1m); return PlaceOfAll.Is(WrittenInAStructInside(c, ref c.Struct.It, 2m), 2m); }
    public static decimal GivenOutInAStructInside(KeepsDeeper<decimal> c, out decimal r, decimal v) { r = v; return c.Struct.It; }
    public static bool GivenOutInAStructInsideIs() { var c = new KeepsDeeper<decimal>(1m); return PlaceOfAll.Is(GivenOutInAStructInside(c, out c.Struct.It, 2m), 2m); }
    public static decimal LookedAtInAStructInside(KeepsDeeper<decimal> c, in decimal r, decimal v) { c.Struct.It = v; return r; }
    public static bool LookedAtInAStructInsideIs() { var c = new KeepsDeeper<decimal>(1m); return PlaceOfAll.Is(LookedAtInAStructInside(c, in c.Struct.It, 2m), 2m); }
    public static decimal WrittenInARowOfStructs(KeepsInside<decimal>[] c, ref decimal r, decimal v) { if (c.Length == 0) return v; r = v; return c[0].It; }
    public static bool WrittenInARowOfStructsIs() { KeepsInside<decimal>[] c = [new() { It = 1m }]; return PlaceOfAll.Is(WrittenInARowOfStructs(c, ref c[0].It, 2m), 2m); }
    public static decimal GivenOutInARowOfStructs(KeepsInside<decimal>[] c, out decimal r, decimal v) { if (c.Length == 0) { r = v; return v; } r = v; return c[0].It; }
    public static bool GivenOutInARowOfStructsIs() { KeepsInside<decimal>[] c = [new() { It = 1m }]; return PlaceOfAll.Is(GivenOutInARowOfStructs(c, out c[0].It, 2m), 2m); }
    public static decimal LookedAtInARowOfStructs(KeepsInside<decimal>[] c, in decimal r, decimal v) { if (c.Length == 0) return v; c[0].It = v; return r; }
    public static bool LookedAtInARowOfStructsIs() { KeepsInside<decimal>[] c = [new() { It = 1m }]; return PlaceOfAll.Is(LookedAtInARowOfStructs(c, in c[0].It, 2m), 2m); }
    public static decimal WrittenInARowInside(KeepsRow<decimal> c, ref decimal r, decimal v) { if (c.Row.Length == 0) return v; r = v; return c.Row[0]; }
    public static bool WrittenInARowInsideIs() { var c = new KeepsRow<decimal> { Row = [1m] }; return PlaceOfAll.Is(WrittenInARowInside(c, ref c.Row[0], 2m), 2m); }
    public static decimal GivenOutInARowInside(KeepsRow<decimal> c, out decimal r, decimal v) { if (c.Row.Length == 0) { r = v; return v; } r = v; return c.Row[0]; }
    public static bool GivenOutInARowInsideIs() { var c = new KeepsRow<decimal> { Row = [1m] }; return PlaceOfAll.Is(GivenOutInARowInside(c, out c.Row[0], 2m), 2m); }
    public static decimal LookedAtInARowInside(KeepsRow<decimal> c, in decimal r, decimal v) { if (c.Row.Length == 0) return v; c.Row[0] = v; return r; }
    public static bool LookedAtInARowInsideIs() { var c = new KeepsRow<decimal> { Row = [1m] }; return PlaceOfAll.Is(LookedAtInARowInside(c, in c.Row[0], 2m), 2m); }
}

internal static class PlaceForLarge
{
    private static System.Numerics.BigInteger At(Dictionary<int, System.Numerics.BigInteger> c) => c.TryGetValue(0, out System.Numerics.BigInteger it) ? it : 1;
    public static System.Numerics.BigInteger WrittenInAnother(ref System.Numerics.BigInteger c, ref System.Numerics.BigInteger r, System.Numerics.BigInteger v) { r = v; return c; }
    public static bool WrittenInAnotherIs() { System.Numerics.BigInteger c = 1; return PlaceOfAll.Is(WrittenInAnother(ref c, ref c, 2), 2); }
    public static System.Numerics.BigInteger GivenOutInAnother(ref System.Numerics.BigInteger c, out System.Numerics.BigInteger r, System.Numerics.BigInteger v) { r = v; return c; }
    public static bool GivenOutInAnotherIs() { System.Numerics.BigInteger c = 1; return PlaceOfAll.Is(GivenOutInAnother(ref c, out c, 2), 2); }
    public static System.Numerics.BigInteger LookedAtInAnother(ref System.Numerics.BigInteger c, in System.Numerics.BigInteger r, System.Numerics.BigInteger v) { c = v; return r; }
    public static bool LookedAtInAnotherIs() { System.Numerics.BigInteger c = 1; return PlaceOfAll.Is(LookedAtInAnother(ref c, in c, 2), 2); }
    public static System.Numerics.BigInteger WrittenInARow(System.Numerics.BigInteger[] c, ref System.Numerics.BigInteger r, System.Numerics.BigInteger v) { if (c.Length == 0) return v; r = v; return c[0]; }
    public static bool WrittenInARowIs() { System.Numerics.BigInteger[] c = [1]; return PlaceOfAll.Is(WrittenInARow(c, ref c[0], 2), 2); }
    public static System.Numerics.BigInteger GivenOutInARow(System.Numerics.BigInteger[] c, out System.Numerics.BigInteger r, System.Numerics.BigInteger v) { if (c.Length == 0) { r = v; return v; } r = v; return c[0]; }
    public static bool GivenOutInARowIs() { System.Numerics.BigInteger[] c = [1]; return PlaceOfAll.Is(GivenOutInARow(c, out c[0], 2), 2); }
    public static System.Numerics.BigInteger LookedAtInARow(System.Numerics.BigInteger[] c, in System.Numerics.BigInteger r, System.Numerics.BigInteger v) { if (c.Length == 0) return v; c[0] = v; return r; }
    public static bool LookedAtInARowIs() { System.Numerics.BigInteger[] c = [1]; return PlaceOfAll.Is(LookedAtInARow(c, in c[0], 2), 2); }
    public static System.Numerics.BigInteger WrittenInAList(List<System.Numerics.BigInteger> c, ref System.Numerics.BigInteger r, System.Numerics.BigInteger v) { if (c.Count == 0) return v; r = v; return c[0]; }
    public static bool WrittenInAListIs() { List<System.Numerics.BigInteger> c = [1]; return PlaceOfAll.Is(WrittenInAList(c, ref CollectionsMarshal.AsSpan(c)[0], 2), 2); }
    public static System.Numerics.BigInteger GivenOutInAList(List<System.Numerics.BigInteger> c, out System.Numerics.BigInteger r, System.Numerics.BigInteger v) { if (c.Count == 0) { r = v; return v; } r = v; return c[0]; }
    public static bool GivenOutInAListIs() { List<System.Numerics.BigInteger> c = [1]; return PlaceOfAll.Is(GivenOutInAList(c, out CollectionsMarshal.AsSpan(c)[0], 2), 2); }
    public static System.Numerics.BigInteger LookedAtInAList(List<System.Numerics.BigInteger> c, in System.Numerics.BigInteger r, System.Numerics.BigInteger v) { if (c.Count == 0) return v; c[0] = v; return r; }
    public static bool LookedAtInAListIs() { List<System.Numerics.BigInteger> c = [1]; return PlaceOfAll.Is(LookedAtInAList(c, in CollectionsMarshal.AsSpan(c)[0], 2), 2); }
    public static System.Numerics.BigInteger WrittenInAMap(Dictionary<int, System.Numerics.BigInteger> c, ref System.Numerics.BigInteger r, System.Numerics.BigInteger v) { r = v; return At(c); }
    public static bool WrittenInAMapIs() { Dictionary<int, System.Numerics.BigInteger> c = new() { [0] = 1 }; return PlaceOfAll.Is(WrittenInAMap(c, ref CollectionsMarshal.GetValueRefOrNullRef(c, 0), 2), 2); }
    public static System.Numerics.BigInteger GivenOutInAMap(Dictionary<int, System.Numerics.BigInteger> c, out System.Numerics.BigInteger r, System.Numerics.BigInteger v) { r = v; return At(c); }
    public static bool GivenOutInAMapIs() { Dictionary<int, System.Numerics.BigInteger> c = new() { [0] = 1 }; return PlaceOfAll.Is(GivenOutInAMap(c, out CollectionsMarshal.GetValueRefOrNullRef(c, 0), 2), 2); }
    public static System.Numerics.BigInteger LookedAtInAMap(Dictionary<int, System.Numerics.BigInteger> c, in System.Numerics.BigInteger r, System.Numerics.BigInteger v) { c[0] = v; return r; }
    public static bool LookedAtInAMapIs() { Dictionary<int, System.Numerics.BigInteger> c = new() { [0] = 1 }; return PlaceOfAll.Is(LookedAtInAMap(c, in CollectionsMarshal.GetValueRefOrNullRef(c, 0), 2), 2); }
    public static System.Numerics.BigInteger WrittenInAField(Keeps<System.Numerics.BigInteger> c, ref System.Numerics.BigInteger r, System.Numerics.BigInteger v) { r = v; return c.It; }
    public static bool WrittenInAFieldIs() { var c = new Keeps<System.Numerics.BigInteger> { It = 1 }; return PlaceOfAll.Is(WrittenInAField(c, ref c.It, 2), 2); }
    public static System.Numerics.BigInteger GivenOutInAField(Keeps<System.Numerics.BigInteger> c, out System.Numerics.BigInteger r, System.Numerics.BigInteger v) { r = v; return c.It; }
    public static bool GivenOutInAFieldIs() { var c = new Keeps<System.Numerics.BigInteger> { It = 1 }; return PlaceOfAll.Is(GivenOutInAField(c, out c.It, 2), 2); }
    public static System.Numerics.BigInteger LookedAtInAField(Keeps<System.Numerics.BigInteger> c, in System.Numerics.BigInteger r, System.Numerics.BigInteger v) { c.It = v; return r; }
    public static bool LookedAtInAFieldIs() { var c = new Keeps<System.Numerics.BigInteger> { It = 1 }; return PlaceOfAll.Is(LookedAtInAField(c, in c.It, 2), 2); }
    public static System.Numerics.BigInteger WrittenInAFieldOrNull(KeepsPerhaps<System.Numerics.BigInteger> c, ref System.Numerics.BigInteger r, System.Numerics.BigInteger v) { r = v; return c.It; }
    public static bool WrittenInAFieldOrNullIs() { var c = new KeepsPerhaps<System.Numerics.BigInteger> { It = 1 }; return PlaceOfAll.Is(WrittenInAFieldOrNull(c, ref c.It!, 2), 2); }
    public static System.Numerics.BigInteger GivenOutInAFieldOrNull(KeepsPerhaps<System.Numerics.BigInteger> c, out System.Numerics.BigInteger r, System.Numerics.BigInteger v) { r = v; return c.It; }
    public static bool GivenOutInAFieldOrNullIs() { var c = new KeepsPerhaps<System.Numerics.BigInteger> { It = 1 }; return PlaceOfAll.Is(GivenOutInAFieldOrNull(c, out c.It!, 2), 2); }
    public static System.Numerics.BigInteger LookedAtInAFieldOrNull(KeepsPerhaps<System.Numerics.BigInteger> c, in System.Numerics.BigInteger r, System.Numerics.BigInteger v) { c.It = v; return r; }
    public static bool LookedAtInAFieldOrNullIs() { var c = new KeepsPerhaps<System.Numerics.BigInteger> { It = 1 }; return PlaceOfAll.Is(LookedAtInAFieldOrNull(c, in c.It!, 2), 2); }
    public static System.Numerics.BigInteger WrittenInAStruct(ref KeepsInside<System.Numerics.BigInteger> c, ref System.Numerics.BigInteger r, System.Numerics.BigInteger v) { r = v; return c.It; }
    public static bool WrittenInAStructIs() { var c = new KeepsInside<System.Numerics.BigInteger> { It = 1 }; return PlaceOfAll.Is(WrittenInAStruct(ref c, ref c.It, 2), 2); }
    public static System.Numerics.BigInteger GivenOutInAStruct(ref KeepsInside<System.Numerics.BigInteger> c, out System.Numerics.BigInteger r, System.Numerics.BigInteger v) { r = v; return c.It; }
    public static bool GivenOutInAStructIs() { var c = new KeepsInside<System.Numerics.BigInteger> { It = 1 }; return PlaceOfAll.Is(GivenOutInAStruct(ref c, out c.It, 2), 2); }
    public static System.Numerics.BigInteger LookedAtInAStruct(ref KeepsInside<System.Numerics.BigInteger> c, in System.Numerics.BigInteger r, System.Numerics.BigInteger v) { c.It = v; return r; }
    public static bool LookedAtInAStructIs() { var c = new KeepsInside<System.Numerics.BigInteger> { It = 1 }; return PlaceOfAll.Is(LookedAtInAStruct(ref c, in c.It, 2), 2); }
    public static System.Numerics.BigInteger WrittenInAnObjectInside(KeepsDeeper<System.Numerics.BigInteger> c, ref System.Numerics.BigInteger r, System.Numerics.BigInteger v) { r = v; return c.In.It; }
    public static bool WrittenInAnObjectInsideIs() { var c = new KeepsDeeper<System.Numerics.BigInteger>(1); return PlaceOfAll.Is(WrittenInAnObjectInside(c, ref c.In.It, 2), 2); }
    public static System.Numerics.BigInteger GivenOutInAnObjectInside(KeepsDeeper<System.Numerics.BigInteger> c, out System.Numerics.BigInteger r, System.Numerics.BigInteger v) { r = v; return c.In.It; }
    public static bool GivenOutInAnObjectInsideIs() { var c = new KeepsDeeper<System.Numerics.BigInteger>(1); return PlaceOfAll.Is(GivenOutInAnObjectInside(c, out c.In.It, 2), 2); }
    public static System.Numerics.BigInteger LookedAtInAnObjectInside(KeepsDeeper<System.Numerics.BigInteger> c, in System.Numerics.BigInteger r, System.Numerics.BigInteger v) { c.In.It = v; return r; }
    public static bool LookedAtInAnObjectInsideIs() { var c = new KeepsDeeper<System.Numerics.BigInteger>(1); return PlaceOfAll.Is(LookedAtInAnObjectInside(c, in c.In.It, 2), 2); }
    public static System.Numerics.BigInteger WrittenInAStructInside(KeepsDeeper<System.Numerics.BigInteger> c, ref System.Numerics.BigInteger r, System.Numerics.BigInteger v) { r = v; return c.Struct.It; }
    public static bool WrittenInAStructInsideIs() { var c = new KeepsDeeper<System.Numerics.BigInteger>(1); return PlaceOfAll.Is(WrittenInAStructInside(c, ref c.Struct.It, 2), 2); }
    public static System.Numerics.BigInteger GivenOutInAStructInside(KeepsDeeper<System.Numerics.BigInteger> c, out System.Numerics.BigInteger r, System.Numerics.BigInteger v) { r = v; return c.Struct.It; }
    public static bool GivenOutInAStructInsideIs() { var c = new KeepsDeeper<System.Numerics.BigInteger>(1); return PlaceOfAll.Is(GivenOutInAStructInside(c, out c.Struct.It, 2), 2); }
    public static System.Numerics.BigInteger LookedAtInAStructInside(KeepsDeeper<System.Numerics.BigInteger> c, in System.Numerics.BigInteger r, System.Numerics.BigInteger v) { c.Struct.It = v; return r; }
    public static bool LookedAtInAStructInsideIs() { var c = new KeepsDeeper<System.Numerics.BigInteger>(1); return PlaceOfAll.Is(LookedAtInAStructInside(c, in c.Struct.It, 2), 2); }
    public static System.Numerics.BigInteger WrittenInARowOfStructs(KeepsInside<System.Numerics.BigInteger>[] c, ref System.Numerics.BigInteger r, System.Numerics.BigInteger v) { if (c.Length == 0) return v; r = v; return c[0].It; }
    public static bool WrittenInARowOfStructsIs() { KeepsInside<System.Numerics.BigInteger>[] c = [new() { It = 1 }]; return PlaceOfAll.Is(WrittenInARowOfStructs(c, ref c[0].It, 2), 2); }
    public static System.Numerics.BigInteger GivenOutInARowOfStructs(KeepsInside<System.Numerics.BigInteger>[] c, out System.Numerics.BigInteger r, System.Numerics.BigInteger v) { if (c.Length == 0) { r = v; return v; } r = v; return c[0].It; }
    public static bool GivenOutInARowOfStructsIs() { KeepsInside<System.Numerics.BigInteger>[] c = [new() { It = 1 }]; return PlaceOfAll.Is(GivenOutInARowOfStructs(c, out c[0].It, 2), 2); }
    public static System.Numerics.BigInteger LookedAtInARowOfStructs(KeepsInside<System.Numerics.BigInteger>[] c, in System.Numerics.BigInteger r, System.Numerics.BigInteger v) { if (c.Length == 0) return v; c[0].It = v; return r; }
    public static bool LookedAtInARowOfStructsIs() { KeepsInside<System.Numerics.BigInteger>[] c = [new() { It = 1 }]; return PlaceOfAll.Is(LookedAtInARowOfStructs(c, in c[0].It, 2), 2); }
    public static System.Numerics.BigInteger WrittenInARowInside(KeepsRow<System.Numerics.BigInteger> c, ref System.Numerics.BigInteger r, System.Numerics.BigInteger v) { if (c.Row.Length == 0) return v; r = v; return c.Row[0]; }
    public static bool WrittenInARowInsideIs() { var c = new KeepsRow<System.Numerics.BigInteger> { Row = [1] }; return PlaceOfAll.Is(WrittenInARowInside(c, ref c.Row[0], 2), 2); }
    public static System.Numerics.BigInteger GivenOutInARowInside(KeepsRow<System.Numerics.BigInteger> c, out System.Numerics.BigInteger r, System.Numerics.BigInteger v) { if (c.Row.Length == 0) { r = v; return v; } r = v; return c.Row[0]; }
    public static bool GivenOutInARowInsideIs() { var c = new KeepsRow<System.Numerics.BigInteger> { Row = [1] }; return PlaceOfAll.Is(GivenOutInARowInside(c, out c.Row[0], 2), 2); }
    public static System.Numerics.BigInteger LookedAtInARowInside(KeepsRow<System.Numerics.BigInteger> c, in System.Numerics.BigInteger r, System.Numerics.BigInteger v) { if (c.Row.Length == 0) return v; c.Row[0] = v; return r; }
    public static bool LookedAtInARowInsideIs() { var c = new KeepsRow<System.Numerics.BigInteger> { Row = [1] }; return PlaceOfAll.Is(LookedAtInARowInside(c, in c.Row[0], 2), 2); }
}

internal static class PlaceForStructWithOne
{
    private static Boxed At(Dictionary<int, Boxed> c) => c.TryGetValue(0, out Boxed it) ? it : new Boxed { It = new Settled(1) };
    public static Boxed WrittenInAnother(ref Boxed c, ref Boxed r, Boxed v) { r = v; return c; }
    public static bool WrittenInAnotherIs() { Boxed c = new Boxed { It = new Settled(1) }; return PlaceOfAll.Is(WrittenInAnother(ref c, ref c, new Boxed { It = new Settled(2) }), new Boxed { It = new Settled(2) }); }
    public static Boxed GivenOutInAnother(ref Boxed c, out Boxed r, Boxed v) { r = v; return c; }
    public static bool GivenOutInAnotherIs() { Boxed c = new Boxed { It = new Settled(1) }; return PlaceOfAll.Is(GivenOutInAnother(ref c, out c, new Boxed { It = new Settled(2) }), new Boxed { It = new Settled(2) }); }
    public static Boxed LookedAtInAnother(ref Boxed c, in Boxed r, Boxed v) { c = v; return r; }
    public static bool LookedAtInAnotherIs() { Boxed c = new Boxed { It = new Settled(1) }; return PlaceOfAll.Is(LookedAtInAnother(ref c, in c, new Boxed { It = new Settled(2) }), new Boxed { It = new Settled(2) }); }
    public static Boxed WrittenInARow(Boxed[] c, ref Boxed r, Boxed v) { if (c.Length == 0) return v; r = v; return c[0]; }
    public static bool WrittenInARowIs() { Boxed[] c = [new Boxed { It = new Settled(1) }]; return PlaceOfAll.Is(WrittenInARow(c, ref c[0], new Boxed { It = new Settled(2) }), new Boxed { It = new Settled(2) }); }
    public static Boxed GivenOutInARow(Boxed[] c, out Boxed r, Boxed v) { if (c.Length == 0) { r = v; return v; } r = v; return c[0]; }
    public static bool GivenOutInARowIs() { Boxed[] c = [new Boxed { It = new Settled(1) }]; return PlaceOfAll.Is(GivenOutInARow(c, out c[0], new Boxed { It = new Settled(2) }), new Boxed { It = new Settled(2) }); }
    public static Boxed LookedAtInARow(Boxed[] c, in Boxed r, Boxed v) { if (c.Length == 0) return v; c[0] = v; return r; }
    public static bool LookedAtInARowIs() { Boxed[] c = [new Boxed { It = new Settled(1) }]; return PlaceOfAll.Is(LookedAtInARow(c, in c[0], new Boxed { It = new Settled(2) }), new Boxed { It = new Settled(2) }); }
    public static Boxed WrittenInAList(List<Boxed> c, ref Boxed r, Boxed v) { if (c.Count == 0) return v; r = v; return c[0]; }
    public static bool WrittenInAListIs() { List<Boxed> c = [new Boxed { It = new Settled(1) }]; return PlaceOfAll.Is(WrittenInAList(c, ref CollectionsMarshal.AsSpan(c)[0], new Boxed { It = new Settled(2) }), new Boxed { It = new Settled(2) }); }
    public static Boxed GivenOutInAList(List<Boxed> c, out Boxed r, Boxed v) { if (c.Count == 0) { r = v; return v; } r = v; return c[0]; }
    public static bool GivenOutInAListIs() { List<Boxed> c = [new Boxed { It = new Settled(1) }]; return PlaceOfAll.Is(GivenOutInAList(c, out CollectionsMarshal.AsSpan(c)[0], new Boxed { It = new Settled(2) }), new Boxed { It = new Settled(2) }); }
    public static Boxed LookedAtInAList(List<Boxed> c, in Boxed r, Boxed v) { if (c.Count == 0) return v; c[0] = v; return r; }
    public static bool LookedAtInAListIs() { List<Boxed> c = [new Boxed { It = new Settled(1) }]; return PlaceOfAll.Is(LookedAtInAList(c, in CollectionsMarshal.AsSpan(c)[0], new Boxed { It = new Settled(2) }), new Boxed { It = new Settled(2) }); }
    public static Boxed WrittenInAMap(Dictionary<int, Boxed> c, ref Boxed r, Boxed v) { r = v; return At(c); }
    public static bool WrittenInAMapIs() { Dictionary<int, Boxed> c = new() { [0] = new Boxed { It = new Settled(1) } }; return PlaceOfAll.Is(WrittenInAMap(c, ref CollectionsMarshal.GetValueRefOrNullRef(c, 0), new Boxed { It = new Settled(2) }), new Boxed { It = new Settled(2) }); }
    public static Boxed GivenOutInAMap(Dictionary<int, Boxed> c, out Boxed r, Boxed v) { r = v; return At(c); }
    public static bool GivenOutInAMapIs() { Dictionary<int, Boxed> c = new() { [0] = new Boxed { It = new Settled(1) } }; return PlaceOfAll.Is(GivenOutInAMap(c, out CollectionsMarshal.GetValueRefOrNullRef(c, 0), new Boxed { It = new Settled(2) }), new Boxed { It = new Settled(2) }); }
    public static Boxed LookedAtInAMap(Dictionary<int, Boxed> c, in Boxed r, Boxed v) { c[0] = v; return r; }
    public static bool LookedAtInAMapIs() { Dictionary<int, Boxed> c = new() { [0] = new Boxed { It = new Settled(1) } }; return PlaceOfAll.Is(LookedAtInAMap(c, in CollectionsMarshal.GetValueRefOrNullRef(c, 0), new Boxed { It = new Settled(2) }), new Boxed { It = new Settled(2) }); }
    public static Boxed WrittenInAField(Keeps<Boxed> c, ref Boxed r, Boxed v) { r = v; return c.It; }
    public static bool WrittenInAFieldIs() { var c = new Keeps<Boxed> { It = new Boxed { It = new Settled(1) } }; return PlaceOfAll.Is(WrittenInAField(c, ref c.It, new Boxed { It = new Settled(2) }), new Boxed { It = new Settled(2) }); }
    public static Boxed GivenOutInAField(Keeps<Boxed> c, out Boxed r, Boxed v) { r = v; return c.It; }
    public static bool GivenOutInAFieldIs() { var c = new Keeps<Boxed> { It = new Boxed { It = new Settled(1) } }; return PlaceOfAll.Is(GivenOutInAField(c, out c.It, new Boxed { It = new Settled(2) }), new Boxed { It = new Settled(2) }); }
    public static Boxed LookedAtInAField(Keeps<Boxed> c, in Boxed r, Boxed v) { c.It = v; return r; }
    public static bool LookedAtInAFieldIs() { var c = new Keeps<Boxed> { It = new Boxed { It = new Settled(1) } }; return PlaceOfAll.Is(LookedAtInAField(c, in c.It, new Boxed { It = new Settled(2) }), new Boxed { It = new Settled(2) }); }
    public static Boxed WrittenInAFieldOrNull(KeepsPerhaps<Boxed> c, ref Boxed r, Boxed v) { r = v; return c.It; }
    public static bool WrittenInAFieldOrNullIs() { var c = new KeepsPerhaps<Boxed> { It = new Boxed { It = new Settled(1) } }; return PlaceOfAll.Is(WrittenInAFieldOrNull(c, ref c.It!, new Boxed { It = new Settled(2) }), new Boxed { It = new Settled(2) }); }
    public static Boxed GivenOutInAFieldOrNull(KeepsPerhaps<Boxed> c, out Boxed r, Boxed v) { r = v; return c.It; }
    public static bool GivenOutInAFieldOrNullIs() { var c = new KeepsPerhaps<Boxed> { It = new Boxed { It = new Settled(1) } }; return PlaceOfAll.Is(GivenOutInAFieldOrNull(c, out c.It!, new Boxed { It = new Settled(2) }), new Boxed { It = new Settled(2) }); }
    public static Boxed LookedAtInAFieldOrNull(KeepsPerhaps<Boxed> c, in Boxed r, Boxed v) { c.It = v; return r; }
    public static bool LookedAtInAFieldOrNullIs() { var c = new KeepsPerhaps<Boxed> { It = new Boxed { It = new Settled(1) } }; return PlaceOfAll.Is(LookedAtInAFieldOrNull(c, in c.It!, new Boxed { It = new Settled(2) }), new Boxed { It = new Settled(2) }); }
    public static Boxed WrittenInAStruct(ref KeepsInside<Boxed> c, ref Boxed r, Boxed v) { r = v; return c.It; }
    public static bool WrittenInAStructIs() { var c = new KeepsInside<Boxed> { It = new Boxed { It = new Settled(1) } }; return PlaceOfAll.Is(WrittenInAStruct(ref c, ref c.It, new Boxed { It = new Settled(2) }), new Boxed { It = new Settled(2) }); }
    public static Boxed GivenOutInAStruct(ref KeepsInside<Boxed> c, out Boxed r, Boxed v) { r = v; return c.It; }
    public static bool GivenOutInAStructIs() { var c = new KeepsInside<Boxed> { It = new Boxed { It = new Settled(1) } }; return PlaceOfAll.Is(GivenOutInAStruct(ref c, out c.It, new Boxed { It = new Settled(2) }), new Boxed { It = new Settled(2) }); }
    public static Boxed LookedAtInAStruct(ref KeepsInside<Boxed> c, in Boxed r, Boxed v) { c.It = v; return r; }
    public static bool LookedAtInAStructIs() { var c = new KeepsInside<Boxed> { It = new Boxed { It = new Settled(1) } }; return PlaceOfAll.Is(LookedAtInAStruct(ref c, in c.It, new Boxed { It = new Settled(2) }), new Boxed { It = new Settled(2) }); }
    public static Boxed WrittenInAnObjectInside(KeepsDeeper<Boxed> c, ref Boxed r, Boxed v) { r = v; return c.In.It; }
    public static bool WrittenInAnObjectInsideIs() { var c = new KeepsDeeper<Boxed>(new Boxed { It = new Settled(1) }); return PlaceOfAll.Is(WrittenInAnObjectInside(c, ref c.In.It, new Boxed { It = new Settled(2) }), new Boxed { It = new Settled(2) }); }
    public static Boxed GivenOutInAnObjectInside(KeepsDeeper<Boxed> c, out Boxed r, Boxed v) { r = v; return c.In.It; }
    public static bool GivenOutInAnObjectInsideIs() { var c = new KeepsDeeper<Boxed>(new Boxed { It = new Settled(1) }); return PlaceOfAll.Is(GivenOutInAnObjectInside(c, out c.In.It, new Boxed { It = new Settled(2) }), new Boxed { It = new Settled(2) }); }
    public static Boxed LookedAtInAnObjectInside(KeepsDeeper<Boxed> c, in Boxed r, Boxed v) { c.In.It = v; return r; }
    public static bool LookedAtInAnObjectInsideIs() { var c = new KeepsDeeper<Boxed>(new Boxed { It = new Settled(1) }); return PlaceOfAll.Is(LookedAtInAnObjectInside(c, in c.In.It, new Boxed { It = new Settled(2) }), new Boxed { It = new Settled(2) }); }
    public static Boxed WrittenInAStructInside(KeepsDeeper<Boxed> c, ref Boxed r, Boxed v) { r = v; return c.Struct.It; }
    public static bool WrittenInAStructInsideIs() { var c = new KeepsDeeper<Boxed>(new Boxed { It = new Settled(1) }); return PlaceOfAll.Is(WrittenInAStructInside(c, ref c.Struct.It, new Boxed { It = new Settled(2) }), new Boxed { It = new Settled(2) }); }
    public static Boxed GivenOutInAStructInside(KeepsDeeper<Boxed> c, out Boxed r, Boxed v) { r = v; return c.Struct.It; }
    public static bool GivenOutInAStructInsideIs() { var c = new KeepsDeeper<Boxed>(new Boxed { It = new Settled(1) }); return PlaceOfAll.Is(GivenOutInAStructInside(c, out c.Struct.It, new Boxed { It = new Settled(2) }), new Boxed { It = new Settled(2) }); }
    public static Boxed LookedAtInAStructInside(KeepsDeeper<Boxed> c, in Boxed r, Boxed v) { c.Struct.It = v; return r; }
    public static bool LookedAtInAStructInsideIs() { var c = new KeepsDeeper<Boxed>(new Boxed { It = new Settled(1) }); return PlaceOfAll.Is(LookedAtInAStructInside(c, in c.Struct.It, new Boxed { It = new Settled(2) }), new Boxed { It = new Settled(2) }); }
    public static Boxed WrittenInARowOfStructs(KeepsInside<Boxed>[] c, ref Boxed r, Boxed v) { if (c.Length == 0) return v; r = v; return c[0].It; }
    public static bool WrittenInARowOfStructsIs() { KeepsInside<Boxed>[] c = [new() { It = new Boxed { It = new Settled(1) } }]; return PlaceOfAll.Is(WrittenInARowOfStructs(c, ref c[0].It, new Boxed { It = new Settled(2) }), new Boxed { It = new Settled(2) }); }
    public static Boxed GivenOutInARowOfStructs(KeepsInside<Boxed>[] c, out Boxed r, Boxed v) { if (c.Length == 0) { r = v; return v; } r = v; return c[0].It; }
    public static bool GivenOutInARowOfStructsIs() { KeepsInside<Boxed>[] c = [new() { It = new Boxed { It = new Settled(1) } }]; return PlaceOfAll.Is(GivenOutInARowOfStructs(c, out c[0].It, new Boxed { It = new Settled(2) }), new Boxed { It = new Settled(2) }); }
    public static Boxed LookedAtInARowOfStructs(KeepsInside<Boxed>[] c, in Boxed r, Boxed v) { if (c.Length == 0) return v; c[0].It = v; return r; }
    public static bool LookedAtInARowOfStructsIs() { KeepsInside<Boxed>[] c = [new() { It = new Boxed { It = new Settled(1) } }]; return PlaceOfAll.Is(LookedAtInARowOfStructs(c, in c[0].It, new Boxed { It = new Settled(2) }), new Boxed { It = new Settled(2) }); }
    public static Boxed WrittenInARowInside(KeepsRow<Boxed> c, ref Boxed r, Boxed v) { if (c.Row.Length == 0) return v; r = v; return c.Row[0]; }
    public static bool WrittenInARowInsideIs() { var c = new KeepsRow<Boxed> { Row = [new Boxed { It = new Settled(1) }] }; return PlaceOfAll.Is(WrittenInARowInside(c, ref c.Row[0], new Boxed { It = new Settled(2) }), new Boxed { It = new Settled(2) }); }
    public static Boxed GivenOutInARowInside(KeepsRow<Boxed> c, out Boxed r, Boxed v) { if (c.Row.Length == 0) { r = v; return v; } r = v; return c.Row[0]; }
    public static bool GivenOutInARowInsideIs() { var c = new KeepsRow<Boxed> { Row = [new Boxed { It = new Settled(1) }] }; return PlaceOfAll.Is(GivenOutInARowInside(c, out c.Row[0], new Boxed { It = new Settled(2) }), new Boxed { It = new Settled(2) }); }
    public static Boxed LookedAtInARowInside(KeepsRow<Boxed> c, in Boxed r, Boxed v) { if (c.Row.Length == 0) return v; c.Row[0] = v; return r; }
    public static bool LookedAtInARowInsideIs() { var c = new KeepsRow<Boxed> { Row = [new Boxed { It = new Settled(1) }] }; return PlaceOfAll.Is(LookedAtInARowInside(c, in c.Row[0], new Boxed { It = new Settled(2) }), new Boxed { It = new Settled(2) }); }
}

internal static class PlaceForBehind
{
    private static IHasSettled At(Dictionary<int, IHasSettled> c) => c.TryGetValue(0, out IHasSettled? it) ? it : new Settled(1);
    public static IHasSettled WrittenInAnother(ref IHasSettled c, ref IHasSettled r, IHasSettled v) { ByAnyReference.Assign(ref r, v); return ByAnyReference.Read(ref c); }
    public static bool WrittenInAnotherIs() { IHasSettled c = new Settled(1); return PlaceOfAll.Is(WrittenInAnother(ref c, ref c, new Settled(2)), new Settled(2)); }
    public static IHasSettled GivenOutInAnother(ref IHasSettled c, out IHasSettled r, IHasSettled v) { ByAnyReference.Out(out r, in v); return ByAnyReference.Read(ref c); }
    public static bool GivenOutInAnotherIs() { IHasSettled c = new Settled(1); return PlaceOfAll.Is(GivenOutInAnother(ref c, out c, new Settled(2)), new Settled(2)); }
    public static IHasSettled LookedAtInAnother(ref IHasSettled c, in IHasSettled r, IHasSettled v) { ByAnyReference.Assign(ref c, v); return ByAnyReference.ReadOnly(in r); }
    public static bool LookedAtInAnotherIs() { IHasSettled c = new Settled(1); return PlaceOfAll.Is(LookedAtInAnother(ref c, in c, new Settled(2)), new Settled(2)); }
    public static IHasSettled WrittenInARow(IHasSettled[] c, ref IHasSettled r, IHasSettled v) { if (c.Length == 0) return v; ByAnyReference.Assign(ref r, v); return c[0]; }
    public static bool WrittenInARowIs() { IHasSettled[] c = [new Settled(1)]; return PlaceOfAll.Is(WrittenInARow(c, ref c[0], new Settled(2)), new Settled(2)); }
    public static IHasSettled GivenOutInARow(IHasSettled[] c, out IHasSettled r, IHasSettled v) { if (c.Length == 0) { ByAnyReference.Out(out r, in v); return v; } ByAnyReference.Out(out r, in v); return c[0]; }
    public static bool GivenOutInARowIs() { IHasSettled[] c = [new Settled(1)]; return PlaceOfAll.Is(GivenOutInARow(c, out c[0], new Settled(2)), new Settled(2)); }
    public static IHasSettled LookedAtInARow(IHasSettled[] c, in IHasSettled r, IHasSettled v) { if (c.Length == 0) return v; ByAnyReference.Put(c, 0, v); return ByAnyReference.ReadOnly(in r); }
    public static bool LookedAtInARowIs() { IHasSettled[] c = [new Settled(1)]; return PlaceOfAll.Is(LookedAtInARow(c, in c[0], new Settled(2)), new Settled(2)); }
    public static IHasSettled WrittenInAList(List<IHasSettled> c, ref IHasSettled r, IHasSettled v) { if (c.Count == 0) return v; ByAnyReference.Assign(ref r, v); return c[0]; }
    public static bool WrittenInAListIs() { List<IHasSettled> c = [new Settled(1)]; return PlaceOfAll.Is(WrittenInAList(c, ref CollectionsMarshal.AsSpan(c)[0], new Settled(2)), new Settled(2)); }
    public static IHasSettled GivenOutInAList(List<IHasSettled> c, out IHasSettled r, IHasSettled v) { if (c.Count == 0) { ByAnyReference.Out(out r, in v); return v; } ByAnyReference.Out(out r, in v); return c[0]; }
    public static bool GivenOutInAListIs() { List<IHasSettled> c = [new Settled(1)]; return PlaceOfAll.Is(GivenOutInAList(c, out CollectionsMarshal.AsSpan(c)[0], new Settled(2)), new Settled(2)); }
    public static IHasSettled LookedAtInAList(List<IHasSettled> c, in IHasSettled r, IHasSettled v) { if (c.Count == 0) return v; c[0] = v; return ByAnyReference.ReadOnly(in r); }
    public static bool LookedAtInAListIs() { List<IHasSettled> c = [new Settled(1)]; return PlaceOfAll.Is(LookedAtInAList(c, in CollectionsMarshal.AsSpan(c)[0], new Settled(2)), new Settled(2)); }
    public static IHasSettled WrittenInAMap(Dictionary<int, IHasSettled> c, ref IHasSettled r, IHasSettled v) { ByAnyReference.Assign(ref r, v); return At(c); }
    public static bool WrittenInAMapIs() { Dictionary<int, IHasSettled> c = new() { [0] = new Settled(1) }; return PlaceOfAll.Is(WrittenInAMap(c, ref CollectionsMarshal.GetValueRefOrNullRef(c, 0), new Settled(2)), new Settled(2)); }
    public static IHasSettled GivenOutInAMap(Dictionary<int, IHasSettled> c, out IHasSettled r, IHasSettled v) { ByAnyReference.Out(out r, in v); return At(c); }
    public static bool GivenOutInAMapIs() { Dictionary<int, IHasSettled> c = new() { [0] = new Settled(1) }; return PlaceOfAll.Is(GivenOutInAMap(c, out CollectionsMarshal.GetValueRefOrNullRef(c, 0), new Settled(2)), new Settled(2)); }
    public static IHasSettled LookedAtInAMap(Dictionary<int, IHasSettled> c, in IHasSettled r, IHasSettled v) { c[0] = v; return ByAnyReference.ReadOnly(in r); }
    public static bool LookedAtInAMapIs() { Dictionary<int, IHasSettled> c = new() { [0] = new Settled(1) }; return PlaceOfAll.Is(LookedAtInAMap(c, in CollectionsMarshal.GetValueRefOrNullRef(c, 0), new Settled(2)), new Settled(2)); }
    public static IHasSettled WrittenInAField(Keeps<IHasSettled> c, ref IHasSettled r, IHasSettled v) { ByAnyReference.Assign(ref r, v); return c.It; }
    public static bool WrittenInAFieldIs() { var c = new Keeps<IHasSettled> { It = new Settled(1) }; return PlaceOfAll.Is(WrittenInAField(c, ref c.It, new Settled(2)), new Settled(2)); }
    public static IHasSettled GivenOutInAField(Keeps<IHasSettled> c, out IHasSettled r, IHasSettled v) { ByAnyReference.Out(out r, in v); return c.It; }
    public static bool GivenOutInAFieldIs() { var c = new Keeps<IHasSettled> { It = new Settled(1) }; return PlaceOfAll.Is(GivenOutInAField(c, out c.It, new Settled(2)), new Settled(2)); }
    public static IHasSettled LookedAtInAField(Keeps<IHasSettled> c, in IHasSettled r, IHasSettled v) { c.It = v; return ByAnyReference.ReadOnly(in r); }
    public static bool LookedAtInAFieldIs() { var c = new Keeps<IHasSettled> { It = new Settled(1) }; return PlaceOfAll.Is(LookedAtInAField(c, in c.It, new Settled(2)), new Settled(2)); }
    public static IHasSettled WrittenInAFieldOrNull(KeepsPerhaps<IHasSettled> c, ref IHasSettled r, IHasSettled v) { ByAnyReference.Assign(ref r, v); return c.It ?? v; }
    public static bool WrittenInAFieldOrNullIs() { var c = new KeepsPerhaps<IHasSettled> { It = new Settled(1) }; return PlaceOfAll.Is(WrittenInAFieldOrNull(c, ref c.It!, new Settled(2)), new Settled(2)); }
    public static IHasSettled GivenOutInAFieldOrNull(KeepsPerhaps<IHasSettled> c, out IHasSettled r, IHasSettled v) { ByAnyReference.Out(out r, in v); return c.It ?? v; }
    public static bool GivenOutInAFieldOrNullIs() { var c = new KeepsPerhaps<IHasSettled> { It = new Settled(1) }; return PlaceOfAll.Is(GivenOutInAFieldOrNull(c, out c.It!, new Settled(2)), new Settled(2)); }
    public static IHasSettled LookedAtInAFieldOrNull(KeepsPerhaps<IHasSettled> c, in IHasSettled r, IHasSettled v) { c.It = v; return ByAnyReference.ReadOnly(in r); }
    public static bool LookedAtInAFieldOrNullIs() { var c = new KeepsPerhaps<IHasSettled> { It = new Settled(1) }; return PlaceOfAll.Is(LookedAtInAFieldOrNull(c, in c.It!, new Settled(2)), new Settled(2)); }
    public static IHasSettled WrittenInAStruct(ref KeepsInside<IHasSettled> c, ref IHasSettled r, IHasSettled v) { ByAnyReference.Assign(ref r, v); return c.It; }
    public static bool WrittenInAStructIs() { var c = new KeepsInside<IHasSettled> { It = new Settled(1) }; return PlaceOfAll.Is(WrittenInAStruct(ref c, ref c.It, new Settled(2)), new Settled(2)); }
    public static IHasSettled GivenOutInAStruct(ref KeepsInside<IHasSettled> c, out IHasSettled r, IHasSettled v) { ByAnyReference.Out(out r, in v); return c.It; }
    public static bool GivenOutInAStructIs() { var c = new KeepsInside<IHasSettled> { It = new Settled(1) }; return PlaceOfAll.Is(GivenOutInAStruct(ref c, out c.It, new Settled(2)), new Settled(2)); }
    public static IHasSettled LookedAtInAStruct(ref KeepsInside<IHasSettled> c, in IHasSettled r, IHasSettled v) { c.It = v; return ByAnyReference.ReadOnly(in r); }
    public static bool LookedAtInAStructIs() { var c = new KeepsInside<IHasSettled> { It = new Settled(1) }; return PlaceOfAll.Is(LookedAtInAStruct(ref c, in c.It, new Settled(2)), new Settled(2)); }
    public static IHasSettled WrittenInAnObjectInside(KeepsDeeper<IHasSettled> c, ref IHasSettled r, IHasSettled v) { ByAnyReference.Assign(ref r, v); return c.In.It; }
    public static bool WrittenInAnObjectInsideIs() { var c = new KeepsDeeper<IHasSettled>(new Settled(1)); return PlaceOfAll.Is(WrittenInAnObjectInside(c, ref c.In.It, new Settled(2)), new Settled(2)); }
    public static IHasSettled GivenOutInAnObjectInside(KeepsDeeper<IHasSettled> c, out IHasSettled r, IHasSettled v) { ByAnyReference.Out(out r, in v); return c.In.It; }
    public static bool GivenOutInAnObjectInsideIs() { var c = new KeepsDeeper<IHasSettled>(new Settled(1)); return PlaceOfAll.Is(GivenOutInAnObjectInside(c, out c.In.It, new Settled(2)), new Settled(2)); }
    public static IHasSettled LookedAtInAnObjectInside(KeepsDeeper<IHasSettled> c, in IHasSettled r, IHasSettled v) { c.In.It = v; return ByAnyReference.ReadOnly(in r); }
    public static bool LookedAtInAnObjectInsideIs() { var c = new KeepsDeeper<IHasSettled>(new Settled(1)); return PlaceOfAll.Is(LookedAtInAnObjectInside(c, in c.In.It, new Settled(2)), new Settled(2)); }
    public static IHasSettled WrittenInAStructInside(KeepsDeeper<IHasSettled> c, ref IHasSettled r, IHasSettled v) { ByAnyReference.Assign(ref r, v); return c.Struct.It; }
    public static bool WrittenInAStructInsideIs() { var c = new KeepsDeeper<IHasSettled>(new Settled(1)); return PlaceOfAll.Is(WrittenInAStructInside(c, ref c.Struct.It, new Settled(2)), new Settled(2)); }
    public static IHasSettled GivenOutInAStructInside(KeepsDeeper<IHasSettled> c, out IHasSettled r, IHasSettled v) { ByAnyReference.Out(out r, in v); return c.Struct.It; }
    public static bool GivenOutInAStructInsideIs() { var c = new KeepsDeeper<IHasSettled>(new Settled(1)); return PlaceOfAll.Is(GivenOutInAStructInside(c, out c.Struct.It, new Settled(2)), new Settled(2)); }
    public static IHasSettled LookedAtInAStructInside(KeepsDeeper<IHasSettled> c, in IHasSettled r, IHasSettled v) { c.Struct.It = v; return ByAnyReference.ReadOnly(in r); }
    public static bool LookedAtInAStructInsideIs() { var c = new KeepsDeeper<IHasSettled>(new Settled(1)); return PlaceOfAll.Is(LookedAtInAStructInside(c, in c.Struct.It, new Settled(2)), new Settled(2)); }
    public static IHasSettled WrittenInARowOfStructs(KeepsInside<IHasSettled>[] c, ref IHasSettled r, IHasSettled v) { if (c.Length == 0) return v; ByAnyReference.Assign(ref r, v); return c[0].It; }
    public static bool WrittenInARowOfStructsIs() { KeepsInside<IHasSettled>[] c = [new() { It = new Settled(1) }]; return PlaceOfAll.Is(WrittenInARowOfStructs(c, ref c[0].It, new Settled(2)), new Settled(2)); }
    public static IHasSettled GivenOutInARowOfStructs(KeepsInside<IHasSettled>[] c, out IHasSettled r, IHasSettled v) { if (c.Length == 0) { ByAnyReference.Out(out r, in v); return v; } ByAnyReference.Out(out r, in v); return c[0].It; }
    public static bool GivenOutInARowOfStructsIs() { KeepsInside<IHasSettled>[] c = [new() { It = new Settled(1) }]; return PlaceOfAll.Is(GivenOutInARowOfStructs(c, out c[0].It, new Settled(2)), new Settled(2)); }
    public static IHasSettled LookedAtInARowOfStructs(KeepsInside<IHasSettled>[] c, in IHasSettled r, IHasSettled v) { if (c.Length == 0) return v; c[0].It = v; return ByAnyReference.ReadOnly(in r); }
    public static bool LookedAtInARowOfStructsIs() { KeepsInside<IHasSettled>[] c = [new() { It = new Settled(1) }]; return PlaceOfAll.Is(LookedAtInARowOfStructs(c, in c[0].It, new Settled(2)), new Settled(2)); }
    public static IHasSettled WrittenInARowInside(KeepsRow<IHasSettled> c, ref IHasSettled r, IHasSettled v) { if (c.Row.Length == 0) return v; ByAnyReference.Assign(ref r, v); return c.Row[0]; }
    public static bool WrittenInARowInsideIs() { var c = new KeepsRow<IHasSettled> { Row = [new Settled(1)] }; return PlaceOfAll.Is(WrittenInARowInside(c, ref c.Row[0], new Settled(2)), new Settled(2)); }
    public static IHasSettled GivenOutInARowInside(KeepsRow<IHasSettled> c, out IHasSettled r, IHasSettled v) { if (c.Row.Length == 0) { ByAnyReference.Out(out r, in v); return v; } ByAnyReference.Out(out r, in v); return c.Row[0]; }
    public static bool GivenOutInARowInsideIs() { var c = new KeepsRow<IHasSettled> { Row = [new Settled(1)] }; return PlaceOfAll.Is(GivenOutInARowInside(c, out c.Row[0], new Settled(2)), new Settled(2)); }
    public static IHasSettled LookedAtInARowInside(KeepsRow<IHasSettled> c, in IHasSettled r, IHasSettled v) { if (c.Row.Length == 0) return v; ByAnyReference.Put(c.Row, 0, v); return ByAnyReference.ReadOnly(in r); }
    public static bool LookedAtInARowInsideIs() { var c = new KeepsRow<IHasSettled> { Row = [new Settled(1)] }; return PlaceOfAll.Is(LookedAtInARowInside(c, in c.Row[0], new Settled(2)), new Settled(2)); }
}

/// <summary>What no reference can refer to at the same time.</summary>
internal static class PlacesApartAnyway
{
    public static int ANumberAndRecords(ref int r, Settled[] a, Settled v) { if (a.Length == 0) return -1; r = 5; ByAnyReference.Put(a, 0, v); return r + a[0].X; }
    public static int ATextAndRecords(ref string r, Settled[] a, string v) { r = v; return a.Length == 0 ? -1 : a[0].X; }
    public static int ARecordAndTexts(ref Settled r, string[] a, Settled v) { ByAnyReference.Assign(ref r, v); return a.Length; }
    public static int InsideARecord(ref int r, Settled a) { r = 5; return a.X; }
    public static int ARecordAndARecord(ref Settled r, Settled a, Settled v) { ByAnyReference.Assign(ref r, v); return a.X; }
    public static int AKeyOfAMap(ref int r, Dictionary<int, string> a) { a[1] = "a"; return r; }
    public static int OnlyLookedAt(in Settled r, Settled[] a) => a.Length == 0 ? ByAnyReference.ReadOnly(in r).X : ByAnyReference.ReadOnly(in r).X + a[0].X;
}

// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;

namespace Diesis.Samples;

internal interface ISettable { int Seen { get; } void Set(int x); }
internal sealed class Settable : ISettable { public int X; public int Seen => X; public void Set(int x) => X = x; }
internal struct SettableStruct : ISettable { public int X; public readonly int Seen => X; public void Set(int x) => X = x; }
internal interface IHasSettled { int X { get; } }
internal sealed record Settled(int X) : IHasSettled;

/// <summary>
/// Generic code has one instruction to read and write what a reference leads to, for a number and for an object. For an object it is the reference to it that is read, so it has two names afterwards.
/// </summary>
internal static class ByAnyReference
{
    public static T Read<T>(ref T from) => from;
    public static T ReadOnly<T>(in T from) => from;
    public static void Copy<T>(ref T to, ref T from) => to = from;
    public static void Assign<T>(ref T to, T from) => to = from;
    public static void Out<T>(out T to, in T from) => to = from;
    public static void Swap<T>(ref T a, ref T b) => (a, b) = (b, a);
    public static void Clear<T>(ref T it) => it = default!;
    public static T Exchange<T>(ref T it, T by) { T old = it; it = by; return old; }
    public static int SetAndLook<T>(ref T a, ref T b) where T : ISettable { a.Set(99); return b.Seen; }
    public static void Put<T>(T[] into, int i, T it) => into[i] = it;
    public static T First<T>(ReadOnlySpan<T> of) => of[0];
}

internal static class RefusedReferences
{
    public static int ReadTwice(ref Settable a, int x) { Settable b = ByAnyReference.Read(ref a), c = ByAnyReference.Read(ref a); b.X = x; return c.X; }
    public static int ReadOnlyTwice(in Settable a, int x) { Settable b = ByAnyReference.ReadOnly(in a), c = ByAnyReference.ReadOnly(in a); b.X = x; return c.X; }
    public static int ReadAndWritten(ref Settable a, int x) { Settable b = ByAnyReference.Read(ref a); b.X = x; return b.X; }
    public static int Copied(ref Settable a, ref Settable b, int x) { ByAnyReference.Copy(ref b, ref a); Settable c = ByAnyReference.Read(ref a), d = ByAnyReference.Read(ref b); c.X = x; return d.X; }
    public static void OnlyCopied(ref Settable a, ref Settable b) => ByAnyReference.Copy(ref b, ref a);
    public static void Assigned(ref Settable a, Settable b) => ByAnyReference.Assign(ref a, b);
    public static int GivenOut(in Settable a, out Settable b, int x) { ByAnyReference.Out(out b, in a); Settable c = ByAnyReference.ReadOnly(in a), d = ByAnyReference.Read(ref b); c.X = x; return d.X; }
    public static void Swapped(ref Settable a, ref Settable b) => ByAnyReference.Swap(ref a, ref b);
    public static int Exchanged(ref Settable a, Settable b) => ByAnyReference.Exchange(ref a, b).X;
    public static int CalledThere(ref Settable a, ref Settable b) => ByAnyReference.SetAndLook(ref a, ref b);
    public static int ReadARow(ref int[] a, int x) { int[] b = ByAnyReference.Read(ref a), c = ByAnyReference.Read(ref a); if (b.Length == 0) return -1; b[0] = x; return c[0]; }
    public static int ReadAList(ref List<int> a, int x) { List<int> b = ByAnyReference.Read(ref a), c = ByAnyReference.Read(ref a); b.Add(x); return c.Count; }
    public static int ReadOfAVariable(Settable a, int x) { Settable b = ByAnyReference.Read(ref a); b.X = x; return a.X; }
    public static int ReadOfANewOne(int x) { var a = new Settable(); Settable b = ByAnyReference.Read(ref a); b.X = x; return a.X; }
    public static int ReadOfAField(Holder a, int x) { Settable b = ByAnyReference.Read(ref a.It); b.X = x; return a.It.X; }
    public static int FirstOfASpan(Settable[] a, int x) { if (a.Length == 0) return -1; Settable b = ByAnyReference.First<Settable>(a); b.X = x; return a[0].X; }

    internal sealed class Holder { public Settable It = new(); }
}

/// <summary>A number, a struct, and an object that never changes are the same wherever they are.</summary>
internal static class KnownReferences
{
    public static int Number(ref int a, int x) { int b = ByAnyReference.Read(ref a); a = x; return b; }
    public static void Numbers(ref int a, ref int b) => ByAnyReference.Swap(ref a, ref b);
    public static int AStruct(ref SettableStruct a, int x) { SettableStruct b = ByAnyReference.Read(ref a); b.X = x; return a.X; }
    public static int ARecord(ref Settled a, int x) { Settled b = ByAnyReference.Read(ref a); ByAnyReference.Assign(ref a, new Settled(x)); return b.X; }
    public static int GivenOut(int x) { ByAnyReference.Out(out int b, in x); return b; }
    public static int FirstOfASpan(int[] a) => a.Length == 0 ? -1 : ByAnyReference.First<int>(a);
}

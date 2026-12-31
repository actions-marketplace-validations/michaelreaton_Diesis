// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;

namespace Diesis.Samples;

internal struct ShownPair
{
    public int First;
    public int Second;

    public int WithASpan(Span<int> shown)
    {
        First = 1;
        if (shown.Length == 0) return 0;
        shown[0] = 2;
        return First;
    }
}

internal sealed class ShownBox
{
    public int Count;
    public long Large;
    public ShownPair Pair;
    public ShownInner Inner = new();
}

internal sealed class ShownInner
{
    public int Count;
}

/// <summary>Nothing of this assembly takes the address of its fields, but a span over an array of them shows them all the same.</summary>
internal struct ShownMaybe
{
    private int? _some;

    public void Set(int value) => _some = value;
    public readonly int Get() => _some ?? 0;
}

/// <summary>What has a span, a memory or a row of values in it.</summary>
internal ref struct ShownBySpan
{
    public Span<int> Some;
}

internal ref struct ShownByReference
{
    public ref int One;
}

internal struct ShownByMemory
{
    public Memory<int> Some;
}

internal sealed class ShownByObject
{
    public Memory<int> Some;
    public int Count;

    public int Write()
    {
        Count = 1;
        if (Some.Length == 0) return 0;
        Some.Span[0] = 2;
        return Count;
    }
}

internal sealed class ShownByBytes
{
    public Memory<byte> Some;
}

[System.Runtime.CompilerServices.InlineArray(4)]
internal struct ShownRow
{
    private int _first;
}

/// <summary>No span can show this field: it is private, and no code of this assembly takes its address.</summary>
internal sealed class ShownHidden
{
    private int _count;

    public int Write(Span<int> shown)
    {
        _count = 1;
        if (shown.Length == 0) return 0;
        shown[0] = 2;
        return _count;
    }
}

/// <summary>
/// A span shows what is somewhere else: <c>new Span&lt;int&gt;(ref box.Count)</c> is one over a field, and <c>MemoryMarshal.AsBytes</c> gives one over the same memory with other numbers. So a method that writes to one of
/// two such things and reads the other has to know that they are not one place.
/// </summary>
internal static class Shown
{
    public static int Field(ShownBox box, Span<int> shown) { box.Count = 1; if (shown.Length == 0) return 0; shown[0] = 2; return box.Count; }
    public static int ReadOfAField(ShownBox box, ReadOnlySpan<int> shown) { if (shown.Length == 0) return 0; box.Count = 7; return shown[0]; }
    public static int WriteToASpanOnly(ShownBox box, Span<int> shown) { if (shown.Length == 0) return 0; shown[0] = 2; return box.Count; }
    public static int FieldOfAStruct(ShownBox box, Span<int> shown) { box.Pair.Second = 1; if (shown.Length == 0) return 0; shown[0] = 2; return box.Pair.Second; }
    public static int FieldOfAnInnerObject(ShownBox box, Span<int> shown) { box.Inner.Count = 1; if (shown.Length == 0) return 0; shown[0] = 2; return box.Inner.Count; }
    public static int BytesOfAField(ShownBox box, Span<byte> shown) { box.Large = 1; if (shown.Length == 0) return 0; shown[0] = 2; return (int)box.Large; }
    public static int WholeStruct(ShownBox box, Span<ShownPair> shown) { box.Pair.First = 1; if (shown.Length == 0) return 0; shown[0] = default; return box.Pair.First; }
    public static int FieldByMemory(ShownBox box, Memory<int> shown) { box.Count = 1; if (shown.Length == 0) return 0; shown.Span[0] = 2; return box.Count; }
    public static int FieldByReadOnlyMemory(ShownBox box, ReadOnlyMemory<int> shown) { if (shown.Length == 0) return 0; box.Count = 7; return shown.Span[0]; }
    public static int FieldOfAnElement(ShownPair[] all, Span<int> shown) { if (all.Length == 0 || shown.Length == 0) return 0; all[0].First = 1; shown[0] = 2; return all[0].First; }
    public static int FieldOfAnElementOfASpan(Span<ShownPair> all, Span<int> shown) { if (all.Length == 0 || shown.Length == 0) return 0; all[0] = new ShownPair { First = 1 }; shown[0] = 2; return all[0].First; }
    public static int BytesOfAnArray(int[] all, Span<byte> shown) { if (all.Length == 0 || shown.Length == 0) return 0; all[0] = 1; shown[0] = 2; return all[0]; }
    public static int BytesToRead(int[] all, ReadOnlySpan<byte> shown) { if (all.Length == 0 || shown.Length == 0) return 0; all[0] = 7; return shown[0]; }
    public static int BytesOfASpan(Span<int> all, Span<byte> shown) { if (all.Length == 0 || shown.Length == 0) return 0; all[0] = 1; shown[0] = 2; return all[0]; }
    public static int BytesOfStructs(ShownPair[] all, Span<byte> shown) { if (all.Length == 0 || shown.Length == 0) return 0; all[0].First = 1; shown[0] = 2; return all[0].First; }
    public static int BytesOfAList(List<int> all, Span<byte> shown) { if (all.Count == 0 || shown.Length == 0) return 0; all[0] = 1; shown[0] = 2; return all[0]; }
    public static int NumbersOfBytes(byte[] all, Span<int> shown) { if (all.Length == 0 || shown.Length == 0) return 0; all[0] = 1; shown[0] = 2; return all[0]; }
    public static int NumbersOfDays(DayOfWeek[] all, Span<byte> shown) { if (all.Length == 0 || shown.Length == 0) return 0; all[0] = DayOfWeek.Monday; shown[0] = 2; return (int)all[0]; }
    public static int NumbersOfCharacters(char[] all, Span<byte> shown) { if (all.Length == 0 || shown.Length == 0) return 0; all[0] = 'a'; shown[0] = 2; return all[0]; }
    public static int BytesOfTruth(bool[] all, Span<byte> shown) { if (all.Length == 0 || shown.Length == 0) return 0; all[0] = true; shown[0] = 0; return all[0] ? 1 : 0; }
    public static long BytesOfDoubles(double[] all, Span<long> shown) { if (all.Length == 0 || shown.Length == 0) return 0; shown[0] = 2; all[0] = 1; return shown[0]; }
    public static float BytesOfFloats(float[] all, Span<byte> shown) { if (all.Length == 0 || shown.Length == 0) return 0; all[0] = 1; shown[0] = 2; return all[0]; }
    public static int NumbersOfFloats(float[] all, Span<int> shown) { if (all.Length == 0 || shown.Length == 0) return 0; shown[0] = 2; all[0] = 1; return shown[0]; }
    public static double FloatsOfDoubles(double[] all, Span<float> shown) { if (all.Length == 0 || shown.Length == 0) return 0; all[0] = 1; shown[0] = 2; return all[0]; }
    public static int BytesOfHiddenFields(ShownMaybe[] all, Span<byte> shown) { if (all.Length == 0 || shown.Length == 0) return 0; all[0].Set(1); shown[0] = 2; return all[0].Get(); }
    public static int InParameter(in ShownPair pair, Span<int> shown) { if (shown.Length == 0) return 0; shown[0] = 2; return pair.First; }
    public static int Numbers(ShownBox box, params ReadOnlySpan<int> shown) { if (shown.Length == 0) return 0; box.Count = 7; return shown[0]; }
    public static int ByACall(ShownBox box, Span<int> shown) => Field(box, shown) + 1;
    public static int BytesByACall(int[] all, Span<byte> shown) => BytesOfAnArray(all, shown) + 1;

    public static int BytesInAnObject(int[] all, ShownByBytes shown) { if (all.Length == 0 || shown.Some.Length == 0) return 0; all[0] = 1; shown.Some.Span[0] = 2; return all[0]; }
    public static int MemoryInAnObject(int[] all, ShownByObject shown) { if (all.Length == 0 || shown.Some.Length == 0) return 0; all[0] = 1; shown.Some.Span[0] = 2; return all[0]; }

    // The same with a reference: MemoryMarshal.Cast<int, byte>(all)[0] is a place as well.
    public static int BytesByReference(int[] all, ref byte shown) { if (all.Length == 0) return 0; all[0] = 1; shown = 2; return all[0]; }
    public static int TwoReferences(ref long large, out int small) { large = 1; small = 2; return (int)large; }
    public static int LengthInTheText(Span<char> text, out int length) { length = 1; if (text.Length == 0) return 0; text[0] = 'a'; return length; }

    // Nobody knows which object of an array it would be.
    public static int FieldOfAnObjectInAnArray(ShownInner[] all, Span<int> shown) { if (all.Length == 0 || shown.Length == 0) return 0; shown[0] = 2; return all[0].Count; }

    // A struct with a span or a reference, and a row of values have no model at all.
    public static int InAStruct(int[] all, ShownBySpan shown) { all[0] = 1; shown.Some[0] = 2; return all[0]; }
    public static int InAStructAsReference(int[] all, ShownByReference shown) { all[0] = 1; shown.One = 2; return all[0]; }
    public static int MemoryInAStruct(int[] all, ShownByMemory shown) { all[0] = 1; shown.Some.Span[0] = 2; return all[0]; }
    public static int Row(ref ShownRow row, Span<int> shown) { row[0] = 1; shown[0] = 2; return row[0]; }

    // Here no two can be one place, or nobody writes to them.
    public static int ReadBoth(ShownBox box, ReadOnlySpan<int> shown) => shown.Length == 0 ? 0 : box.Count + shown[0];
    public static int ReadBytes(int[] all, ReadOnlySpan<byte> shown) => all.Length == 0 || shown.Length == 0 ? 0 : all[0] + shown[0];
    public static int MadeHere(Span<int> shown) { var box = new ShownBox(); return Field(box, shown); }
    public static int MadeHereOnTheStack(ShownBox box) { Span<int> few = stackalloc int[2]; few[1] = 5; return Field(box, few) + few[1]; }
    public static int TextsAndNumbers(string[] all, Span<int> shown) { if (all.Length == 0 || shown.Length == 0) return 0; shown[0] = 2; return all.Length; }
}

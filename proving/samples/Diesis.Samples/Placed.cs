// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;

namespace Diesis.Samples;

/// <summary>Twenty bytes as three numbers, each with a place of its own: the usual way to write a long key.</summary>
[StructLayout(LayoutKind.Explicit, Size = 20)]
public struct LongKey(ulong low, ulong middle, uint high)
{
    [FieldOffset(0)] private ulong _low = low;
    [FieldOffset(8)] private ulong _middle = middle;
    [FieldOffset(16)] private uint _high = high;

    public readonly int Compare(LongKey other)
    {
        int result = _high.CompareTo(other._high);
        if (result != 0) return result;
        result = _middle.CompareTo(other._middle);
        return result != 0 ? result : _low.CompareTo(other._low);
    }

    public readonly bool IsSame(LongKey other) => _low == other._low && _middle == other._middle && _high == other._high;

    /// <summary>One more, with the carry: each number is changed and the others stay.</summary>
    public void Next()
    {
        if (++_low == 0 && ++_middle == 0) _high++;
    }

    public static LongKey Of(uint high) => new(1, 2, high);

    public static uint HighOf(LongKey key) => key._high;
}

/// <summary>Two of them with room between, a number that is not at the beginning, and fields in another order than their places.</summary>
[StructLayout(LayoutKind.Explicit)]
public struct KeyRange(LongKey from, LongKey to, short kind)
{
    [FieldOffset(24)] private LongKey _to = to;
    [FieldOffset(0)] private LongKey _from = from;
    [FieldOffset(50)] private short _kind = kind;
    [FieldOffset(49)] private bool _isOpen;

    public readonly bool Has(LongKey key) => _from.Compare(key) <= 0 && (_isOpen || key.Compare(_to) < 0);

    public short Open()
    {
        _isOpen = true;
        return _kind;
    }

    public void Turn() => (_from, _to) = (_to, _from);
}

/// <summary>An object with offsets, and with a reference at one of them.</summary>
[StructLayout(LayoutKind.Explicit)]
public sealed class PlacedCounter(byte size)
{
    [FieldOffset(8)] private readonly int[] _steps = new int[size];
    [FieldOffset(16)] private int _at;

    public bool Add(int step)
    {
        if (_at == _steps.Length) return false;
        _steps[_at++] = step;
        return true;
    }

    public int Last() => _at > 0 ? _steps[_at - 1] : -1;
}

[StructLayout(LayoutKind.Explicit)]
internal struct HalfOverlaid
{
    [FieldOffset(0)] public int Whole;
    [FieldOffset(2)] public short High;

    public short Get(int x) { Whole = x; return High; }
}

/// <summary>The number lies over the last four bytes of the key.</summary>
[StructLayout(LayoutKind.Explicit)]
internal struct KeyOverlaid
{
    [FieldOffset(0)] public LongKey Key;
    [FieldOffset(16)] public uint High;

    public uint Get(LongKey key) { Key = key; return High; }
}

/// <summary>A <c>ReadOnlyMemory</c> is a reference, a start and a length, so the number lies over the length.</summary>
[StructLayout(LayoutKind.Explicit)]
internal sealed class MemoryOverlaid
{
    [FieldOffset(0)] public ReadOnlyMemory<int> Numbers;
    [FieldOffset(12)] public int Length;

    public static int Get() { var both = new MemoryOverlaid { Numbers = new int[3] }; return both.Length; }
}

/// <summary>The same with a <c>Memory</c>, and a write to the number.</summary>
[StructLayout(LayoutKind.Explicit)]
internal sealed class ChangeableMemoryOverlaid
{
    [FieldOffset(0)] public Memory<int> Numbers;
    [FieldOffset(12)] public int Length;

    public static int Get() { var both = new ChangeableMemoryOverlaid { Numbers = new int[3] }; both.Length = 0; return both.Numbers.Length; }
}

/// <summary>How many bytes a <c>TimeSpan?</c> has is nothing that its fields say here.</summary>
[StructLayout(LayoutKind.Explicit)]
internal struct UnknownSize
{
    [FieldOffset(0)] public int Number;
    [FieldOffset(8)] public TimeSpan? Time;

    public int Get(int x) { Number = x; return Number; }
}

[InlineArray(4)]
internal struct FourNumbers
{
    private int _first;

    public int Get(int x) { _first = x; return _first; }
}

/// <summary>More room than its field needs, as the type under a buffer of fixed size has.</summary>
[StructLayout(LayoutKind.Sequential, Size = 16)]
internal struct MoreRoom
{
    public int First;

    public int Get(int x) { First = x; return First; }
}

[StructLayout(LayoutKind.Explicit)]
internal struct BesideNumbers
{
    [FieldOffset(0)] public FourNumbers Numbers;
    [FieldOffset(4)] public int Second;

    public int Get(int x) { Second = x; return Second; }
}

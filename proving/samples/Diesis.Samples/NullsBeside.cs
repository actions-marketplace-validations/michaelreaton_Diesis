// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;

namespace Diesis.Samples;

/// <summary>Arrays that may be null, seen through a <c>Span</c> or <c>Memory</c>. .NET takes null for no elements there.</summary>
internal sealed class Reservoir
{
    private int[]? _data;
    private byte[]? _raw;
    private string? _name;
    private Memory<int> _rest;

    public Reservoir(int data, int raw, string? name) { _data = new int[data & 7]; _raw = new byte[raw & 7]; _name = name; _rest = new int[raw & 3]; }

    public int SpanLength() => _data.AsSpan().Length;
    public int SpanFrom(int at) => _data.AsSpan(at).Length;
    public int SpanOfPart(int at, int count) => _data.AsSpan(at, count).Length;
    public int NewSpan() => new Span<int>(_data).Length;
    public int NewPart(int at, int count) => new ReadOnlySpan<int>(_data, at, count).Length;
    public int Turned() { ReadOnlySpan<int> all = _data; return all.Length; }
    public int RawLength() => _raw.AsSpan().Length;
    public int SumOfBytes() { if (_raw is null) return -1; int sum = 0; foreach (byte one in _raw.AsSpan()) sum += one; return sum; }
    public int Letters() { ReadOnlySpan<char> all = _name; return all.Length; }
    public int LettersFrom(int at) => _name.AsSpan(at).Length;
    public int NewMemory() => new ReadOnlyMemory<int>(_data).Length;
    public int NewMemoryPart(int at, int count) => new ReadOnlyMemory<int>(_data, at, count).Length;
    public int AsMemoryLength() => _data.AsMemory().Length;
    public bool IsSame(int[] other) => _data.AsSpan().SequenceEqual(other);

    // A Memory is never null, and stands beside an array that may be.
    public int Both() => _rest.Length + (_data?.Length ?? -1);
    public bool RestIsEmpty() => _rest.IsEmpty;
}

/// <summary>The same with changes. The array and the memory may be one, so a claim has to say that they are not.</summary>
internal sealed class Basin
{
    private int[]? _data;
    private Memory<int> _rest;

    public Basin(int count) { _data = new int[count & 7]; }

    public void CopyInto(int[] into) => _data!.CopyTo(into, 0);
    public void CopyIntoSpan(int[] into) => _data.CopyTo(into.AsSpan());
    public int Reset() { int before = _rest.Length; _rest = default; _data = null; return before; }
    public int Room() { _rest = new int[3]; _data ??= new int[2]; return _rest.Length + _data.Length; }
    public int Raise(int by) { if (_data is not { Length: > 1 } || _rest.Length < 2) return -1; _data[1] += by; return _rest.Span[1]; }
}

/// <summary>Where the span is of nothing or of an array, a model does not know which place it has.</summary>
internal sealed class RefusedReservoir(int count)
{
    private readonly int[]? _data = new int[count & 7];

    public int Second() { ReadOnlySpan<int> all = _data; return all.Length > 1 ? all[1] : -1; }
    public int Sum() { int sum = 0; foreach (int one in _data.AsSpan()) sum += one; return sum; }
}

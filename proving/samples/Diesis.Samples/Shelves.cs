// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;

namespace Diesis.Samples;

/// <summary>Calls a test can make without naming the method that runs.</summary>
internal interface IShelf
{
    int Free { get; }

    bool Put(int amount);
}

internal sealed class Shelf(int size) : IShelf, IComparable<Shelf>
{
    public static readonly int Largest = Environment.ProcessorCount + 1000;

    private int _count;

    public int Free => size - _count;

    public int Label { get; set; }

    public bool Put(int amount)
    {
        if (amount < 0 || amount > Free) return false;
        _count += amount;
        return true;
    }

    public int CompareTo(Shelf? other) => other is null ? 1 : _count.CompareTo(other._count);

    public override string ToString() => $"{_count} of {size}";
}

/// <summary>Has two conversions that differ only in what they give.</summary>
internal readonly struct Weight(int grams)
{
    public static explicit operator int(Weight weight) => weight.Grams;
    public static explicit operator long(Weight weight) => weight.Grams * 1000L;

    public int Grams { get; } = grams;
}

internal sealed class Drawer<T>
{
    private readonly List<T> _things = [];

    public void Add(T thing) => _things.Add(thing);

    public int Count => _things.Count;
}

/// <summary>Reads through a field that is still null and throws away what it finds. The call fails, and nothing in its result says so.</summary>
internal sealed class ReadsTooEarly
{
    private readonly int[]? _items;

    public ReadsTooEarly(int count) { _ = _items!.Length; Count = count; _items = new int[2]; }

    public int Count { get; }
    public int Length => _items!.Length;
}

/// <summary>Does so on one of two ways, where they have met again.</summary>
internal sealed class MayReadTooEarly
{
    private readonly int[]? _items;

    public MayReadTooEarly(int count, bool first) { if (first) _items = new int[count & 7]; if (_items!.Length == 3) Count = 0; Count = count; _items = new int[2]; }

    public int Count { get; }
    public int Length => _items!.Length;
}

/// <summary>Does so through a property.</summary>
internal sealed class ReadsPropertyTooEarly
{
    private readonly int[]? _items;

    public ReadsPropertyTooEarly(int count) { _ = Length; Count = count; _items = new int[2]; }

    public int Count { get; }
    public int Length => _items!.Length;
}

/// <summary>Does so in the second round of a loop.</summary>
internal sealed class ReadsInNextRound
{
    private int[]? _items = new int[1];

    public ReadsInNextRound(int count) { for (int i = 0; i < 3; i++) { _ = _items!.Length; _items = null; } Count = count; _items = new int[2]; }

    public int Count { get; }
    public int Length => _items!.Length;
}

/// <summary>Has a field that is null for a while, and does not read through it.</summary>
internal sealed class WaitsWithItsArray
{
    private readonly int[] _items;

    public WaitsWithItsArray(int count) { for (int i = 0; i < (count & 7); i++) Count += i; Own = Count + 1; _items = new int[Own & 3]; }

    public int Count { get; set; }
    public int Own { get; set; }
    public int Length => _items.Length;
}

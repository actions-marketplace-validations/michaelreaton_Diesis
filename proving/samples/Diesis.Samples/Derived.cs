// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;

namespace Diesis.Samples;

/// <summary>What several calculations have in common, with an automatic property, a field that is private, and one that a derived class hides.</summary>
internal class Gauge
{
    private int _reads;
    protected int _last;

    public Gauge() { _last = 1; }
    public Gauge(int length) : this() { Length = length; _last += 2; }

    public int Length { get; set; }
    public List<int> Results { get; set; } = [];

    public int Read() { _reads++; return _last; }
    public void Note(int value) { _last = value; Results.Add(value); }
    public int Reads => _reads;
}

/// <summary>Uses all of it on itself. Its own field is written before the constructor of the base class runs.</summary>
internal sealed class LevelGauge : Gauge
{
    private int _reads = 7;
    public short Step = 3;

    public LevelGauge() { }
    public LevelGauge(int length) : base(length) { _reads += Length + _last; }

    public int Own() => _reads * 2;
    public int Both() { _reads++; return Read() + Reads - _reads; }
    public int Calculate(int[] values)
    {
        if (values.Length == 0) return -1;
        Results.Clear();
        Results.Add(0);
        int total = 0;
        for (int i = 1; i < values.Length; i++)
        {
            if (values[i] > values[i - 1]) total += values[i];
            Results.Add(total);
        }
        Length = Results.Count;
        return total;
    }
    public void Twice(int value) { Note(value); Step++; Note(value + Step); }
}

/// <summary>Further down, and with nothing of its own.</summary>
internal class PlainGauge : Gauge;

internal sealed class DeepGauge(int length) : PlainGauge
{
    public int Depth { get; set; } = length;

    public int Down() { Depth--; Note(Depth); return Length + Read(); }
}

/// <summary>Has nothing of its own that can change, and its base class has.</summary>
internal sealed class TaggedGauge(int tag) : Gauge
{
    public int Tag { get; } = tag;

    public static int NoteAndRead(TaggedGauge gauge, int value) { TaggedGauge same = gauge; gauge.Note(value); return same.Read() + same.Tag + gauge.Reads; }
}

internal sealed class Ticket(int id) : Counter
{
    public int Id { get; } = id;

    public static int CountTwice(Ticket ticket) { Ticket same = ticket; ticket.Next(); ticket.Count += 5; return same.Next() + same.Id + ticket.Count; }
}

/// <summary>Has a field of a class that is derived from it. No structure of Lean can say that.</summary>
internal class Station
{
    public Stop? Next;
    public int Number;

    public int Double() => Number * 2;
}

internal sealed class Stop : Station
{
    public int Minutes;

    public int All() => Double() + Minutes;
}

/// <summary>Methods that know an object by its base class, or by its own.</summary>
internal static class Gauges
{
    public static int LastOf(Gauge gauge) => gauge.Read();
    public static int OfLevel(LevelGauge gauge) { gauge.Step++; return LastOf(gauge) + gauge.Reads + gauge.Step; }
    public static void Reset(Gauge gauge) { gauge.Length = 0; gauge.Results.Clear(); }
    public static int ResetLevel(LevelGauge gauge) { Reset(gauge); return gauge.Step + gauge.Length + gauge.Results.Count; }
    public static int OfNew(int length) { var gauge = new LevelGauge(length); gauge.Note(length); return gauge.Read() + gauge.Own() + gauge.Results.Count + gauge.Length; }
    public static int OfDeep(int length) { var gauge = new DeepGauge(length); return gauge.Down() + gauge.Down() + gauge.Results.Count; }
    public static Gauge AsGauge(int length) => new LevelGauge(length);
    public static int ByBase(int length) { Gauge gauge = new LevelGauge(length); gauge.Note(5); return gauge.Read() + gauge.Length; }
    public static int OfAll(List<LevelGauge> gauges) { int all = 0; foreach (LevelGauge gauge in gauges) all += gauge.Length + gauge.Reads + gauge.Step; return all; }
}

/// <summary>A generic base class with its type argument given by the class below.</summary>
internal class Shelved<T>(T first)
{
    public T First = first;
    public int Count { get; protected set; } = 1;

    public T Exchange(T other) { T before = First; First = other; Count++; return before; }
}

internal sealed class ShelvedLong(long first) : Shelved<long>(first - 1)
{
    public long Sum() => First + Count;
    public long Swap(long other) => Exchange(other) + Sum();
}

/// <summary>Classes that nothing can change, one derived from the other.</summary>
internal record Shape(int Width)
{
    public int Double() => Width * 2;
}

internal sealed record Box(int Width, int Height) : Shape(Width)
{
    public int Area() => Double() * Height;
}

internal static class Shapes
{
    public static int WidthOf(Shape shape) => shape.Double() + 1;
    public static int OfBox(Box box) => WidthOf(box) + box.Area() - box.Width;
    public static int OfNew(int x) => OfBox(new Box(x, 3));
    public static Shape AsShape(Box box) => box;
    public static int Wider(Box box) { Box wider = box with { Width = box.Width + 1 }; return wider.Area() - box.Area(); }
}

/// <summary>Has a field that can be written, though its base class has none.</summary>
internal sealed class Stretched(int width) : Fixed(width)
{
    public int Stretch;

    public int Grow() { Stretch++; return Width + Stretch; }
}

internal class Fixed(int width)
{
    public int Width { get; } = width;
}

internal static class RefusedDerived
{
    public static int WidthOf(Fixed one) => one.Width;
    public static int Snapshot(Stretched one) { Fixed same = one; one.Stretch++; return same.Width + same.Width * one.Stretch; }
    public static int Hash(LevelGauge gauge) => gauge.GetHashCode();
    public static void BothMayChange(Gauge gauge, LevelGauge level) { gauge.Length = 1; level.Length = 2; }
}

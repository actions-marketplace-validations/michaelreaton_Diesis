// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;

namespace Diesis.Samples.Ways.Addresses;

// Each class here has something of its own in the field `_one`, and most give an address in it to somebody else, in one of the ways that C# has. `Seen` says whether what is written through that address is then in the
// field. Where it is, the field counts as the only place of nothing, and `Write` needs its condition.

/// <summary>A span over the array, made from the address of its first element.</summary>
public sealed class SpanOverAnElement
{
    private readonly int[] _one = new int[2];

    public Span<int> Alias() => new(ref _one[0]);

    public static bool Seen() { var o = new SpanOverAnElement(); o.Alias()[0] = 7; return o._one[0] == 7; }

    public int Write(Span<int> place) { _one[0] = 1; place[0] = 2; return _one[0]; }
}

/// <summary>A reference to an element as a result.</summary>
public sealed class ElementGivenBack
{
    private readonly int[] _one = new int[2];

    public ref int First() => ref _one[0];

    public static bool Seen() { var o = new ElementGivenBack(); o.First() = 7; return o._one[0] == 7; }

    public int Write(Span<int> place) { _one[0] = 1; place[0] = 2; return _one[0]; }
}

/// <summary>The same, by a variable that is a reference.</summary>
public sealed class ElementInAVariable
{
    private readonly int[] _one = new int[2];

    public ref int At(int index)
    {
        ref int place = ref _one[0];
        if (index > 0) place = ref _one[1];
        return ref place;
    }

    public static bool Seen() { var o = new ElementInAVariable(); o.At(0) = 7; return o._one[0] == 7; }

    public int Write(Span<int> place) { _one[0] = 1; place[0] = 2; return _one[0]; }
}

/// <summary>A method is handed the address and gives it back.</summary>
public sealed class ElementThroughAMethod
{
    private readonly int[] _one = new int[2];

    private static ref int Same(ref int place) => ref place;

    public Span<int> Alias() => new(ref Same(ref _one[0]));

    public static bool Seen() { var o = new ElementThroughAMethod(); o.Alias()[0] = 7; return o._one[0] == 7; }

    public int Write(Span<int> place) { _one[0] = 1; place[0] = 2; return _one[0]; }
}

/// <summary>A struct on the stack has the address in a field.</summary>
public sealed class ElementInAStruct
{
    private readonly int[] _one = new int[2];

    public Place Alias() => new(ref _one[0]);

    public static bool Seen() { var o = new ElementInAStruct(); o.Alias().Set(7); return o._one[0] == 7; }

    public int Write(Span<int> place) { _one[0] = 1; place[0] = 2; return _one[0]; }

    public readonly ref struct Place(ref int place)
    {
        private readonly ref int _place = ref place;

        public void Set(int value) => _place = value;
    }
}

/// <summary>.NET makes the span from the address.</summary>
public sealed class SpanByMarshal
{
    private readonly int[] _one = new int[2];

    public Span<int> Alias() => MemoryMarshal.CreateSpan(ref _one[0], 2);

    public static bool Seen() { var o = new SpanByMarshal(); o.Alias()[0] = 7; return o._one[0] == 7; }

    public int Write(Span<int> place) { _one[0] = 1; place[0] = 2; return _one[0]; }
}

/// <summary>.NET gives the address of the first element.</summary>
public sealed class ReferenceByMarshal
{
    private readonly int[] _one = new int[2];

    public ref int First() => ref MemoryMarshal.GetArrayDataReference(_one);

    public static bool Seen() { var o = new ReferenceByMarshal(); o.First() = 7; return o._one[0] == 7; }

    public int Write(Span<int> place) { _one[0] = 1; place[0] = 2; return _one[0]; }
}

/// <summary>The address of an element, taken for one of another type.</summary>
public sealed class ReferenceAsAnother
{
    private readonly int[] _one = new int[2];

    public ref uint First() => ref Unsafe.As<int, uint>(ref _one[0]);

    public static bool Seen() { var o = new ReferenceAsAnother(); o.First() = 7; return o._one[0] == 7; }

    public int Write(Span<int> place) { _one[0] = 1; place[0] = 2; return _one[0]; }
}

/// <summary>A span over a part.</summary>
public sealed class PartOfTheArray
{
    private readonly int[] _one = new int[2];

    public Span<int> Alias() => _one.AsSpan(0, 1);

    public static bool Seen() { var o = new PartOfTheArray(); o.Alias()[0] = 7; return o._one[0] == 7; }

    public int Write(Span<int> place) { _one[0] = 1; place[0] = 2; return _one[0]; }
}

/// <summary>A span that nobody can write to, and that shows what others write.</summary>
public sealed class ReadOnlySpanOfTheArray
{
    private readonly int[] _one = new int[2];

    public ReadOnlySpan<int> Alias() => _one;

    public static bool Seen() { var o = new ReadOnlySpanOfTheArray(); ReadOnlySpan<int> alias = o.Alias(); o._one[0] = 7; return alias[0] == 7; }

    public int Write(ReadOnlySpan<int> place) { _one[0] = 1; return place[0]; }
}

/// <summary>A part of the array as a struct that can be kept.</summary>
public sealed class Segment
{
    private readonly int[] _one = new int[2];

    public ArraySegment<int> Alias() => new(_one, 0, 1);

    public static bool Seen() { var o = new Segment(); o.Alias().Array![0] = 7; return o._one[0] == 7; }

    public int Write(Span<int> place) { _one[0] = 1; place[0] = 2; return _one[0]; }
}

/// <summary>What .NET goes through the array with has the array.</summary>
public sealed class Enumerated
{
    private readonly int[] _one = new int[2];

    public System.Collections.IEnumerator Alias() => _one.GetEnumerator();

    public static bool Seen() { var o = new Enumerated(); System.Collections.IEnumerator all = o.Alias(); o._one[0] = 7; all.MoveNext(); return (int)all.Current! == 7; }

    public int Write(Span<int> place) { _one[0] = 1; place[0] = 2; return _one[0]; }
}

/// <summary>A list of arguments with <c>params</c> is the array itself when somebody has one.</summary>
public sealed class HandedAsParams
{
    private readonly int[] _one = new int[2];
    private static int[] s_last = [];

    public void Hand() => Take(_one);

    private static void Take(params int[] values) => s_last = values;

    public static bool Seen() { var o = new HandedAsParams(); o.Hand(); s_last[0] = 7; return o._one[0] == 7; }

    public int Write(Span<int> place) { _one[0] = 1; place[0] = 2; return _one[0]; }
}

/// <summary>A lambda that has <c>this</c> gives the array.</summary>
public sealed class ByALambdaWithThis
{
    private readonly int[] _one = new int[2];

    public Func<int[]> Alias() => () => _one;

    public static bool Seen() { var o = new ByALambdaWithThis(); o.Alias()()[0] = 7; return o._one[0] == 7; }

    public int Write(Span<int> place) { _one[0] = 1; place[0] = 2; return _one[0]; }
}

/// <summary>The array of a new array and its address, before a field gets it.</summary>
public sealed class AddressBeforeTheField
{
    private int[] _one = [];

    public ref int Renew()
    {
        int[] made = new int[2];
        ref int place = ref made[1];
        _one = made;
        return ref place;
    }

    public static bool Seen() { var o = new AddressBeforeTheField(); o.Renew() = 7; return o._one[1] == 7; }

    public int Write(Span<int> place) { _one[0] = 1; place[0] = 2; return _one[0]; }
}

/// <summary>An object with a number.</summary>
public sealed class Number
{
    private int _count;

    public int Count { get => _count; set => _count = value; }

    public ref int Place() => ref _count;

    public string Text() => _count.ToString(System.Globalization.CultureInfo.InvariantCulture);
}

/// <summary>The object in the field gives a reference to its number.</summary>
public sealed class PlaceInAnObject
{
    private readonly Number _one = new();

    public ref int Alias() => ref _one.Place();

    public static bool Seen() { var o = new PlaceInAnObject(); o.Alias() = 7; return o._one.Count == 7; }

    public int Write(Number other) { _one.Count = 1; other.Count = 2; return _one.Count; }
}

/// <summary>Here nobody else gets anything: the addresses are used at once, and for numbers only.</summary>
public sealed class UsedAtOnce
{
    private readonly int[] _one = new int[2];
    private readonly Number _two = new();

    public static bool Seen() => false;

    public int Write(Span<int> place)
    {
        _one[0] = 1;
        _one[1]++;
        ref int first = ref _one[0];
        first += 2;
        Add(ref _one[1], 3);
        place[0] = 2;
        return _one[0];
    }

    public string Text() => _one[0].ToString(System.Globalization.CultureInfo.InvariantCulture) + _two.Text();

    private static void Add(ref int to, int more) => to += more;
}

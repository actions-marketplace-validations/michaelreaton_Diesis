// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Runtime.InteropServices;

namespace Diesis.Samples;

/// <summary>Fields that are <c>readonly</c>, and that are handed on by reference to somebody who only reads them.</summary>
internal static class ReadOnlyFields
{
    private static readonly int Number = 3;
    private static readonly decimal Rate = 1.25m;
    private static readonly long Asked = 7;
    private static readonly Mark Marked = new(5);
    private static readonly int InASpan = 11;
    private static readonly Marker Kept = new(6);

    public static int OfNumber() => Number;
    public static decimal OfRate() => Rate;
    public static long OfAsked() => Asked;
    public static int OfMarked() => Marked.Value;
    public static int OfInASpan() => InASpan;
    public static int OfKept() => Kept.Value;

    /// <summary>They are looked at for what they do to the fields. Not all of them have a model.</summary>
    internal static class Readers
    {
        public static int Twice() => Twice(in Number) + Twice(in Number);
        private static int Twice(in int number) { ref readonly int same = ref number; return same * 2; }
        public static bool IsMore(decimal than) => Rate.CompareTo(than) > 0 || decimal.Truncate(Rate) > than;
        public static string AsText() => Asked.ToString() + Marked.ToString() + Marked.Twice() + Marked.Equals(new Mark(2)) + (Marked == new Mark(3));
        public static int Count() { var one = new ReadOnlySpan<int>(in InASpan); return one.Length + one[0] + MemoryMarshal.CreateReadOnlySpan(in InASpan, 1).IndexOf(11); }
        public static int OfAnObject() => Kept.Again() + Kept.InASpan();
    }

    internal readonly record struct Mark(int Value)
    {
        public int Twice() => 2 * Value;
    }

    internal sealed class Marker(int value)
    {
        private readonly int _value = value;
        public int Value => _value;
        public int Again() => Add(in _value);
        public int InASpan() => new ReadOnlySpan<int>(in _value)[0];
        private static int Add(in int number) => number + number;
    }
}

/// <summary>Here somebody writes through such a reference, without <c>unsafe</c>, or lets .NET compare a struct that then writes to itself.</summary>
internal static class RefusedReadOnlyFields
{
    private static readonly int Number = 3;
    private static readonly int Handed = 3;
    private static readonly int Made = 3;
    private static readonly int Back = 3;
    private static readonly Wavering Compared = new() { Number = 3 };
    private static readonly Pretending Pretended = new(3);
    private static readonly Marker Kept = new(3);
    private static readonly Marker Inside = new(3);
    private static readonly Holding Held = new(3);

    public static int OfNumber() => Number;
    public static void WriteNumber() => MemoryMarshal.GetReference(new ReadOnlySpan<int>(in Number)) = 99;
    public static int OfHanded() => Handed;
    public static void WriteHanded() => Write(in Handed);
    private static void Write(in int number) => MemoryMarshal.GetReference(new ReadOnlySpan<int>(in number)) = 99;
    public static int OfMade() => Made;
    public static void WriteMade() { ref readonly int made = ref Made; MemoryMarshal.GetReference(MemoryMarshal.CreateReadOnlySpan(in made, 1)) = 99; }
    public static int OfBack() => Back;
    public static void WriteBack() => MemoryMarshal.GetReference(new ReadOnlySpan<int>(in Itself(in Back))) = 99;
    private static ref readonly int Itself(in int number) => ref number;
    public static int OfCompared() => Compared.Number;
    public static void WriteCompared() => _ = new ReadOnlySpan<Wavering>(in Compared).SequenceCompareTo([default]);
    public static int OfPretended() => Pretended.Number;
    public static void WritePretended() => _ = Pretended.Equals(default);
    public static int OfKept() => Kept.Value;
    public static void WriteKept() => Kept.Write();
    public static int OfInside() => Inside.Value;
    public static void WriteInside() => Inside.WriteTo(Inside);
    public static int OfHeld() => Held.Value;
    public static void WriteHeld() => Held.Compare();

    internal sealed class Marker(int value)
    {
        private readonly int _value = value;
        public int Value => _value;
        public void Write() => MemoryMarshal.GetReference(new ReadOnlySpan<int>(in _value)) = 99;
        public void WriteTo(Marker other) { if (_value == other._value) other.Write(); }
    }

    internal sealed class Holding(int value)
    {
        private readonly Wavering _value = new() { Number = value };
        public int Value => _value.Number;
        public void Compare() => _ = new ReadOnlySpan<Wavering>(in _value).SequenceCompareTo([default]);
    }
}

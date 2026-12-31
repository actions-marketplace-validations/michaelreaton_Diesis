// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;

namespace Diesis.Samples;

/// <summary>An amount in one of some currencies.</summary>
public sealed record Price(long Cents, int Currency)
{
    public Price Plus(Price other) => this with { Cents = Cents + other.Cents };
}

/// <summary>With fields of every kind that an equality can have.</summary>
internal sealed record Offer(byte Kind, bool IsOpen, char Letter, uint Amount);

/// <summary>With an amount that only .NET can calculate with.</summary>
internal sealed record Bill(int Number, decimal Amount);

internal sealed record Donation(decimal Amount, string Currency);

/// <summary>It can change after it is made.</summary>
internal sealed record Counted
{
    public int Count { get; set; }

    public long Total { get; set; }
}

internal readonly record struct Window(int From, int To);

internal sealed record Lone(short Only);

/// <summary>With texts, of which one can be missing.</summary>
internal sealed record Contact(string Name, string? City, int Number);

internal readonly record struct Sticker(string? Text, byte Kind);

/// <summary>With a struct and an object that have an equality of their own.</summary>
internal sealed record OrderLine(Window Size, Price Cost, (int Row, string? Note) Mark);

internal sealed record PerhapsPriced(Price? Cost);

/// <summary>With an object that can change, one whose equality a person wrote, and one that asks the interface for it.</summary>
internal sealed record Counting(Counted All, Coin First, Plate Below);

internal sealed class Plate(int size) : IEquatable<Plate>
{
    public int Size { get; } = size;

    /// <summary>Nobody asks this one.</summary>
    public bool Equals(Plate other, int by) => Size == other.Size + by;

    bool IEquatable<Plate>.Equals(Plate? other) => other is not null && Size / 10 == other.Size / 10;

    public override bool Equals(object? obj) => false;
    public override int GetHashCode() => 0;
}

/// <summary>Records that are compared, and copied with a change.</summary>
internal static class Records
{
    public static bool Same(Price a, Price b) => a == b;
    public static bool Different(Price a, Price b) => a != b;
    public static bool SameByMethod(Price a, Price b) => a.Equals(b);
    public static bool SameOffer(Offer a, Offer b) => a == b;
    public static bool SameCounted(Counted a, Counted b) => a == b;
    public static bool SameWindow(Window a, Window b) => a == b;
    public static bool SameLone(Lone a, Lone b) => a == b;
    public static bool AfterChange(Price a, long cents) => a with { Cents = cents } == a;
    public static bool ToItself(Price a) => a.Plus(a) == a;
    public static int IsThere(Price a) => a == null ? 0 : a != null ? 1 : 2;
    public static bool NewIsThere(int x) => new Lone((short)x) != null && null != new Lone(1);

    public static bool SameTitled(Titled a, Titled b) => a == b;
    public static bool SameContact(Contact a, Contact b) => a == b;
    public static bool DifferentContact(Contact a, Contact b) => a != b;
    public static bool AfterRenaming(Contact a, string name) => a with { Name = name } == a;
    public static bool SameSticker(Sticker a, Sticker b) => a == b;
    public static bool IsStickerOfKind(Sticker a, byte kind) => a.Equals(new Sticker("x", kind));
    public static bool WithoutTexts(byte a, byte b) => new Sticker(null, a) == new Sticker { Kind = b };
    public static bool SameTexts(string? a, string? b) => EqualityComparer<string>.Default.Equals(a, b);
    public static bool SameOuter(Outer a, Outer b) => a == b;
    public static bool SameLine(OrderLine a, OrderLine b) => a == b;
    public static bool SamePerhaps(PerhapsPriced a, PerhapsPriced b) => a == b;
    public static bool WithoutAPrice(PerhapsPriced a) => new PerhapsPriced(null) == a;
    public static bool SameTally(Counting a, Counting b) => a == b;
    public static bool OtherSize(OrderLine a, Window size) => a with { Size = size } == a;
    public static bool SamePlates(Plate a, int size) => OfAnyType.AreEqual(a, new Plate(size));
    public static bool SameAsAny(string? a, int x) => OfAnyType.AreEqual(a, "x") || OfAnyType.AreEqual(x, 1);

    /// <summary>Nobody else can name this class, and none is derived from it.</summary>
    private record Hidden(int Width, int Height);

    public static int WithHidden(int width, int height) { var one = new Hidden(width, height); Hidden other = one with { Height = 3 }; return other.Width - one.Height + other.Height; }
    public static bool SameHidden(int width, int height) => new Hidden(width, 1) == new Hidden(height, 1);
}

internal static class OfAnyType
{
    public static bool AreEqual<T>(T a, T b) => EqualityComparer<T>.Default.Equals(a, b);
}

/// <summary>Of these the kernel knows nothing but the name of the question.</summary>
internal static class RecordsOfReals
{
    public static bool SameBill(Bill a, Bill b) => a == b;
    public static bool SameDonation(Donation a, Donation b) => a == b;
    public static bool SameAmount(int a, int b, decimal amount) => new Bill(a, amount) == new Bill(b, amount);
}

/// <summary>A record that another one is derived from, and one from which another could be.</summary>
public record Figure(int Width);

public sealed record Square(int Width, int Color) : Figure(Width);

public record Open(int Number);

/// <summary>The assembly of the old tests can name it, and so derive a class from it.</summary>
internal record Friendly(int Number);

/// <summary>Its equality is written by hand, and an object of it is not equal to itself.</summary>
public sealed record Odd(int Number)
{
    public bool Equals(Odd? other) => other is not null && Number != other.Number;

    public override int GetHashCode() => 0;
}

/// <summary>Records of which the model does not know all, each because of one thing.</summary>
internal static class RefusedRecords
{
    public static bool OfFigures(Figure a, Figure b) => a == b;
    public static bool OfSquares(Square a, Square b) => a == b;
    public static bool OfOpen(Open a, Open b) => a == b;
    public static Open WithOpen(Open a) => a with { Number = 1 };
    public static Friendly WithFriendly(Friendly a) => a with { Number = 1 };
    public static int CountIfSame(Counted a, Counted b) { if (a == b) a.Count++; return a.Count - b.Count; }
    public static bool OfOdd(Odd a, Odd b) => a == b;
    public static bool OfUnknownText(string a, int x) => EqualityComparer<string>.Default.Equals(a, $"{x}");
    public static bool OfReal(Weighed a, Weighed b) => a == b;
    public static bool WithAnArray(ListOfNumbers a, ListOfNumbers b) => a == b;
    public static bool WithAnObject(Posted a, Posted b) => a == b;
    public static bool WithAnOdd(WithOdd a, WithOdd b) => a == b;
    public static bool UnderTheNameAbove(Groat a, Penny b) => EqualityComparer<Penny>.Default.Equals(a, b);
    public static bool MadeUnderTheNameAbove(int x, Penny b) { Penny a = new Groat(x); return EqualityComparer<Penny>.Default.Equals(a, b); }
    public static bool HandedOverUnderTheNameAbove(Groat a, Penny b) => OfAnyType.AreEqual<Penny>(a, b);
    public static bool OfAClassBelow(Farthing a, Farthing b) => OfAnyType.AreEqual(a, b);
}

public sealed record Titled(string Name);

public sealed record Weighed(double Weight);

public sealed record Outer(Price Inner, int Number);

/// <summary>Two arrays are equal when they are one.</summary>
internal sealed record ListOfNumbers(int[] Numbers);

internal sealed record Posted(Envelope Inner);

internal sealed record WithOdd(Odd Inner);

/// <summary>It has the interface for the class above it, and .NET does not ask that one here.</summary>
internal sealed class Farthing(int value) : Penny(value);

/// <summary>It fills the place of the interface again, though the method of the class above is not virtual.</summary>
internal sealed class Groat(int value) : Penny(value), IEquatable<Penny>
{
    bool IEquatable<Penny>.Equals(Penny? other) => false;
}

internal class Penny(int value) : IEquatable<Penny>
{
    public int Value { get; } = value;

    public bool Equals(Penny? other) => other is not null && Value == other.Value;
    public override bool Equals(object? obj) => false;
    public override int GetHashCode() => 0;
}

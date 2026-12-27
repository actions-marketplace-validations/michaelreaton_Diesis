// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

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

/// <summary>It can change after it is made.</summary>
internal sealed record Counted
{
    public int Count { get; set; }

    public long Total { get; set; }
}

internal readonly record struct Window(int From, int To);

internal sealed record Lone(short Only);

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

    /// <summary>Nobody else can name this class, and none is derived from it.</summary>
    private record Hidden(int Width, int Height);

    public static int WithHidden(int width, int height) { var one = new Hidden(width, height); Hidden other = one with { Height = 3 }; return other.Width - one.Height + other.Height; }
    public static bool SameHidden(int width, int height) => new Hidden(width, 1) == new Hidden(height, 1);
}

/// <summary>Of these the kernel knows nothing but the name of the question.</summary>
internal static class RecordsOfReals
{
    public static bool SameBill(Bill a, Bill b) => a == b;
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
    public static bool OfText(Titled a, Titled b) => a == b;
    public static bool OfReal(Weighed a, Weighed b) => a == b;
    public static bool Nested(Outer a, Outer b) => a == b;
}

public sealed record Titled(string Name);

public sealed record Weighed(double Weight);

public sealed record Outer(Price Inner, int Number);

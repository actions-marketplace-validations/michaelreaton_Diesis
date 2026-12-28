// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;

namespace Diesis.Samples;

/// <summary>A struct with the equality that editors write.</summary>
internal readonly struct Mark(int row, byte column) : IEquatable<Mark>
{
    public int Row { get; } = row;
    public byte Column { get; } = column;

    public bool Equals(Mark other) => Row == other.Row && Column == other.Column;
    public override bool Equals(object? obj) => obj is Mark other && Equals(other);
    public override int GetHashCode() => Row * 31 + Column;
}

/// <summary>A class that nothing can change, with an equality that somebody wrote.</summary>
internal sealed class Badge(int number, bool isPaid)
{
    public int Number { get; } = number;
    public bool IsPaid { get; } = isPaid;

    public override bool Equals(object? obj)
    {
        if (ReferenceEquals(this, obj)) return true;
        return obj is Badge other && Number == other.Number && IsPaid == other.IsPaid;
    }

    public override int GetHashCode() => Number;
}

/// <summary>Takes any object, and tests for one type.</summary>
internal static class Tested
{
    public static bool IsMark(object? obj) => obj is Mark;
    public static int RowOf(object? obj) => obj is Mark mark ? mark.Row : -1;
    public static int NumberOf(object? obj) => (obj as Badge)?.Number ?? -1;
    public static bool IsPaid(object obj) => obj is Badge { IsPaid: true };
    public static bool IsAbove(object? obj, int limit) => obj is int number && number > limit;
    public static bool IsUnsigned(object? obj) => obj is uint;
    public static bool IsDay(object? obj) => obj is DayOfWeek day && day > DayOfWeek.Tuesday;
    public static decimal Price(object? obj) => obj is decimal price ? price + 1 : 0;
    public static bool AreMarks(object? a, object? b) => a is Mark x && b is Mark y && x.Equals(y);
    public static int CountIn(object? obj) { if (obj is Tallied seen) { seen.Times++; return seen.Times; } return 0; }

    // Here null is not the same as an object of another type.
    public static int Which(object? obj) => obj is null ? 0 : obj is Badge badge ? badge.Number : -1;
    public static int Cast(object? obj) { var badge = (Badge?)obj; return badge is null ? -1 : badge.Number; }
    public static int CastMark(object? obj) => ((Mark)obj!).Row;

    // Calls with an object that is known.
    public static bool OfMark(Mark a, Mark b) => a.Equals((object)b);
    public static bool OfNumber(Mark a, int number) => a.Equals((object)number);
    public static int OfInt(int number) => IsAbove(number, 3) ? 1 : IsUnsigned(number) ? 2 : 3;
    public static int OfNothing() => RowOf(null) + Which(null) + NumberOf(null);
    public static int CountOn(Tallied seen) { CountIn(seen); return CountIn(seen) + seen.Times; }
}

/// <summary>Here a build without optimization keeps the answer to a question in a variable, so that the models of both builds say the same in other words.</summary>
internal static class TestedLater
{
    public static int CompareTo(int x, object? obj)
    {
        if (obj is null) return 1;
        if (obj is not int other) throw new ArgumentException("not a number");
        return x < other ? -1 : x > other ? 1 : 0;
    }

    public static bool OfBadge(Badge a, Badge? b) => a.Equals((object?)b);

    public static int OfAnother(int number) => Tested.Which(new Badge(number, true)) + CompareTo(number, 5);
}

/// <summary>What cannot be said about an object of any type.</summary>
internal static class RefusedTested
{
    public static int OfTwoTypes(object? obj) => obj is Mark mark ? mark.Row : obj is Badge badge ? badge.Number : 0;
    public static bool IsText(object? obj) => obj is string text && text.Length == 3;
    public static bool IsArray(object? obj) => obj is int[] numbers && numbers.Length == 3;
    public static bool IsRules(object? obj) => obj is IRules;
    public static int CastNumber(object? obj) => obj is null ? 0 : (int)obj;
    public static bool AreOne(object? a, object? b) => a is Mark && ReferenceEquals(a, b);
    public static int HandedOn(object? obj) => Tested.RowOf(obj) + Tested.RowOf(obj);
    public static bool OfUnknown(object? obj, object? other) => Tested.IsMark(other) || obj is null;
    public static bool SameType(object? obj) => obj is Badge badge && badge.GetType() == obj.GetType();
}

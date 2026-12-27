// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;

namespace Diesis.Samples;

/// <summary>
/// What the compiler lets a program ask of a record: of one from which others can be derived, and of a sealed one. A test runs each method also with an object of the derived record, which has answers of its
/// own. The type parameter has no meaning. It keeps these methods away from what is done with all the samples.
/// </summary>
internal static class RecordCalls<T>
{
    public static bool IsNothing(OpenDot? a) => a == null;
    public static bool IsSomething(OpenDot? a) => a != null;
    public static bool ThereIsNothing(OpenDot a) => a == null!;
    public static bool ThereIsSomething(OpenDot a) => a != null!;
    public static bool NothingIs(OpenDot? a) => null == a;
    public static bool NothingIsNot(OpenDot? a) => null != a;
    public static bool IsNull(OpenDot? a) => a is null;
    public static bool IsNotNull(OpenDot? a) => a is not null;
    public static bool AreEqual(OpenDot a, OpenDot b) => a == b;
    public static bool AreNotEqual(OpenDot a, OpenDot b) => a != b;
    public static bool AreEqualOrNull(OpenDot? a, OpenDot? b) => a == b;
    public static bool EqualsAnother(OpenDot a, OpenDot b) => a.Equals(b);
    public static bool EqualsNull(OpenDot a) => a.Equals(null);
    public static bool EqualsAnyNull(OpenDot a) => a.Equals((object?)null);
    public static bool EqualsAny(OpenDot a, OpenDot b) => a.Equals((object)b);
    public static bool EqualsOfTwo(OpenDot a, OpenDot b) => Equals(a, b);
    public static bool ByTheComparer(OpenDot a, OpenDot b) => EqualityComparer<OpenDot>.Default.Equals(a, b);
    public static bool AreOne(OpenDot a, OpenDot b) => ReferenceEquals(a, b);
    public static int Hash(OpenDot a) => a.GetHashCode();
    public static string? Text(OpenDot a) => a.ToString();
    public static string InAText(OpenDot a) => $"{a}";
    public static int Changed(OpenDot a, int y) => (a with { Y = y }).X;
    public static OpenDot Copied(OpenDot a) => a with { };
    public static int TakenApart(OpenDot a) { (int x, int y) = a; return x - y; }
    public static bool HasPattern(OpenDot? a) => a is { X: 1 };
    public static bool HasPlaces(OpenDot? a) => a is (1, _);
    public static int Reads(OpenDot a) => a.X - a.Y;
    public static int ReadsWhatOthersCanWrite(OpenDot a) => a.Sum;
    public static int CallsWhatOthersCanWrite(OpenDot a) => a.Twice();
    public static int CallsItsOwn(OpenDot a) => a.Difference();
    public static bool IsNothingWhenNull(OpenDot? a) { if (a is null) return a == null; return false; }

    public static bool IsNothingLast(LastDot? a) => a == null;
    public static bool IsSomethingLast(LastDot? a) => a != null;
    public static bool ThereIsNothingLast(LastDot a) => a == null!;
    public static bool AreEqualLast(LastDot a, LastDot b) => a == b;
    public static bool EqualsAnotherLast(LastDot a, LastDot b) => a.Equals(b);
    public static int ChangedLast(LastDot a, int y) => (a with { Y = y }).X;
    public static int CallsItsOwnLast(LastDot a) => a.Twice();

    public static bool IsNothingBelow(BelowEqualToNull? a) => a == null;
    public static bool IsSomethingBelow(BelowEqualToNull? a) => a != null;
    public static bool ThereIsNothingBelow(BelowEqualToNull a) => a == null!;
    public static bool NothingIsBelow(BelowEqualToNull? a) => null == a;
    public static bool IsNullBelow(BelowEqualToNull? a) => a is null;
    public static bool EqualsNullBelow(BelowEqualToNull a) => a.Equals(null);
    public static bool AreEqualBelow(BelowEqualToNull a, BelowEqualToNull b) => a == b;
    public static bool AreEqualOrNullBelow(BelowEqualToNull? a, BelowEqualToNull? b) => a == b;

    public static bool IsNothingBelowPlain(BelowPlain? a) => a == null;
    public static bool IsSomethingBelowPlain(BelowPlain? a) => a != null;
    public static bool AreEqualOrNullBelowPlain(BelowPlain? a, BelowPlain? b) => a == b;
}

internal record OpenDot(int X, int Y)
{
    public virtual int Sum => X + Y;
    public virtual int Twice() => 2 * X;
    public int Difference() => X - Y;
}

/// <summary>A record whose objects say that they are equal to everything.</summary>
internal sealed record EqualToAll(int X, int Y) : OpenDot(X, Y)
{
    public override int Sum => 7;
    public override int Twice() => 7;
    public bool Equals(EqualToAll? other) => true;
    public override int GetHashCode() => 7;
    public override string ToString() => "7";
}

internal sealed record LastDot(int X, int Y)
{
    public int Twice() => 2 * X;
}

/// <summary>A record whose objects say that they are equal to null. What the compiler writes for a record derived from it asks this one first.</summary>
internal record EqualToNull(int X)
{
    public virtual bool Equals(EqualToNull? other) => true;
    public override int GetHashCode() => 0;
}

internal record BetweenThem(int X) : EqualToNull(X);

internal sealed record BelowEqualToNull(int X) : BetweenThem(X);

internal record Plain(int X);

internal sealed record BelowPlain(int X, int Y) : Plain(X);

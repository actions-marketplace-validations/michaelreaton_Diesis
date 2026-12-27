// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;

namespace Diesis.Samples;

/// <summary>An object that nothing can change, with an equality that somebody wrote.</summary>
internal sealed class Coin(int value, byte kind) : IEquatable<Coin>
{
    public int Value { get; } = value;
    public byte Kind { get; } = kind;

    public bool Equals(Coin? other)
    {
        if (ReferenceEquals(this, other)) return true;
        if (other is null) return false;
        return Value == other.Value && Kind == other.Kind;
    }

    public override bool Equals(object? obj) => obj is Coin other && Equals(other);
    public override int GetHashCode() => Value * 31 + Kind;

    public static bool operator ==(Coin? a, Coin? b) => ReferenceEquals(a, b) || (a is not null && b is not null && a.Equals(b));
    public static bool operator !=(Coin? a, Coin? b) => !(a == b);
}

/// <summary>An object that can change, with fields that may be null.</summary>
internal sealed class Envelope
{
    public Coin? Fee { get; set; }
    public decimal Weight;
    public int Pages;

    public static bool Alike(Envelope a, Envelope b)
    {
        if (ReferenceEquals(b, a)) return true;
        if (a.Pages != b.Pages || a.Weight != b.Weight) return false;
        if (a.Fee is null) return b.Fee is null;
        return b.Fee is not null && a.Fee == b.Fee;
    }

    public static bool HasRoomFor(Envelope a, Envelope b) => ReferenceEquals(a, b) || a.Pages >= b.Pages;
}

internal static class Coins
{
    public static bool WithItself(Coin a) => a.Equals(a);
    public static bool ByOperator(Coin a, Coin b) => a == b;
    public static bool ByOther(Coin a, Coin b) => a != b;
    public static bool Made(int x, int y) => new Coin(x & 3, 1) == new Coin(y & 3, 1);
    public static bool AfterAChange(Envelope a, int pages) { int before = a.Pages; a.Pages = pages; return Envelope.HasRoomFor(a, a) && before == pages; }
}

/// <summary>Here the answer depends on whether both are one object, or it cannot be seen that it does not.</summary>
internal static class RefusedEquality
{
    public static bool IsOne(Coin a, Coin b) => ReferenceEquals(a, b);
    public static bool AreTwo(Coin a, Coin b) => !ReferenceEquals(a, b) && a.Value == b.Value;
    public static bool Below(Coin a, Coin b) => ReferenceEquals(a, b) || a.Value < b.Value;
    public static int Compare(Coin a, Coin b) => ReferenceEquals(a, b) ? 0 : a.Value - b.Value;
    public static bool SameWeight(Load a, Load b) => ReferenceEquals(a, b) || a.Weight == b.Weight;
    public static bool OnceMore(Coin a, Coin b, int x) => ReferenceEquals(a, b) || a.Value == b.Value + x;
}

/// <summary>A number that is not a number is not equal to itself.</summary>
internal sealed class Load(double weight)
{
    public double Weight { get; } = weight;
}

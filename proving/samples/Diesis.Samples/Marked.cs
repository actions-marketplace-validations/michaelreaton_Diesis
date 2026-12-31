// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Runtime.CompilerServices;
using System.Text;

namespace Diesis.Samples;

/// <summary>Is not equal to itself.</summary>
public sealed class NeverItself
{
    public int N { get; init; }
    [CompilerGenerated] public bool Equals(NeverItself other) => (object)this != other && N == other.N;
}

/// <summary>Is equal to itself only sometimes.</summary>
public sealed class ItselfAboveZero : IEquatable<ItselfAboveZero>
{
    public int N { get; init; }
    [CompilerGenerated] public bool Equals(ItselfAboveZero? other) => (object)this == other ? N > 0 : other is not null && N == other.N;
    public override bool Equals(object? obj) => Equals(obj as ItselfAboveZero);
    public override int GetHashCode() => N;
}

/// <summary>Calls null an equal.</summary>
public sealed record LikesNull(int N)
{
    [CompilerGenerated] public bool Equals(LikesNull? other) => other is null || N == other.N;
    public override int GetHashCode() => 0;
}

/// <summary>Calls null an equal, and is no record.</summary>
public sealed class EqualToNone
{
    public int N { get; init; }
    [CompilerGenerated] public bool Equals(EqualToNone? other) => other is null || N == other.N;
}

/// <summary>What its operators say has nothing to do with the objects.</summary>
public sealed class Turned
{
    public int N { get; init; }
    [CompilerGenerated] public static bool operator ==(Turned? a, Turned? b) => a is not null;
    [CompilerGenerated] public static bool operator !=(Turned? a, Turned? b) => a is null;
    public override bool Equals(object? obj) => obj is Turned;
    public override int GetHashCode() => N;
}

/// <summary>Gives another type each time.</summary>
public record ManyTypes(int N)
{
    private static int s_asked;
    [CompilerGenerated] protected virtual Type EqualityContract { [CompilerGenerated] get => s_asked++ % 2 == 0 ? typeof(int) : typeof(string); }
}

/// <summary>Has no type to give.</summary>
public record NoType(int N)
{
    [CompilerGenerated] protected virtual Type EqualityContract { [CompilerGenerated] get => throw new InvalidOperationException(); }
}

/// <summary>A class with the mark of those behind lambdas, and with methods that ask for its object.</summary>
[CompilerGenerated]
public class Asked
{
    public virtual int Kind() => 1;
    public bool IsItself(Asked other) => (object)this == other;
    public int KindOf() => Kind();
}

[CompilerGenerated]
public sealed class AskedMore : Asked
{
    public override int Kind() => 2;
}

/// <summary>Has a comparison of its own, which the one that the compiler writes for the record derived from it asks first.</summary>
public record Compared(int N)
{
    public virtual bool Equals(Compared? other) => other is not null && N == other.N;
    public override int GetHashCode() => N;
}

public sealed record Above(int N, int M) : Compared(N);

public sealed record Unmarked(int N);

/// <summary>What the compiler writes for a declaration, beside methods that only have its mark.</summary>
public sealed record MarkedPrice(int Net)
{
    public int Rate { get; set; }
    public event Action? Changed;
    [CompilerGenerated] public int Gross(int count) => unchecked(count * Net * 3);
    [CompilerGenerated] public int Twice { [CompilerGenerated] get => unchecked(Rate * 2); }
    public Func<int, int> More() => count => unchecked(count + Net);
    public void Tell() => Changed?.Invoke();
}

/// <summary>Is no record. Its methods only have the names that the compiler gives to methods of its own.</summary>
internal struct MarkedWeight : IComparable<MarkedWeight>
{
    public int Grams;
    [CompilerGenerated] public readonly bool Equals(MarkedWeight other) => Grams == other.Grams;
    [CompilerGenerated] public readonly bool PrintMembers(StringBuilder text) => text.Length == Grams;
    [CompilerGenerated] readonly int IComparable<MarkedWeight>.CompareTo(MarkedWeight other) => Grams.CompareTo(other.Grams);
    [CompilerGenerated] public void add_Grams(int more) => Grams += more;
}

/// <summary>A record, though the compiler has not written each of its methods.</summary>
public readonly record struct MarkedStep(int Length)
{
    private bool PrintMembers(StringBuilder text) => text.Length == Length;
}

/// <summary>Looks like a record, with one more method that has a name of the compiler's. It asks for something else, which can be null.</summary>
public struct MarkedLength
{
    public int N { get; init; }
    [CompilerGenerated] public static bool operator ==(MarkedLength a, MarkedLength b) => a.N == b.N;
    [CompilerGenerated] public static bool operator !=(MarkedLength a, MarkedLength b) => a.N != b.N;
    [CompilerGenerated] public override readonly string ToString() => "";
    [CompilerGenerated] public readonly bool Equals(int[]? other) => other!.Length == N;
    public override readonly bool Equals(object? obj) => false;
    public override readonly int GetHashCode() => N;
}

/// <summary>The same in a record.</summary>
public record struct MarkedLengthInAStruct(int N)
{
    [CompilerGenerated] public readonly bool Equals(int[]? other) => other!.Length == N;
}

/// <summary>The same in a record that is a class.</summary>
public sealed record MarkedLengthInARecord(int N)
{
    [CompilerGenerated] public bool Equals(int[]? other) => other!.Length == N;
}

/// <summary>A record whose own comparison does not ask for null, and two more methods with this name that say something else about null than "no".</summary>
public sealed record MarkedUnasked(int N)
{
    [CompilerGenerated] public bool Equals(MarkedUnasked? other) => other!.N == N;
    [CompilerGenerated] public bool Equals(MarkedUnasked? other, MarkedUnasked? orElse) => other is null ? orElse is null : other.N == N || orElse?.N == N;
    [CompilerGenerated] public bool Equals(int[]? other) => other is null || other.Length == N;
    public override int GetHashCode() => N;
}

/// <summary>The same in a class that is no record.</summary>
public sealed class MarkedLengthInAClass
{
    public int N { get; init; }
    [CompilerGenerated] public static bool operator ==(MarkedLengthInAClass? a, MarkedLengthInAClass? b) => a!.N == b!.N;
    [CompilerGenerated] public static bool operator !=(MarkedLengthInAClass? a, MarkedLengthInAClass? b) => a!.N != b!.N;
    [CompilerGenerated] public override string ToString() => "";
    [CompilerGenerated] public bool Equals(int[]? other) => other!.Length == N;
    public override bool Equals(object? obj) => false;
    public override int GetHashCode() => N;
}

/// <summary>Has the mark at one of its operators only.</summary>
public struct MarkedAtOne
{
    public int N { get; init; }
    public static bool operator ==(MarkedAtOne a, MarkedAtOne b) => a.N == b.N;
    [CompilerGenerated] public static bool operator !=(MarkedAtOne a, MarkedAtOne b) => a.N != b.N;
    [CompilerGenerated] public override readonly string ToString() => "";
    [CompilerGenerated] public readonly bool Equals(int[]? other) => other!.Length == N;
    public override readonly bool Equals(object? obj) => false;
    public override readonly int GetHashCode() => N;
}

/// <summary>Has it at the other one only.</summary>
public struct MarkedAtAnother
{
    public int N { get; init; }
    [CompilerGenerated] public static bool operator ==(MarkedAtAnother a, MarkedAtAnother b) => a.N == b.N;
    public static bool operator !=(MarkedAtAnother a, MarkedAtAnother b) => a.N != b.N;
    [CompilerGenerated] public override readonly string ToString() => "";
    [CompilerGenerated] public readonly bool Equals(int[]? other) => other!.Length == N;
    public override readonly bool Equals(object? obj) => false;
    public override readonly int GetHashCode() => N;
}

/// <summary>Has a name that nobody can write, and a person wrote it.</summary>
file static class MarkedHere
{
    [CompilerGenerated] public static int Next(int n) => n + 1;
}

/// <summary>
/// Methods that ask code with the mark <c>[CompilerGenerated]</c>, which a person wrote, or a generator of code. .NET does not look at it, so what is true of the compiler's own code need not be true here.
/// </summary>
public static class Marked
{
    public static bool IsItself(int n)
    {
        var one = new NeverItself { N = n };
        return one.Equals(one);
    }

    public static bool AreEqual(NeverItself a, NeverItself b) => a.Equals(b);
    public static bool IsAboveZero(ItselfAboveZero a) => a.Equals(a);
    public static bool IsEqualToNone(EqualToNone a, EqualToNone? b) => a.Equals(b);
    public static bool IsEqualToNull(EqualToNone a) => a.Equals(null);
    public static bool IsNull(LikesNull a) => a == null;
    public static bool IsNoNull(LikesNull a) => a != null;
    public static bool TurnedIsNull(Turned a) => a == null;
    public static bool NullIsTurned(Turned a) => null == a;
    public static bool NullIsNull() => (Turned?)null == null;
    public static bool IsBelowNull(Above a) => a == null;
    public static bool IsPlainNull(Unmarked a) => a == null || null == a;
    public static bool HasManyTypes(int n) => new ManyTypes(n) == new ManyTypes(n);
    public static bool HasNoType(int n) => new NoType(n) == new NoType(n);
    public static int KindOf(Asked asked) => asked.Kind();
    public static int KindOfAnother() => new AskedMore().KindOf();
    public static bool IsOne(Asked a, Asked b) => a.IsItself(b);

    /// <summary>Looks like a class in which the compiler keeps delegates. There is one field, whatever is put there.</summary>
    [CompilerGenerated]
    private static class Keeper
    {
        internal static Func<int>? s_first;
        internal static Func<int>? s_second;
        internal static Func<int>? s_third;
    }

    /// <summary>Has a field for each T.</summary>
    [CompilerGenerated]
    private static class Keeper<T>
    {
        internal static Func<int>? s_own;
        internal static Func<int>? s_other;
    }

    private static class SizeOf<T>
    {
        private static int Size() => typeof(T) == typeof(int) ? 4 : 8;
        internal static int Kept() => (Keeper.s_second ??= new Func<int>(Size))();
    }

    private static int Size<T>() => typeof(T) == typeof(int) ? 4 : 8;
    private static int KeptSize<T>() => (Keeper.s_first ??= new Func<int>(Size<T>))();
    private static int KeptOwnSize<T>() => (Keeper<T>.s_own ??= new Func<int>(Size<T>))();
    private static int KeptOtherSize<T>() => (Keeper<int>.s_other ?? (Keeper<T>.s_other = new Func<int>(Size<T>)))();
    public static int SizeOfFirst() => KeptSize<int>() * 10 + KeptSize<long>();
    public static int SizeOfClass() => SizeOf<int>.Kept() * 10 + SizeOf<long>.Kept();
    public static int SizeOfOther() => KeptOtherSize<int>() * 10 + KeptOtherSize<long>();
    public static int SizeOfOwn() => KeptOwnSize<int>() * 10 + KeptOwnSize<long>();
    public static int SizeOfInt() => (Keeper.s_third ??= new Func<int>(Size<int>))();
    public static int NextHere(int n) => MarkedHere.Next(n);
    public static bool IsLongAsNone(int n) => new MarkedLength { N = n }.Equals((int[]?)null);
    public static bool IsLongAsNoneInAStruct(int n) => new MarkedLengthInAStruct(n).Equals((int[]?)null);
    public static bool IsLongAsNoneInARecord(int n) => new MarkedLengthInARecord(n).Equals((int[]?)null);
    public static bool IsLongAsNoneInAClass(int n) => new MarkedLengthInAClass { N = n }.Equals((int[]?)null);
    public static bool AreAlikeUnasked(MarkedUnasked a, MarkedUnasked? b) => a.Equals(b);
    public static bool IsNoneOrAsLong(MarkedUnasked a, int[]? b) => a.Equals(b);
    public static bool IsLikeOneOf(MarkedUnasked a, MarkedUnasked? b, MarkedUnasked? c) => a.Equals(b, c);
    public static bool AreAlike(MarkedLengthInAClass? a, MarkedLengthInAClass? b) => a == b;
    public static bool IsLongAsNoneWithOneMark(int n) => new MarkedAtOne { N = n }.Equals((int[]?)null);
    public static bool IsLongAsNoneWithAnotherMark(int n) => new MarkedAtAnother { N = n }.Equals((int[]?)null);
}

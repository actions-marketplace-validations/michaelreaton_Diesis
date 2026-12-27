// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Diagnostics.CodeAnalysis;

namespace Diesis.Samples;

/// <summary>Takes parameters that may be null, as C# says it with <c>?</c>.</summary>
internal static class Errand
{
    // Tests in the forms in which people write them.
    public static int Value(Stamp? stamp) => stamp?.Value ?? -1;
    public static bool IsGiven(int[]? values) => values is not null;
    public static int LengthOr(int[]? values, int other) { if (values == null) return other; return values.Length; }
    public static int Early(Stamp? a, Stamp? b) => (a ?? b)?.Day ?? 0;
    public static int Both(Stamp? a, int[]? b) => a is { Value: > 0 } && b is { Length: > 1 } ? a.Value + b[1] : 0;
    public static Stamp Or(Stamp? stamp, int day) { stamp ??= new Stamp(day, 1); return stamp; }
    public static Stamp? Later(Stamp? stamp, int day) => stamp is null || stamp.Day < day ? null : stamp;
    public static int Total(IReadOnlyList<int>? values) { if (values is null) return -1; int sum = 0; foreach (int value in values) sum += value; return sum; }
    public static int InRounds(Stamp? stamp, int rounds) { int sum = 0; for (int i = 0; i < (rounds & 7); i++) sum += stamp?.Value ?? i; return sum; }
    public static int OfTwo(int[]? a, int[]? b) => a is null ? b is null ? 0 : b.Length : b is null ? -a.Length : a.Length - b.Length;

    // Without a question mark, but allowed.
    public static int Allowed([AllowNull] int[] values) => values is null ? -1 : values.Length;
    public static int AllowedAndUsed([AllowNull] Stamp stamp, int by) => 100 / by + stamp!.Value;

    // Uses without a test fail for null.
    public static int First(int[]? values) => values![0];
    public static int Divided(Stamp? stamp, int by) => 100 / by + stamp!.Value;
    public static int Needed(int[]? values) { ArgumentNullException.ThrowIfNull(values); return values.Length; }
    public static int NeededToo(Stamp? stamp) => (stamp ?? throw new ArgumentNullException(nameof(stamp))).Value;
    public static int Tried(int[]? values) { try { return values!.Length; } catch (NullReferenceException) { return -1; } }

    // Changes in what is there.
    public static void Fill(int[]? values, int x) { if (values is null) return; for (int i = 0; i < values.Length; i++) values[i] = x + i; }
    public static int Count(Tallied? seen) { if (seen == null) return -1; return ++seen.Times; }
    public static void Raise(List<int>? all) => all?.Add(all.Count);
    public static void Mark(Parcel? parcel, Stamp? stamp) { if (parcel is not null) parcel.Stamp = stamp; }
    public static void Put(Parcel parcel, Stamp? stamp) => parcel.Stamp = stamp;

    // What is given goes on to another method, before or after a test.
    public static int Twice(Stamp? stamp) => Value(stamp) + Value(stamp);
    public static int CountTwice(Tallied? seen) { Count(seen); return Count(seen); }
    public static int CountWhenGiven(Tallied? seen) => seen is null ? 7 : Count(seen) + seen.Times;
    public static void FillHanded(int[]? values) => Fill(values, 3);
    public static int FillThenRead(int[]? values) { Fill(values, 5); return values is { Length: > 1 } ? values[1] : -5; }
    public static int EarlyOf(Stamp? stamp, int day) => Early(null, stamp) + Early(new Stamp(day, 2), stamp);

    // The caller has null, something, or one of both.
    public static int OfNone() { Fill(null, 1); Raise(null); return Value(null) + LengthOr(null, 4) + Count(null); }
    public static int OfEither(int value) => Value(value > 0 ? null : new Stamp(1, value));
    public static int OfNew(int count) { var seen = new Tallied(); Count(seen); if (count > 3) Count(seen); return seen.Times; }
    public static int Filled(int[] values) { Fill(values, 7); return values.Length > 0 ? values[0] : 0; }
    public static int OfField(Parcel parcel) => Value(parcel.Stamp) + (parcel.IsEmpty ? 1 : 0);
    public static int OfWrong() => First(null);
}

/// <summary>Is made with what may be null.</summary>
internal sealed class Address(Stamp? stamp, int[]? rooms)
{
    private readonly int _rooms = rooms?.Length ?? 0;
    public Stamp? Stamp { get; } = stamp;

    public int Cost() => Stamp is null ? _rooms : _rooms + Stamp.Value;
    public static int OfNone(int count) => new Address(null, count is > 0 and < 5 ? new int[count] : null).Cost();
    public static int Of(Stamp? stamp) => new Address(stamp, null).Cost();
}

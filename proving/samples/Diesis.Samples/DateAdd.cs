// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;

namespace Diesis.Samples;

/// <summary>A struct holding a <see cref="DateTime"/> to check field receivers.</summary>
internal struct DateBox
{
    public DateTime When;
}

/// <summary>
/// <see cref="DateTime"/> addition and <see cref="TimeSpan"/> construction with whole numbers, whose models are exact
/// whole-number arithmetic in 64 bits.
/// </summary>
internal static class DateAdd
{
    private static readonly double HeldDays = 3.0;

    private static int Bump(int[] counter, int value)
    {
        counter[0]++;
        return value;
    }

    // ---- DateTime.Add* with int ----

    public static DateTime AddDaysInt(DateTime d, int n) => d.AddDays(n);
    public static DateTime AddHoursInt(DateTime d, int n) => d.AddHours(n);
    public static DateTime AddMinutesInt(DateTime d, int n) => d.AddMinutes(n);
    public static DateTime AddSecondsInt(DateTime d, int n) => d.AddSeconds(n);
    public static DateTime AddMillisecondsInt(DateTime d, int n) => d.AddMilliseconds(n);
    public static DateTime AddMicrosecondsInt(DateTime d, int n) => d.AddMicroseconds(n);

    // ---- DateTime.AddDays with every integer width ----

    public static DateTime AddDaysSByte(DateTime d, sbyte n) => d.AddDays(n);
    public static DateTime AddDaysByte(DateTime d, byte n) => d.AddDays(n);
    public static DateTime AddDaysShort(DateTime d, short n) => d.AddDays(n);
    public static DateTime AddDaysUShort(DateTime d, ushort n) => d.AddDays(n);
    public static DateTime AddDaysChar(DateTime d, char n) => d.AddDays(n);
    public static DateTime AddDaysUInt(DateTime d, uint n) => d.AddDays(n);
    public static DateTime AddDaysLong(DateTime d, long n) => d.AddDays(n);
    public static DateTime AddDaysULong(DateTime d, ulong n) => d.AddDays(n);

    // ---- Other DateTime.Add* with uint, long and ulong ----

    public static DateTime AddHoursUInt(DateTime d, uint n) => d.AddHours(n);
    public static DateTime AddHoursLong(DateTime d, long n) => d.AddHours(n);
    public static DateTime AddHoursULong(DateTime d, ulong n) => d.AddHours(n);

    public static DateTime AddMinutesUInt(DateTime d, uint n) => d.AddMinutes(n);
    public static DateTime AddMinutesLong(DateTime d, long n) => d.AddMinutes(n);
    public static DateTime AddMinutesULong(DateTime d, ulong n) => d.AddMinutes(n);

    public static DateTime AddSecondsUInt(DateTime d, uint n) => d.AddSeconds(n);
    public static DateTime AddSecondsLong(DateTime d, long n) => d.AddSeconds(n);
    public static DateTime AddSecondsULong(DateTime d, ulong n) => d.AddSeconds(n);

    public static DateTime AddMillisecondsUInt(DateTime d, uint n) => d.AddMilliseconds(n);
    public static DateTime AddMillisecondsLong(DateTime d, long n) => d.AddMilliseconds(n);
    public static DateTime AddMillisecondsULong(DateTime d, ulong n) => d.AddMilliseconds(n);

    public static DateTime AddMicrosecondsUInt(DateTime d, uint n) => d.AddMicroseconds(n);
    public static DateTime AddMicrosecondsWidenedInt(DateTime d, int n) => d.AddMicroseconds((long)n);
    public static DateTime AddDaysWidenedUIntAsLong(DateTime d, uint n) => d.AddDays((long)(ulong)n);

    // ---- Whole double constants and special constants ----

    public static DateTime AddDaysZero(DateTime d) => d.AddDays(0.0);
    public static DateTime AddDaysNegativeZero(DateTime d) => d.AddDays(-0.0);
    public static DateTime AddDaysOne(DateTime d) => d.AddDays(1.0);
    public static DateTime AddDaysMinusOne(DateTime d) => d.AddDays(-1.0);
    public static DateTime AddDaysAtLimit(DateTime d) => d.AddDays(3_652_058.0);
    public static DateTime AddDaysAtNegativeLimit(DateTime d) => d.AddDays(-3_652_058.0);
    public static DateTime AddDaysPastLimit(DateTime d) => d.AddDays(3_652_059.0);
    public static DateTime AddDaysPastNegativeLimit(DateTime d) => d.AddDays(-3_652_059.0);
    public static DateTime AddDaysHugeConstant(DateTime d) => d.AddDays(1e20);
    public static DateTime AddDaysHeldConstant(DateTime d) => d.AddDays(HeldDays);
    public static DateTime AddDaysPositiveInfinity(DateTime d) => d.AddDays(double.PositiveInfinity);
    public static DateTime AddDaysNegativeInfinity(DateTime d) => d.AddDays(double.NegativeInfinity);

    public static DateTime AddMicrosecondsExactMaxDouble(DateTime d) => d.AddMicroseconds(315_537_897_599_999_936.0);
    public static DateTime AddMicrosecondsRoundedMaxDouble(DateTime d) => d.AddMicroseconds(315_537_897_599_999_999.0);
    public static DateTime AddMicrosecondsNegativeExactMaxDouble(DateTime d) => d.AddMicroseconds(-315_537_897_599_999_936.0);

    // ---- Locals, conditionals, receivers, round-trip, exceptions and state ----

    public static DateTime AddDaysConstLocal(DateTime d)
    {
        int n = 5;
        return d.AddDays(n);
    }

    public static DateTime AddDaysThroughDoubleLocal(DateTime d, int n)
    {
        double whole = n;
        return d.AddDays(whole);
    }

    public static DateTime AddDaysConditionalInt(DateTime d, bool pick, int a, int b) => d.AddDays(pick ? a : b);

    public static DateTime AddDaysConditionalConst(DateTime d, bool pick) => d.AddDays(pick ? 1.0 : -1.0);

    public static DateTime AddDaysConditionalMixed(DateTime d, bool pick, int n) => d.AddDays(pick ? (double)n : 1.0);

    public static DateTime AddDaysRefReceiver(ref DateTime d, int n) => d.AddDays(n);

    public static DateTime AddDaysFieldReceiver(DateBox box, int n) => box.When.AddDays(n);

    public static DateTime AddDaysArrayReceiver(DateTime[] dates, int index, int n) => dates[index].AddDays(n);

    public static DateTime AddDaysFromArrayElement(DateTime d, int[] offsets, int index) => d.AddDays(offsets[index]);

    public static DateTime AddDaysRoundTrip(DateTime d, int n) => d.AddDays(n).AddDays(-n);

    public static long AddDaysCaughtPreservesState(DateTime d, int n, int[] log)
    {
        if (log.Length == 0) return -1;
        try
        {
            log[0] = 1;
            DateTime shifted = d.AddDays(n);
            log[0] = 2;
            return shifted.Ticks;
        }
        catch (ArgumentOutOfRangeException)
        {
            return log[0];
        }
    }

    public static long AddDaysCaughtPreservesOperandWrite(DateTime d, int n, int[] counter)
    {
        if (counter.Length == 0) return -1;
        try
        {
            DateTime shifted = d.AddDays(Bump(counter, n));
            return shifted.Ticks + counter[0];
        }
        catch (ArgumentOutOfRangeException)
        {
            return counter[0];
        }
    }

    // ---- TimeSpan.From* integer overloads (.NET 9+) ----

    public static TimeSpan FromDaysInt(int days) => TimeSpan.FromDays(days);
    public static TimeSpan FromHoursInt(int hours) => TimeSpan.FromHours(hours);
    public static TimeSpan FromMinutesLong(long minutes) => TimeSpan.FromMinutes(minutes);
    public static TimeSpan FromSecondsLong(long seconds) => TimeSpan.FromSeconds(seconds);
    public static TimeSpan FromMillisecondsLong(long milliseconds) => TimeSpan.FromMilliseconds(milliseconds);
    public static TimeSpan FromMicrosecondsLong(long microseconds) => TimeSpan.FromMicroseconds(microseconds);
    public static TimeSpan FromDaysParts(int days, int hours, long minutes) => TimeSpan.FromDays(days, hours, minutes);

    // ---- TimeSpan.From*(double) with whole numbers ----

    public static TimeSpan FromDaysDoubleInt(int n) => TimeSpan.FromDays((double)n);
    public static TimeSpan FromDaysDoubleUInt(uint n) => TimeSpan.FromDays((double)n);
    public static TimeSpan FromDaysDoubleLong(long n) => TimeSpan.FromDays((double)n);
    public static TimeSpan FromDaysDoubleULong(ulong n) => TimeSpan.FromDays((double)n);

    public static TimeSpan FromHoursDoubleInt(int n) => TimeSpan.FromHours((double)n);
    public static TimeSpan FromHoursDoubleUInt(uint n) => TimeSpan.FromHours((double)n);
    public static TimeSpan FromHoursDoubleLong(long n) => TimeSpan.FromHours((double)n);
    public static TimeSpan FromHoursDoubleULong(ulong n) => TimeSpan.FromHours((double)n);

    public static TimeSpan FromMinutesDoubleInt(int n) => TimeSpan.FromMinutes((double)n);
    public static TimeSpan FromMinutesDoubleUInt(uint n) => TimeSpan.FromMinutes((double)n);

    public static TimeSpan FromSecondsDoubleInt(int n) => TimeSpan.FromSeconds((double)n);
    public static TimeSpan FromSecondsDoubleUInt(uint n) => TimeSpan.FromSeconds((double)n);

    public static TimeSpan FromMillisecondsDoubleInt(int n) => TimeSpan.FromMilliseconds((double)n);
    public static TimeSpan FromMillisecondsDoubleUInt(uint n) => TimeSpan.FromMilliseconds((double)n);

    public static TimeSpan FromMicrosecondsDoubleInt(int n) => TimeSpan.FromMicroseconds((double)n);
    public static TimeSpan FromMicrosecondsDoubleUInt(uint n) => TimeSpan.FromMicroseconds((double)n);

    public static TimeSpan FromDaysDoubleZero() => TimeSpan.FromDays(0.0);
    public static TimeSpan FromDaysDoubleNegativeZero() => TimeSpan.FromDays(-0.0);
    public static TimeSpan FromDaysDoubleOne() => TimeSpan.FromDays(1.0);
    public static TimeSpan FromDaysDoubleAtLimit() => TimeSpan.FromDays(10_675_199.0);
    public static TimeSpan FromDaysDoublePastLimit() => TimeSpan.FromDays(10_675_200.0);
    public static TimeSpan FromDaysDoubleNaN() => TimeSpan.FromDays(double.NaN);
    public static TimeSpan FromDaysDoublePositiveInfinity() => TimeSpan.FromDays(double.PositiveInfinity);
    public static TimeSpan FromDaysDoubleNegativeInfinity() => TimeSpan.FromDays(double.NegativeInfinity);
    public static TimeSpan FromMicrosecondsDoubleMaxTicks() => TimeSpan.FromMicroseconds(922_337_203_685_477_580.0);
    public static TimeSpan FromMicrosecondsDoubleMinTicks() => TimeSpan.FromMicroseconds(-922_337_203_685_477_580.0);
    public static TimeSpan FromDaysDoubleConditionalSpecial(bool isNaN) => TimeSpan.FromDays(isNaN ? double.NaN : double.PositiveInfinity);

    public static long FromDaysDoubleCaughtPreservesState(int n, int[] log)
    {
        if (log.Length == 0) return -1;
        try
        {
            log[0] = 1;
            TimeSpan span = TimeSpan.FromDays((double)n);
            log[0] = 2;
            return span.Ticks;
        }
        catch (OverflowException)
        {
            return log[0];
        }
    }
}

/// <summary>Calls with non-whole or calculated <c>double</c> values, which keep their opaque <c>double</c> model.</summary>
internal static class OpaqueDateAdd
{
    public static DateTime AddDaysDoubleParameter(DateTime d, double days) => d.AddDays(days);
    public static DateTime AddDaysFraction(DateTime d) => d.AddDays(1.5);
    public static DateTime AddDaysFractionPastLimit(DateTime d) => d.AddDays(3_652_059.5);
    public static DateTime AddDaysPlusHalf(DateTime d, int n) => d.AddDays((double)n + 0.5);
    public static DateTime AddDaysNegatedDouble(DateTime d, int n) => d.AddDays(-(double)n);
    public static TimeSpan FromDaysDoubleParameter(double days) => TimeSpan.FromDays(days);
    public static TimeSpan FromDaysFraction() => TimeSpan.FromDays(1.5);
}

/// <summary>Calls that cannot be modeled exactly in whole numbers and must be refused by name.</summary>
internal static class RefusedDateAdd
{
    private static readonly double HeldNaN = double.NaN;

    public static DateTime AddDaysNaN(DateTime d) => d.AddDays(double.NaN);
    public static DateTime AddDaysHeldNaN(DateTime d) => d.AddDays(HeldNaN);
    public static DateTime AddHoursNaN(DateTime d) => d.AddHours(double.NaN);
    public static DateTime AddMinutesNaN(DateTime d) => d.AddMinutes(double.NaN);
    public static DateTime AddSecondsNaN(DateTime d) => d.AddSeconds(double.NaN);
    public static DateTime AddMillisecondsNaN(DateTime d) => d.AddMilliseconds(double.NaN);
    public static DateTime AddMicrosecondsNaN(DateTime d) => d.AddMicroseconds(double.NaN);
    public static DateTime AddDaysConditionalNaN(DateTime d, bool pick) => d.AddDays(pick ? 1.0 : double.NaN);

    public static DateTime AddMicrosecondsLong(DateTime d, long n) => d.AddMicroseconds(n);
    public static DateTime AddMicrosecondsULong(DateTime d, ulong n) => d.AddMicroseconds(n);
    public static DateTime AddMicrosecondsSignExtendedULong(DateTime d, int n) => d.AddMicroseconds((ulong)(long)n);

    public static TimeSpan FromMinutesDoubleLong(long n) => TimeSpan.FromMinutes((double)n);
    public static TimeSpan FromMinutesDoubleULong(ulong n) => TimeSpan.FromMinutes((double)n);
    public static TimeSpan FromSecondsDoubleLong(long n) => TimeSpan.FromSeconds((double)n);
    public static TimeSpan FromSecondsDoubleULong(ulong n) => TimeSpan.FromSeconds((double)n);
    public static TimeSpan FromMillisecondsDoubleLong(long n) => TimeSpan.FromMilliseconds((double)n);
    public static TimeSpan FromMillisecondsDoubleULong(ulong n) => TimeSpan.FromMilliseconds((double)n);
    public static TimeSpan FromMicrosecondsDoubleLong(long n) => TimeSpan.FromMicroseconds((double)n);
    public static TimeSpan FromMicrosecondsDoubleULong(ulong n) => TimeSpan.FromMicroseconds((double)n);
}

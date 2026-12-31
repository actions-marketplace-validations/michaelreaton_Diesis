// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Diagnostics.Contracts;
using System.Globalization;
using System.Resources;
using System.Runtime.CompilerServices;

namespace Diesis.Samples;

/// <summary>ResX-style resource accessor with a public <see cref="Culture"/> property, matching strongly typed resource classes.</summary>
public static class PublicThrowResources
{
    private static ResourceManager? resourceMan;
    private static CultureInfo? resourceCulture;

    public static ResourceManager ResourceManager
    {
        get
        {
            if (object.ReferenceEquals(resourceMan, null))
            {
                ResourceManager temp = new ResourceManager("Diesis.Samples.ThrowMessageResources", typeof(PublicThrowResources).Assembly);
                resourceMan = temp;
            }
            return resourceMan;
        }
    }

    public static CultureInfo? Culture
    {
        get => resourceCulture;
        set => resourceCulture = value;
    }

    public static string? NegativeValue => ResourceManager.GetString("NegativeValue", resourceCulture);

    public static string? BadFormatFromResource => ResourceManager.GetString("BadFormatFromResource", resourceCulture);
}

/// <summary>Internal ResX-style resource accessor, including a missing key and a non-string entry.</summary>
internal static class InternalThrowResources
{
    private static ResourceManager? resourceMan;
    private static CultureInfo? resourceCulture;

    internal static ResourceManager ResourceManager
    {
        get
        {
            if (object.ReferenceEquals(resourceMan, null))
            {
                ResourceManager temp = new ResourceManager("Diesis.Samples.ThrowMessageResources", typeof(InternalThrowResources).Assembly);
                resourceMan = temp;
            }
            return resourceMan;
        }
    }

    internal static CultureInfo? Culture
    {
        get => resourceCulture;
        set => resourceCulture = value;
    }

    internal static string? NegativeValue => ResourceManager.GetString("NegativeValue", resourceCulture);

    internal static string? MissingKey => ResourceManager.GetString("KeyNotInManifest", resourceCulture);
}

/// <summary>ResX-style resource accessor pointing at a manifest resource that does not exist.</summary>
internal static class MissingManifestResources
{
    private static ResourceManager? resourceMan;

    internal static ResourceManager ResourceManager
    {
        get
        {
            if (object.ReferenceEquals(resourceMan, null))
            {
                ResourceManager temp = new ResourceManager("Diesis.Samples.DoesNotExist", typeof(MissingManifestResources).Assembly);
                resourceMan = temp;
            }
            return resourceMan;
        }
    }

    internal static string? SomeText => ResourceManager.GetString("SomeText", null);
}

internal static class ThrowMessageHelpers
{
    internal static void ThrowRange<T>(string paramName, T actualValue, T minInclusive, T maxInclusive)
        => throw new ArgumentOutOfRangeException(paramName, actualValue, FormattableString.Invariant($"Value should be in range [{minInclusive}-{maxInclusive}]"));

    internal static void CheckRange(string paramName, int value, int minInclusive, int maxInclusive)
    {
        if (value < minInclusive || value > maxInclusive)
            ThrowRange(paramName, value, minInclusive, maxInclusive);
    }

    internal static void CheckRange(string paramName, long value, long minInclusive, long maxInclusive)
    {
        if (value < minInclusive || value > maxInclusive)
            ThrowRange(paramName, value, minInclusive, maxInclusive);
    }

    internal static void FailWithMessage(string paramName, string message)
        => throw new ArgumentOutOfRangeException(paramName, message);

    internal static ArgumentOutOfRangeException MakeOutOfRange(int x)
    {
        if (x < 0)
            return new ArgumentOutOfRangeException(nameof(x), x, $"negative {x}");
        return new ArgumentOutOfRangeException(nameof(x), x, string.Format(CultureInfo.InvariantCulture, "positive {0}", x));
    }

    internal static int BumpFirst(int[] a)
    {
        a[0] = a[0] + 1;
        return a[0];
    }
}

/// <summary>
/// Methods whose throw-only branches build harmless exception messages via <see cref="string.Format(string, object?)"/>,
/// <see cref="FormattableString.Invariant"/>, interpolated strings, or verified embedded resources.
/// </summary>
public static class ThrowMessages
{
    public static int FormatOneArg(int x)
    {
        if (x < 0)
            throw new ArgumentOutOfRangeException(nameof(x), x, string.Format("Value must be >= 0, got {0}.", x));
        return x;
    }

    public static int FormatTwoArgs(int x, int max)
    {
        if (x > max)
            throw new ArgumentException(string.Format("min {0} should be <= max {1}", x, max), nameof(x));
        return x;
    }

    public static int FormatThreeArgs(int x, int min, int max)
    {
        if (x < min || x > max)
            throw new ArgumentOutOfRangeException(nameof(x), string.Format("{0} not in [{1}, {2}]", x, min, max));
        return x;
    }

    public static int FormatObjectArray(int a, int b, int c, int d)
    {
        if (a < 0)
        {
            object[] args = [a, b, c, d];
            throw new ArgumentException(string.Format("{0}, {1}, {2}, {3}", args), nameof(a));
        }
        return a;
    }

    public static int FormatEscapedBraces(int x)
    {
        if (x < 0)
            throw new ArgumentException(string.Format("{{x}} = {0}", x), nameof(x));
        return x;
    }

    public static int FormatInvariantDateOnly(int year, int month, int day)
    {
        var date = new DateOnly(year, month, day);
        if (date.Year < 2000)
            throw new ArgumentOutOfRangeException(nameof(year), string.Format(CultureInfo.InvariantCulture, "Date {0} too early.", date));
        return date.DayOfYear;
    }

    public static int FormatInvariantDateTimeAndTimeOnly(int hour)
    {
        if (hour is < 0 or > 23)
            throw new ArgumentOutOfRangeException(nameof(hour));
        // With a time of day, the constructor asks Windows whether it counts leap seconds, and there is no model for that.
        var dt = new DateTime(2026, 1, 1 + hour);
        var time = new TimeOnly(hour, 0);
        var dto = new DateTimeOffset(dt.Ticks, TimeSpan.Zero);
        if (hour < 6)
            throw new ArgumentOutOfRangeException(nameof(hour), string.Format(CultureInfo.InvariantCulture, "{0} / {1} / {2}", dt, time, dto));
        return hour;
    }

    public static long FormatTimeSpanAndEnum(long ticks, ByteMarks flags)
    {
        if (ticks < 0)
            throw new ArgumentOutOfRangeException(nameof(ticks), string.Format("span={0}, flags={1}", new TimeSpan(ticks), flags));
        return ticks;
    }

    public static int FormatNullableAndNull(int x, bool hasValue)
    {
        int? maybe = hasValue ? x : null;
        if (x < 0)
            throw new ArgumentOutOfRangeException(nameof(x), string.Format("maybe={0}, empty={1}", maybe, null));
        return x;
    }

    public static int FormatBuiltins(bool flag, char letter, double real, decimal amount)
    {
        if (!flag)
        {
            object[] args = [flag, letter, real, amount];
            throw new ArgumentException(string.Format("{0} {1} {2} {3}", args));
        }
        return letter;
    }

    public static int FormattableInvariantInt(int x, int min, int max)
    {
        ThrowMessageHelpers.CheckRange(nameof(x), x, min, max);
        return x;
    }

    public static long FormattableInvariantLong(long x)
    {
        ThrowMessageHelpers.CheckRange(nameof(x), x, -1000L, 1000L);
        return x;
    }

    public static int InterpolatedInt(int page)
    {
        if (page < 1)
            throw new ArgumentOutOfRangeException($"page = {page}. Page cannot be below 1.");
        return page;
    }

    public static int InterpolatedWithSubcall(int month, int day)
    {
        if (month is < 1 or > 12)
            throw new ArgumentOutOfRangeException(nameof(month), month, "Month must be between 1 and 12.");
        if (day < 1 || day > DateTime.DaysInMonth(2000, month))
            throw new ArgumentOutOfRangeException(nameof(day), day, $"Day must be between 1 and {DateTime.DaysInMonth(2000, month)} for month {month}.");
        return day;
    }

    public static int InterpolatedInvariantCreate(int year)
    {
        var date = new DateOnly(year, 1, 1);
        if (year < 2000)
            throw new ArgumentOutOfRangeException(nameof(year), string.Create(CultureInfo.InvariantCulture, $"Year {date} is before 2000."));
        return date.DayOfYear;
    }

    public static int InterpolatedStringAndAlignment(string? name, int x)
    {
        if (x < 0)
            throw new ArgumentException($"name={name}, x={x,8}");
        return x;
    }

    public static int InterpolatedWithTernary(bool flag, int x, int y)
    {
        if (x < 0)
            throw new ArgumentException($"picked={(flag ? x : y)}");
        return x;
    }

    public static int ResourcePublicCulture(int x)
    {
        if (x < 0)
            throw new ArgumentOutOfRangeException(nameof(x), PublicThrowResources.NegativeValue);
        return x;
    }

    public static int ResourceInternal(int x)
    {
        if (x < 0)
            throw new ArgumentOutOfRangeException(nameof(x), x, InternalThrowResources.NegativeValue);
        return x;
    }

    public static int ResourceMissingKeyReturnsNull(int x)
    {
        if (x < 0)
            throw new OverflowException(InternalThrowResources.MissingKey);
        return x;
    }

    public static int ThrowHelperAfterInterpolated(int x)
    {
        if (x < 0)
            ThrowMessageHelpers.FailWithMessage(nameof(x), $"negative {x}");
        return x;
    }

    public static int FormatIndexBeforeThrow(int[] a, int i, int x)
    {
        if (x < 0)
            throw new ArgumentException(string.Format("value={0}", a[i]));
        return x;
    }

    public static int InterpolatedDivideBeforeThrow(int x, int y)
    {
        if (x < 0)
            throw new ArgumentException($"ratio={x / y}");
        return x;
    }

    public static int InterpolatedNullPropertyBeforeThrow(string? s, int x)
    {
        if (x < 0)
            throw new ArgumentException($"len={s!.Length}");
        return x;
    }

    public static int CatchSameMethodIgnoresMessage(int x)
    {
        try
        {
            if (x < 0)
                throw new ArgumentOutOfRangeException(nameof(x), x, $"bad {x}");
            return x;
        }
        catch (ArgumentOutOfRangeException)
        {
            return -1;
        }
    }

    public static int CatchFactoryIgnoresMessage(int x)
    {
        try
        {
            if (x < 0)
                throw ThrowMessageHelpers.MakeOutOfRange(x);
            return x;
        }
        catch (ArgumentOutOfRangeException)
        {
            return -1;
        }
    }

    public static int CatchUncaughtOtherType(int x)
    {
        try
        {
            return FormatOneArg(x);
        }
        catch (InvalidOperationException)
        {
            return -1;
        }
    }

    public static int WriteBeforeMessageCaught(int[] a, int x)
    {
        try
        {
            a[0] = 7;
            if (x < 0)
                throw new ArgumentException($"bad {x}");
            return a[0];
        }
        catch (ArgumentException)
        {
            return a[0];
        }
    }

    public static int WriteInsideHoleCaught(int[] a, int x)
    {
        try
        {
            if (x < 0)
                throw new ArgumentException($"bumped {ThrowMessageHelpers.BumpFirst(a)}");
            return a[0];
        }
        catch (ArgumentException)
        {
            return a[0];
        }
    }

    public static int WriteAfterMessageBeforeThrowCaught(int[] a, int x)
    {
        try
        {
            if (x < 0)
            {
                string msg = string.Format("bad {0}", x);
                a[0] = 99;
                throw new ArgumentException(msg);
            }
            return a[0];
        }
        catch (ArgumentException)
        {
            return a[0];
        }
    }

    public static int MessageBuiltBeforeBranch(int x, bool fail)
    {
        string msg = $"x={x}";
        if (fail)
            throw new ArgumentException(msg);
        return x;
    }

    public static int FormatWithCurrentCulture(int x)
    {
        if (x < 0)
            throw new ArgumentException(string.Format(CultureInfo.CurrentCulture, "{0}", x));
        return x;
    }

    public static int InterpolatedWithFormatSpecifier(int x)
    {
        if (x < 0)
            throw new ArgumentException($"bad {x:D}");
        return x;
    }

    // The condition does not ask for the message.
    public static int CatchSameMethodWithFilter(int x)
    {
        try
        {
            if (x < 0)
                throw new ArgumentOutOfRangeException(nameof(x), x, $"bad {x}");
            return x;
        }
        catch (ArgumentOutOfRangeException) when (x < -10)
        {
            return -1;
        }
    }

    public static int CatchFactoryWithFilter(int x)
    {
        try
        {
            if (x < 0)
                throw ThrowMessageHelpers.MakeOutOfRange(x);
            return x;
        }
        catch (ArgumentOutOfRangeException) when (x < -10)
        {
            return -1;
        }
    }
}

internal sealed class ThrowingFormatter(int value)
{
    public override string ToString()
        => value < 0 ? throw new InvalidOperationException("boom") : "ok";
}

internal readonly struct ThrowingStruct(int value) : IFormattable
{
    public string ToString(string? format, IFormatProvider? formatProvider)
        => value < 0 ? throw new InvalidOperationException("boom") : "ok";

    public override string ToString() => ToString(null, null);
}

internal sealed class MutatingFormatter(int[] target)
{
    public override string ToString()
    {
        target[0] = 123;
        return "mutated";
    }
}

internal sealed class LoopingFormatter
{
    public override string ToString()
    {
        while (true) { }
    }
}

internal sealed class CustomFormatProvider : IFormatProvider, ICustomFormatter
{
    public object? GetFormat(Type? formatType)
        => formatType == typeof(ICustomFormatter) ? this : null;

    public string Format(string? format, object? arg, IFormatProvider? formatProvider)
        => throw new InvalidOperationException("custom formatter");
}

/// <summary>Throw-message shapes that must stay refused to preserve Conditions (1) through (4).</summary>
public static class RefusedThrowMessages
{
    public static int FormatWithNonConstantFormat(string format, int x)
    {
        if (x < 0)
            throw new ArgumentException(string.Format(format, x));
        return x;
    }

    public static int FormatWithResourceAsFormat(int x)
    {
        if (x < 0)
        {
            string format = PublicThrowResources.BadFormatFromResource!;
            throw new ArgumentException(string.Format(format, x));
        }
        return x;
    }

    public static int FormatWithUserClass(int x)
    {
        if (x < 0)
            throw new ArgumentException(string.Format("bad {0}", new ThrowingFormatter(x)));
        return x;
    }

    public static int FormatWithUserStruct(int x)
    {
        if (x < 0)
            throw new ArgumentException(string.Format("bad {0}", new ThrowingStruct(x)));
        return x;
    }

    public static int FormatWithUntrackedObject(object value, int x)
    {
        if (x < 0)
            throw new ArgumentException(string.Format("bad {0}", value));
        return x;
    }

    public static int FormatWithCustomProvider(int x)
    {
        if (x < 0)
            throw new ArgumentException(string.Format(new CustomFormatProvider(), "{0}", x));
        return x;
    }

    public static int FormatDateTimeWithoutInvariant(int year)
    {
        var dt = new DateTime(year, 1, 1);
        if (year < 2000)
            throw new ArgumentOutOfRangeException(nameof(year), string.Format("d={0}", dt));
        return dt.DayOfYear;
    }

    public static int FormatDateOnlyWithoutInvariant(int year)
    {
        var d = new DateOnly(year, 1, 1);
        if (year < 2000)
            throw new ArgumentOutOfRangeException(nameof(year), string.Format("d={0}", d));
        return d.DayOfYear;
    }

    public static int FormatTimeOnlyWithoutInvariant(int hour)
    {
        var t = new TimeOnly(hour, 0);
        if (hour < 6)
            throw new ArgumentOutOfRangeException(nameof(hour), string.Format("t={0}", t));
        return t.Hour;
    }

    public static int FormatDateTimeOffsetWithoutInvariant(int year)
    {
        var dto = new DateTimeOffset(year, 1, 1, 0, 0, 0, TimeSpan.Zero);
        if (year < 2000)
            throw new ArgumentOutOfRangeException(nameof(year), string.Format("d={0}", dto));
        return dto.DayOfYear;
    }

    public static int InterpolatedWithUserClass(int x)
    {
        if (x < 0)
            throw new ArgumentException($"bad {new ThrowingFormatter(x)}");
        return x;
    }

    public static int InterpolatedWithUserStruct(int x)
    {
        if (x < 0)
            throw new ArgumentException($"bad {new ThrowingStruct(x)}");
        return x;
    }

    public static int InterpolatedDateOnlyWithoutInvariant(int year)
    {
        var d = new DateOnly(year, 1, 1);
        if (year < 2000)
            throw new ArgumentOutOfRangeException(nameof(year), $"bad {d}");
        return d.DayOfYear;
    }

    public static int InterpolatedTimeOnlyWithoutInvariant(int hour)
    {
        var t = new TimeOnly(hour, 0);
        if (hour < 6)
            throw new ArgumentOutOfRangeException(nameof(hour), $"bad {t}");
        return t.Hour;
    }

    public static int InterpolatedWithCustomProvider(int x)
    {
        if (x < 0)
            throw new ArgumentException(string.Create(new CustomFormatProvider(), $"bad {x}"));
        return x;
    }

    public static int InterpolatedWithInitialBuffer(int x)
    {
        if (x < 0)
        {
            Span<char> buffer = stackalloc char[16];
            var handler = new DefaultInterpolatedStringHandler(4, 1, null, buffer);
            handler.AppendLiteral("bad ");
            handler.AppendFormatted(x);
            throw new ArgumentException(handler.ToStringAndClear());
        }
        return x;
    }

    public static int FormattableWithUserStruct(int x)
    {
        if (x < 0)
            ThrowMessageHelpers.ThrowRange(nameof(x), new ThrowingStruct(x), new ThrowingStruct(0), new ThrowingStruct(10));
        return x;
    }

    public static int ResourceMissingManifest(int x)
    {
        if (x < 0)
            throw new ArgumentException(MissingManifestResources.SomeText);
        return x;
    }

    public static int MutatingUserToString(int[] a, int x)
    {
        if (x < 0)
            throw new ArgumentException($"bad {new MutatingFormatter(a)}");
        return a[0];
    }

    public static int NonTerminatingUserToString(int x)
    {
        if (x < 0)
            throw new ArgumentException($"bad {new LoopingFormatter()}");
        return x;
    }

    public static int ContractFailedEvent(int x)
    {
        if (x < 0)
        {
            ContractHelper.RaiseContractFailedEvent(ContractFailureKind.Precondition, "negative", "x >= 0", null);
            throw new ArgumentException("negative");
        }
        return x;
    }

    public static int CatchSameMethodReadsMessage(int x)
    {
        try
        {
            if (x < 0)
                throw new ArgumentOutOfRangeException(nameof(x), x, $"bad {x}");
            return x;
        }
        catch (ArgumentOutOfRangeException e)
        {
            return e.Message.Length;
        }
    }

    public static string CatchSameMethodReturnsMessage(int x)
    {
        try
        {
            if (x < 0)
                throw new ArgumentOutOfRangeException(nameof(x), x, $"bad {x}");
            return "ok";
        }
        catch (ArgumentOutOfRangeException e)
        {
            return e.Message;
        }
    }

    public static int CatchSameMethodReadsParamName(int x)
    {
        try
        {
            if (x < 0)
                throw new ArgumentOutOfRangeException(nameof(x), x, $"bad {x}");
            return x;
        }
        catch (ArgumentOutOfRangeException e)
        {
            return e.ParamName is null ? 0 : 1;
        }
    }

    public static int CatchSameMethodWithFilterOnMessage(int x)
    {
        try
        {
            if (x < 0)
                throw new ArgumentOutOfRangeException(nameof(x), x, $"bad {x}");
            return x;
        }
        catch (ArgumentOutOfRangeException e) when (e.Message.Length > 0)
        {
            return -1;
        }
    }

    public static int CatchFactoryReadsMessage(int x)
    {
        try
        {
            if (x < 0)
                throw ThrowMessageHelpers.MakeOutOfRange(x);
            return x;
        }
        catch (ArgumentOutOfRangeException e)
        {
            return e.Message.Length;
        }
    }

    public static int CatchFactoryReadsParamName(int x)
    {
        try
        {
            if (x < 0)
                throw ThrowMessageHelpers.MakeOutOfRange(x);
            return x;
        }
        catch (ArgumentOutOfRangeException e)
        {
            return e.ParamName is null ? 0 : 1;
        }
    }

    public static int CatchCallerCallReadsMessage(int x)
    {
        try
        {
            return ThrowMessages.FormatOneArg(x);
        }
        catch (ArgumentOutOfRangeException e)
        {
            return e.Message.Length;
        }
    }

    public static int CatchCallerCallReadsParamName(int x)
    {
        try
        {
            return ThrowMessages.FormatOneArg(x);
        }
        catch (ArgumentOutOfRangeException e)
        {
            return e.ParamName is null ? 0 : 1;
        }
    }

    public static int CatchCallerCallWithFilter(int x)
    {
        try
        {
            return ThrowMessages.FormatOneArg(x);
        }
        catch (ArgumentOutOfRangeException) when (x < -10)
        {
            return -1;
        }
    }

    // The helper always throws, and never ends with an exception.
    public static int MessageBeforeACallThatCatches(int x)
    {
        _ = string.Format("{0}", x);
        ThrowsForItself();
        return x;
    }

    private static void ThrowsForItself()
    {
        try
        {
            throw new InvalidOperationException();
        }
        catch (InvalidOperationException)
        {
        }
    }

    public static int MessageOnNonThrowPathUnused(int x)
    {
        _ = string.Format("x={0}", x);
        return x;
    }

    public static string? ResourceReturnedDirectly()
        => PublicThrowResources.NegativeValue;

    public static int ResourceBuiltBeforeBranch(int x, bool fail)
    {
        string? msg = PublicThrowResources.NegativeValue;
        if (fail)
            throw new ArgumentException(msg);
        return x;
    }

    public static int ObjectArrayEscapes(int x)
    {
        object[] values = [x];
        if (x < 0)
            throw new ArgumentException(values.Length.ToString(CultureInfo.InvariantCulture));
        return x;
    }
}

/// <summary>A message for an exception that never comes, since the loop before it has no end.</summary>
internal static class ThrowMessagesAfterALoop
{
    public static int LoopAfterMessageBeforeThrow(int x)
    {
        if (x < 0)
        {
            string msg = $"bad {x}";
            while (x < 0) { }
            throw new ArgumentException(msg);
        }
        return x;
    }
}

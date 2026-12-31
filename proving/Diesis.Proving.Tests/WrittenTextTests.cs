// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using System.Numerics;
using System.Reflection;
using System.Runtime.CompilerServices;
using Diesis.Cli;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>An exception that says what is wrong, as programs have them.</summary>
internal sealed class RowMissingException(int row, string? table, DayOfWeek day) : Exception($"no row {row} in {table} on {day}, {(row < -5 ? "far" : "close")}")
{
    public int Row { get; } = row;
}

internal sealed class RowSpoiltException(int row) : ArgumentException("spoilt " + row, nameof(row));

internal sealed class RowOfNobodyException(ShoutingRow row) : Exception($"no row {row}");

/// <summary>.NET is asked for room for a number of characters that somebody else says.</summary>
internal sealed class RowsMissingException : Exception
{
    public RowsMissingException(int rows)
    {
        var text = new DefaultInterpolatedStringHandler(rows, 0);
        _ = text.ToStringAndClear();
    }
}

/// <summary>The text of this one fails.</summary>
internal sealed class ShoutingRow
{
    public override string ToString() => throw new NotSupportedException();
}

/// <summary>Methods whose exceptions have a message with values in it. They are read in their compiled form.</summary>
internal static class ProposedTextsOfValues
{
    public static int OfValues(int x) { if (x < 0) throw new ArgumentException($"{x} is not {nameof(x)} {x + 1L} {(byte)x} {x > 3} {(char)x} {(ulong)x} {(double)x} {(float)x} {(decimal)x} {(Int128)x}"); return x; }
    public static int OfTexts(int x) { string? none = x < -5 ? null : "some"; if (x < 0) throw new ArgumentException($"{none}: {x} {none,8}"); return x; }
    public static int WithFormats(int x) { if (x < 0) throw new ArgumentException($"{x:X8} {x:d3} {x:N0} {x,5} {x,-7:x2} {(decimal)x:0.00} {(double)x:E3} {(float)x:F2} {(DayOfWeek)x:G} {(DayOfWeek)x:D}"); return x; }
    public static int OfPerhapsNothing(int x) { int? some = x < -5 ? null : x; if (x < 0) throw new ArgumentException($"{some} " + some); return x; }
    public static int InCultures(int x) { if (x < 0) throw new ArgumentException(string.Create(CultureInfo.InvariantCulture, $"{x:N2}") + x.ToString(CultureInfo.CurrentCulture) + x.ToString("X", CultureInfo.InvariantCulture)); return x; }
    public static int WithPlus(int x) { if (x < 0) throw new ArgumentException("not " + x + "!" + (DayOfWeek)x); return x; }

    public static int WithManyParts(int x) { if (x < 0) throw new ArgumentException("not " + x + " or " + (x < -5 ? "far" : (x + 1).ToString()) + " or " + 7 / (x + 5) + "!"); return x; }

    /// <summary>With five parts the compiler uses an array. Here all are known, and so is the text.</summary>
    public static int OfKnownParts(int x) { string some = x < 0 ? "ab" : "c"; return (some + "d" + some + "e" + some + some).Length; }

    /// <summary>Here one array is known and the other is not.</summary>
    public static int OfBothKinds(int x)
    {
        string some = x < 0 ? "ab" : "c";
        string known = some + "d" + some + "e" + some, unknown = some + x + some + "e" + some;
        return x < -5 ? throw new ArgumentException(unknown) : known.Length;
    }

    public static int OfAnArrayOfTexts(int x) { string[] parts = ["not ", x.ToString()]; return x < 0 ? throw new ArgumentException(string.Concat(parts)) : parts.Length; }
    public static int LengthOfManyParts(int x) => ("not " + x + " or " + x + "!").Length;

    /// <summary>What stands between the braces is still calculated, and can fail.</summary>
    public static int OfWhatFails(int x) { if (x < 0) throw new ArgumentException($"{7 / (x + 5)} {checked(x - 2147483640)}"); return x; }

    public static int OfWhatChanges(int x) { string text = $"{x += 2} {x++}"; if (x < 0) throw new ArgumentException(text); return x; }
    public static int InARound(int x) { int sum = 0; for (int i = 0; i < 5; i++) { if (x + i == 3) throw new ArgumentException($"{x} at {i}"); sum += x; } return sum; }
    public static int IsCaught(int x) { try { if (x < 0) throw new ArgumentException($"{x}"); return x; } catch (ArgumentException) { return -7; } }
    public static int IsThrownAgain(int x) { try { return 7 / x; } catch (DivideByZeroException e) { throw new InvalidOperationException($"{x} fails", e); } }
    public static int OfMyOwn(int x) { if (x < 0) throw new RowMissingException(x, x < -3 ? null : "a table", DayOfWeek.Friday); return x > 5 ? throw new RowSpoiltException(x) : x; }
    public static int OfNothing(int x) { string text = $"{x} is not used"; return x + 1; }
    public static int OfAFormattable(int x) { if (x < 0) { object[] all = [x, "no"]; FormattableString text = FormattableStringFactory.Create("{0} {1}", all); all[1] = "yes"; throw new ArgumentException(FormattableString.Invariant(text)); } return x; }

    public static int Length(int x) => $"{x}".Length;
    public static string Itself(int x) => $"{x}";
    public static bool IsThree(int x) => $"{x}" == "3";
    public static int Longer(int x) { string all = ""; for (int i = 0; i < 3; i++) all = $"{all}{x}"; return x < 0 ? throw new ArgumentException(all) : x; }
    public static int OfRoomForAll(int x) { var text = new DefaultInterpolatedStringHandler(int.MaxValue, 0); _ = text.ToStringAndClear(); return x; }
    public static int OfRoomForSome(int x) { var text = new DefaultInterpolatedStringHandler(x, 0); _ = text.ToStringAndClear(); return x; }
    public static int OfRoomForMany(int x) { try { var text = new DefaultInterpolatedStringHandler(1, x); _ = text.ToStringAndClear(); return 1; } catch (OutOfMemoryException) { return 2; } }
    public static int OfRoomInAnException(int x) => x < 0 ? x : throw new RowsMissingException(x);
    public static int ThatFailsLater(int x) { if (x < 0) { object[] all = [x]; FormattableString text = FormattableStringFactory.Create("{0}", all); all[0] = new ShoutingRow(); throw new ArgumentException(FormattableString.Invariant(text)); } return x; }
    private static ArgumentException Made(int x) => new(string.Format(CultureInfo.InvariantCulture, "{0}", x));
    private static ArgumentException MadeByAnother(int x) => Made(x);
    public static int OfAnExceptionThatStays(int x) { _ = MadeByAnother(x); return x; }
    public static int OfAnObject(ShoutingRow row, int x) { if (x < 0) throw new ArgumentException($"{row}"); return x; }
    public static int OfAnyType(object row, int x) { if (x < 0) throw new ArgumentException($"{row}"); return x; }
    public static int OfAnArray(int[] rows, int x) { if (x < 0) throw new ArgumentException($"{rows}"); return x; }
    public static int OfTwo(int x) { if (x < 0) throw new ArgumentException($"{(x, x)}"); return x; }
    public static int OfALargeNumber(BigInteger x) { if (x.IsOne) throw new ArgumentException($"{x}"); return 1; }
    public static int WithAnotherFormat(int x) { if (x < 0) throw new ArgumentException($"{x:Q}"); return x; }
    public static int WithAnotherFormatOfAFloat(float x) { if (x < 0) throw new ArgumentException($"{x:X}"); return 1; }
    public static int WithAnotherFormatOfADecimal(decimal x) { if (x < 0) throw new ArgumentException($"{x:X}"); return 1; }
    public static int WithAnotherFormatOfADay(DayOfWeek x) { if (x < 0) throw new ArgumentException($"{x:N}"); return 1; }
    public static int WithAnotherToString(int x) { if (x < 0) throw new ArgumentException(x.ToString("Q")); return x; }
    public static int VeryWide(int x) { if (x < 0) throw new ArgumentException($"{x,30000}"); return x; }
    public static int OfMyOwnThatFails(int x) { if (x < 0) throw new RowOfNobodyException(new ShoutingRow()); return x; }
    public static bool IsNoCulture(int x) => CultureInfo.InvariantCulture is null || x == 3;

    /// <summary>Wrong for -5, where the text itself fails.</summary>
    public static bool OnlyTheOthersFail(int x) => (x < 0 && x != -5) || OfWhatFails(x) == x;

    public static bool NoneFailsFromZeroOn(int x) => x < 0 || OfWhatFails(x) == x;
}

/// <summary>Texts with values in them, which become the message of an exception.</summary>
public class WrittenTextTests
{
    private static readonly string Here = typeof(ProposedTextsOfValues).Assembly.Location;

    [Theory]
    [InlineData(nameof(ProposedTextsOfValues.OfValues), 1)]
    [InlineData(nameof(ProposedTextsOfValues.OfTexts), 1)]
    [InlineData(nameof(ProposedTextsOfValues.WithFormats), 1)]
    [InlineData(nameof(ProposedTextsOfValues.OfPerhapsNothing), 1)]
    [InlineData(nameof(ProposedTextsOfValues.InCultures), 1)]
    [InlineData(nameof(ProposedTextsOfValues.WithPlus), 1)]
    [InlineData(nameof(ProposedTextsOfValues.WithManyParts), 2)]
    [InlineData(nameof(ProposedTextsOfValues.OfKnownParts), 0)]
    [InlineData(nameof(ProposedTextsOfValues.OfBothKinds), 1)]
    [InlineData(nameof(ProposedTextsOfValues.OfWhatFails), 3)]
    [InlineData(nameof(ProposedTextsOfValues.OfWhatChanges), 1)]
    [InlineData(nameof(ProposedTextsOfValues.InARound), 1)]
    [InlineData(nameof(ProposedTextsOfValues.IsCaught), 0)]
    [InlineData(nameof(ProposedTextsOfValues.IsThrownAgain), 1)]
    [InlineData(nameof(ProposedTextsOfValues.OfMyOwn), 2)]
    [InlineData(nameof(ProposedTextsOfValues.OfNothing), 0)]
    [InlineData(nameof(ProposedTextsOfValues.OfAFormattable), 1)]
    public void A_model_ends_as_the_method_does(string method, int kindsOfException)
    {
        CodeModels models = CompiledCodeTests.ModelsOf(Here, $"{typeof(ProposedTextsOfValues).FullName}.{method}");
        var runner = new ModelRunner(models);
        MethodModel model = models.Methods.Single(m => m.Model.Method.Name == method).Model;
        MethodBase compiled = typeof(ProposedTextsOfValues).GetMethod(method)!;
        var exceptions = new HashSet<string>();
        foreach (int number in (int[])[int.MinValue, int.MinValue + 1, -300, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 300, int.MaxValue])
        {
            (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, [number], static place => Assert.Fail(place));
            Assert.True(runner.Agrees(model, given, result, exception, out string ends), $"{number}: the model {ends}, the method {exception ?? "returns"}");
            if (exception is not null) exceptions.Add(exception);
        }
        Assert.Equal(kindsOfException, exceptions.Count);
    }

    [Theory]
    [InlineData(nameof(ProposedTextsOfValues.Length), "a text that is not known")]
    [InlineData(nameof(ProposedTextsOfValues.LengthOfManyParts), "a text that is not known")]
    [InlineData(nameof(ProposedTextsOfValues.OfAnArrayOfTexts), "a text that is not known")]
    [InlineData(nameof(ProposedTextsOfValues.Itself), "a text that is not known")]
    [InlineData(nameof(ProposedTextsOfValues.IsThree), "a text that is not known")]
    [InlineData(nameof(ProposedTextsOfValues.Longer), "a text that is not known")]
    [InlineData(nameof(ProposedTextsOfValues.OfAnObject), "the text of a value of the type Diesis.Proving.Tests.ShoutingRow")]
    [InlineData(nameof(ProposedTextsOfValues.OfAnyType), "the text of a value of the type object")]
    [InlineData(nameof(ProposedTextsOfValues.OfAnArray), "the text of a value of the type int[]")]
    [InlineData(nameof(ProposedTextsOfValues.OfTwo), "the text of a value of the type System.ValueTuple<int, int>")]
    [InlineData(nameof(ProposedTextsOfValues.OfALargeNumber), "the text of a value of the type System.Numerics.BigInteger")]
    [InlineData(nameof(ProposedTextsOfValues.WithAnotherFormat), "a text with a format that is not known")]
    [InlineData(nameof(ProposedTextsOfValues.WithAnotherFormatOfAFloat), "a text with a format that is not known")]
    [InlineData(nameof(ProposedTextsOfValues.WithAnotherFormatOfADecimal), "a text with a format that is not known")]
    [InlineData(nameof(ProposedTextsOfValues.WithAnotherFormatOfADay), "a text with a format that is not known")]
    [InlineData(nameof(ProposedTextsOfValues.WithAnotherToString), "a text with a format that is not known")]
    [InlineData(nameof(ProposedTextsOfValues.VeryWide), "a text with a width that is not known or too large")]
    [InlineData(nameof(ProposedTextsOfValues.OfMyOwnThatFails), "an exception with a type of its own")]
    [InlineData(nameof(ProposedTextsOfValues.IsNoCulture), "a test of an object")]
    [InlineData(nameof(ProposedTextsOfValues.OfRoomForAll), "the method System.Runtime.CompilerServices.DefaultInterpolatedStringHandler.new(int, int)")]
    [InlineData(nameof(ProposedTextsOfValues.OfRoomForSome), "the method System.Runtime.CompilerServices.DefaultInterpolatedStringHandler.new(int, int)")]
    [InlineData(nameof(ProposedTextsOfValues.OfRoomForMany), "the method System.Runtime.CompilerServices.DefaultInterpolatedStringHandler.new(int, int)")]
    [InlineData(nameof(ProposedTextsOfValues.OfRoomInAnException), "an exception with a type of its own")]
    [InlineData(nameof(ProposedTextsOfValues.ThatFailsLater), "the method System.FormattableString.Invariant(System.FormattableString) with an argument whose text may fail or change state")]
    [InlineData(nameof(ProposedTextsOfValues.OfAnExceptionThatStays), "a message of an exception that is not thrown")]
    public void What_a_model_cannot_say_about_such_a_text_is_refused_by_name(string method, string construct)
        => Assert.Equal(construct, Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsOf(Here, $"{typeof(ProposedTextsOfValues).FullName}.{method}")).Construct);

    [Fact]
    public void A_claim_that_forgets_what_stands_in_the_text_gets_an_example()
    {
        (int exit, string text) = ProposeTests.Propose($"{typeof(ProposedTextsOfValues).FullName}.{nameof(ProposedTextsOfValues.OnlyTheOthersFail)}");
        Assert.Equal(CheckExport.ExitRejected, exit);
        Assert.Contains("throws System.DivideByZeroException", text, StringComparison.Ordinal);
        Assert.Equal(CheckExport.ExitAccepted, ProposeTests.Propose($"{typeof(ProposedTextsOfValues).FullName}.{nameof(ProposedTextsOfValues.NoneFailsFromZeroOn)}").Exit);
    }

    /// <summary>A model leaves out how a text is made. That is right only because none of these fails, whatever the value and the culture.</summary>
    [Fact]
    public void Dotnet_writes_every_value_with_each_format_that_a_model_takes()
    {
        CultureInfo[] cultures = [CultureInfo.InvariantCulture, CultureInfo.CurrentCulture, .. Enumerable.Range(0, 17).Select(Unusual)];
        string[] formats = [.. Enumerable.Range(' ', 95).SelectMany(static c => (string[])[$"{(char)c}", $"{(char)c}0", $"{(char)c}3", $"{(char)c}99"]), "", "0.00", "#,##0.##", "0,,", "#.#.#", "0,.,0", "#", new string('0', 41)];
        int written = Whole(sbyte.MinValue, (sbyte)0, sbyte.MaxValue) + Whole(byte.MinValue, (byte)10, byte.MaxValue) + Whole(short.MinValue, (short)-1, short.MaxValue) + Whole(ushort.MinValue, ushort.MaxValue)
            + Whole(int.MinValue, -1, 0, 12345, int.MaxValue) + Whole(0u, 9u, uint.MaxValue) + Whole(long.MinValue, -1L, 0L, long.MaxValue) + Whole(0ul, ulong.MaxValue) + Whole(nint.MinValue, 0, nint.MaxValue) + Whole((nuint)0, nuint.MaxValue)
            + Whole(Int128.MinValue, Int128.Zero, Int128.MaxValue) + Whole(UInt128.Zero, UInt128.MaxValue)
            + Real(double.NaN, double.PositiveInfinity, double.NegativeInfinity, -0.0, 0.0, double.Epsilon, -1.5, double.MinValue, double.MaxValue)
            + Real(float.NaN, float.PositiveInfinity, float.NegativeInfinity, -0f, 0f, float.Epsilon, -1.5f, float.MinValue, float.MaxValue)
            + Real(decimal.MinValue, new decimal(0, 0, 0, true, 28), 0m, 0.0000000000000000000000000001m, -1.50m, decimal.MaxValue)
            + Write(DayOfWeek.Sunday, false, false, true) + Write((DayOfWeek)(-3), false, false, true) + Write(BindingFlags.Public | BindingFlags.Static, false, false, true) + Write((BindingFlags)int.MinValue, false, false, true)
            + Write(true, false, false, false) + Write('\0', false, false, false) + Write('\ud800', false, false, false) + Write<string?>(null, false, false, false) + Write("text", false, false, false) + Write<int?>(null, true, true, false) + Write<int?>(-3, true, true, false);
        Assert.True(written > cultures.Length * 400, $"only {written} in {cultures.Length} cultures");

        // The tests run without the cultures of the machine. These differ in all that a culture can say about numbers, up to the ends of what .NET allows.
        static CultureInfo Unusual(int number)
        {
            var culture = (CultureInfo)CultureInfo.InvariantCulture.Clone();
            culture.NumberFormat = new NumberFormatInfo
            {
                NumberDecimalDigits = number % 2 == 0 ? 99 : 0, CurrencyDecimalDigits = number % 2 == 0 ? 0 : 99, PercentDecimalDigits = number % 3 == 0 ? 99 : 1,
                NumberGroupSizes = number % 3 == 0 ? [] : number % 3 == 1 ? [1] : [9, 2, 0], CurrencyGroupSizes = number % 4 == 0 ? [0] : [3, 2], PercentGroupSizes = [1 + number % 9],
                NumberDecimalSeparator = number % 2 == 0 ? "\u066b" : "and", NumberGroupSeparator = number % 2 == 0 ? "" : "\u00a0\u202f", CurrencyDecimalSeparator = "0", CurrencyGroupSeparator = "", PercentDecimalSeparator = "%", PercentGroupSeparator = "-",
                NegativeSign = number % 3 == 0 ? "" : number % 3 == 1 ? "\u200f-" : "minus", PositiveSign = number % 2 == 0 ? "" : "plus", CurrencySymbol = number % 2 == 0 ? "" : "Fr.", NaNSymbol = "", PercentSymbol = "", PerMilleSymbol = "",
                PositiveInfinitySymbol = "", NegativeInfinitySymbol = "",
                NumberNegativePattern = number % 5, CurrencyNegativePattern = number, CurrencyPositivePattern = number % 4, PercentNegativePattern = number % 12, PercentPositivePattern = number % 4,
            };
            return culture;
        }

        int Whole<T>(params T[] values) => values.Sum(v => Write(v, true, true, false));
        int Real<T>(params T[] values) => values.Sum(v => Write(v, true, false, false));

        int Write<T>(T value, bool isNumber, bool isWhole, bool isEnum)
        {
            int count = 0;
            foreach (string format in formats.Where(f => MethodTranslator.HasFormat(isNumber, isWhole, isEnum, f)))
            {
                foreach (CultureInfo culture in cultures)
                {
                    var text = new DefaultInterpolatedStringHandler(0, 2, culture);
                    text.AppendFormatted(value, format);
                    text.AppendFormatted(value, -1024, format);
                    Assert.NotNull(text.ToStringAndClear());
                    if (value is IFormattable own) Assert.NotNull(own.ToString(format, culture));
                    count++;
                }
            }
            return count;
        }
    }
}

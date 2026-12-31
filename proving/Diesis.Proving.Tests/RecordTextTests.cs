// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using Diesis.Cli;
using Xunit;

namespace Diesis.Proving.Tests;

internal sealed record ProposedReceipt(long Cents, string Currency, string? Note);

internal readonly record struct ProposedTag(string? Text, byte Kind);

internal static class ProposedReceipts
{
    public static bool SameTexts(string? a, string? b) => EqualityComparer<string>.Default.Equals(a, b);
    public static bool SameTag(ProposedTag a, ProposedTag b) => a.Equals(b);
    public static bool Same(ProposedReceipt a, ProposedReceipt b) => a == b;
    public static bool SameWrittenOut(ProposedReceipt a, ProposedReceipt b) => a.Cents == b.Cents && a.Currency == b.Currency && a.Note == b.Note;
    public static bool SameButForTheNote(ProposedReceipt a, ProposedReceipt b) => a.Cents == b.Cents && a.Currency == b.Currency;
    public static bool SameWhenNoted(ProposedReceipt a, ProposedReceipt b) => a.Cents == b.Cents && a.Currency == b.Currency && a.Note is not null && a.Note == b.Note;
}

/// <summary>A record with a text compares it letter by letter, and two texts that are missing are equal.</summary>
public class RecordTextTests
{
    private static readonly CodeModels All = CompiledCodeTests.ModelsOf(typeof(ProposedReceipts).Assembly.Location, typeof(ProposedReceipts).FullName!);

    /// <summary>Some of these are one text for a language and not for a program: é has two spellings, and nobody sees a soft hyphen.</summary>
    private static readonly string?[] Some = [null, "", "a", "A", "a\0", "a\u00AD", "\u00E9", "e\u0301", "ss", "\u00DF", "\uD800", "\uDC00", "\uD800\uDC00", "\uFFFD"];

    [Fact]
    public void Two_texts_are_equal_when_all_their_letters_are()
    {
        foreach (string? a in Some)
            foreach (string? b in Some)
            {
                // Two objects, so that nobody can answer from the reference alone.
                string? other = b is null ? null : new string([.. b]);
                Assert.Equal(a == b, Agreed(nameof(ProposedReceipts.SameTexts), a, other));
                Assert.Equal(a == b, Agreed(nameof(ProposedReceipts.Same), new ProposedReceipt(1, "x", a), new ProposedReceipt(1, "x", other)));
                Assert.Equal(a == b, Agreed(nameof(ProposedReceipts.SameTag), new ProposedTag(a, 1), new ProposedTag(other, 1)));
                if (a is not null && b is not null) Assert.Equal(a == b, Agreed(nameof(ProposedReceipts.Same), new ProposedReceipt(1, a, null), new ProposedReceipt(1, other!, null)));
            }
    }

    /// <summary>What the model and the compiled method both give.</summary>
    private static bool Agreed(string method, params object?[] input)
    {
        MethodModel model = All.Methods.Single(m => m.Model.Method.Name == method).Model;
        object result = typeof(ProposedReceipts).GetMethod(method)!.Invoke(null, input)!;
        var values = new ModelValues();
        ModelValue[] given = [.. model.Parameters.Zip(input, (p, v) => CompiledCodeSupport.ValueOf(values, p.Type, v))];
        Assert.True(new ModelRunner(All).Agrees(model, given, CompiledCodeSupport.ValueOf(values, model.Result, result), null, out string ends), $"{method}({string.Join(", ", input)}): the model {ends}, the method gives {result}");
        return (bool)result;
    }

    [Theory]
    [InlineData(nameof(ProposedReceipts.SameWrittenOut), true)]
    [InlineData(nameof(ProposedReceipts.SameButForTheNote), false)]
    [InlineData(nameof(ProposedReceipts.SameWhenNoted), false)]
    public void What_an_equality_with_texts_asks_is_proved_and_what_it_does_not_is_refuted(string other, bool isTrue)
    {
        string type = typeof(ProposedReceipts).FullName!;
        (int exit, string text) = ProposeTests.Propose($"{type}.{nameof(ProposedReceipts.Same)}", $"{type}.{other}", "--claim", "same");
        Assert.True(exit == (isTrue ? CheckExport.ExitAccepted : CheckExport.ExitRejected), text);
        if (!isTrue) Assert.Contains($"NO: {nameof(ProposedReceipts)}.{nameof(ProposedReceipts.Same)}(", text, StringComparison.Ordinal);
    }
}

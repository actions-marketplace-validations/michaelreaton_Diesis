// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using Diesis.Cli;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>An object that nothing can change.</summary>
internal sealed class Sticker(int size)
{
    public int Size { get; } = size;
}

/// <summary>Has fields that may be null.</summary>
internal sealed class Bottle
{
    public Sticker? Label { get; set; }
    public int[]? Drops { get; set; }

    public int Width() => Label?.Size ?? 0;
    public int First() => Drops is { Length: > 0 } ? Drops[0] : -1;
    public static Sticker? LabelOf(int size) => size < 0 ? null : new Sticker(size);
    public static int WidthOf(Sticker? label) => label?.Size ?? 0;
    public static void Empty(int[]? drops) { if (drops is { Length: > 0 }) drops[0] = 0; }
}

/// <summary>Has dictionaries that may be null.</summary>
internal sealed class Cellar
{
    public Dictionary<int, int>? Prices { get; set; }
    public Dictionary<int, int[]>? Racks { get; set; }
    public int Rows { get; set; }

    public int Size() => Rows;
    public int RowsWithoutPrices() => Prices is null ? Rows : -1;
    public static void Add(Cellar to, Cellar from) => to.Rows += from.Rows;
    public static int Rename(Cellar cellar, int[] by) { if (by.Length > 0) by[0] = 1; return cellar.Rows; }
}

/// <summary>Conditions about fields and results that may be null. They are read in their compiled form.</summary>
internal static class ProposedNulls
{
    public static bool WithoutALabelTheWidthIsZero(Bottle bottle) => bottle.Label != null || bottle.Width() == 0;

    public static bool OnlyWhatIsNegativeHasNoLabel(int size) => (Bottle.LabelOf(size) is null) == (size < 0);

    public static bool TheLabelHasTheSize(int size) => size < 0 || Bottle.LabelOf(size)!.Size == size;

    public static bool NoLabelHasNoWidth(Sticker? label) => label is not null || Bottle.WidthOf(label) == 0;

    public static bool TheWidthIsThatOfTheLabel(Sticker? label) => label is null || Bottle.WidthOf(label) == label.Size;

    public static bool NothingIsLeftInFront(int size)
    {
        int[]? drops = size is > 0 and < 4 ? new int[size] : null;
        if (drops is not null) drops[0] = size;
        Bottle.Empty(drops);
        return drops is null || drops[0] == 0;
    }

    /// <summary>An old test that leaves null out.</summary>
    public static void OldWidthOfALabel(Sticker? label)
    {
        if (label is null) return;
        Assert.Equal(label.Size, Bottle.WidthOf(label));
    }

    /// <summary>One that nobody has called with null yet.</summary>
    public static void OldWidthOfAnyLabel(Sticker? label) => Assert.Equal(label!.Size, Bottle.WidthOf(label));

    /// <summary>Wrong only for null.</summary>
    public static bool TheLabelIsGiven(Sticker? label) => label is not null;

    /// <summary>Wrong only for null: its use throws.</summary>
    public static bool TheWidthNeedsNoTest(Sticker? label) => Bottle.WidthOf(label) == label!.Size;

    /// <summary>Wrong for what is there.</summary>
    public static bool NoLabelIsWide(Sticker? label) => Bottle.WidthOf(label) < 1000;

    /// <summary>Wrong: a label can have the size zero.</summary>
    public static bool WithALabelTheWidthIsNotZero(Bottle bottle) => bottle.Label is null || bottle.Width() != 0;

    /// <summary>Wrong: there can be no label at all.</summary>
    public static bool ThereIsAlwaysALabel(Bottle bottle) => bottle.Label is not null;

    /// <summary>Wrong for a negative size: the label is null, and its use throws.</summary>
    public static bool EveryLabelHasItsSize(int size) => Bottle.LabelOf(size)!.Size == size;

    /// <summary>Wrong: the array can be there and have nothing in it.</summary>
    public static bool WithAnArrayThereIsAFirstDrop(Bottle bottle) => bottle.Drops is null || bottle.Drops[0] == bottle.First();
}

/// <summary>Fields and results that may be null: <c>--propose</c> looks at both cases.</summary>
public class NullTests
{
    [Theory]
    [InlineData(nameof(ProposedNulls.WithoutALabelTheWidthIsZero))]
    [InlineData(nameof(ProposedNulls.OnlyWhatIsNegativeHasNoLabel))]
    [InlineData(nameof(ProposedNulls.TheLabelHasTheSize))]
    [InlineData(nameof(ProposedNulls.NoLabelHasNoWidth))]
    [InlineData(nameof(ProposedNulls.TheWidthIsThatOfTheLabel))]
    [InlineData(nameof(ProposedNulls.NothingIsLeftInFront))]
    public void A_right_claim_about_null_is_proved(string name)
    {
        (int exit, string text) = ProposeTests.Propose($"{typeof(ProposedNulls).FullName}.{name}");
        Assert.True(exit == CheckExport.ExitAccepted, text);
        Assert.DoesNotContain("NO:", text, StringComparison.Ordinal);
    }

    [Fact]
    public void An_old_test_is_asked_with_null_as_well()
    {
        (int exit, string text) = ProposeTests.Propose($"{typeof(ProposedNulls).FullName}.{nameof(ProposedNulls.OldWidthOfALabel)}");
        Assert.True(exit == CheckExport.ExitAccepted, text);
        Assert.Contains("(label : Option Compiled.Diesis.Proving.Tests.Sticker)", text, StringComparison.Ordinal);
        (exit, text) = ProposeTests.Propose($"{typeof(ProposedNulls).FullName}.{nameof(ProposedNulls.OldWidthOfAnyLabel)}");
        Assert.True(exit == CheckExport.ExitRejected, text);
        Assert.Contains("label = null", text.Split("NO: ")[1], StringComparison.Ordinal);
    }

    /// <summary>The attribute says of a type without a question mark that callers may give null.</summary>
    [Theory]
    [InlineData("Allowed", "(values : Option (Array (BitVec 32)))")]
    [InlineData("AllowedAndUsed", "(stamp : Option Compiled.Diesis.Samples.Stamp)")]
    public void A_parameter_that_allows_null_may_be_null(string method, string expected)
    {
        foreach (bool optimized in (bool[])[true, false])
            Assert.Contains(expected, CompiledCodeTests.ModelsOf(CompiledCodeSupport.Samples(optimized), "Diesis.Samples.Errand." + method).Write(), StringComparison.Ordinal);
    }

    /// <summary>The dictionary is found behind the question whether there is one.</summary>
    [Fact]
    public void A_dictionary_that_may_be_null_has_a_model()
    {
        string here = typeof(Cellar).Assembly.Location, cellar = typeof(Cellar).FullName!;
        string text = CompiledCodeTests.ModelsOf(here, $"{cellar}.Size {cellar}.RowsWithoutPrices").Write();
        Assert.Contains("  Prices : Option (Array (BitVec 32 × BitVec 32))\n", text, StringComparison.Ordinal);
        Assert.Contains("  Racks : Option (Array (BitVec 32 × Array (BitVec 32)))\n", text, StringComparison.Ordinal);
        // Which array of a dictionary it may be, nobody can say, so a condition does not help.
        Assert.Equal("two references that may be to one place", Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsOf(here, cellar + ".Rename")).Construct);
        Assert.Equal("two references that may be to one place", Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsOf(here, cellar + ".Add")).Construct);
    }

    /// <summary>Who writes the statement by hand is told that null is among the arguments.</summary>
    [Fact]
    public void An_open_theorem_says_how_to_look_at_null_and_at_the_rest()
    {
        using CodeLibrary library = CodeLibrary.Beside(typeof(Bottle).Assembly.Location);
        CodeAssembly assembly = library.Open(typeof(Bottle).Assembly.Location);
        Assert.Contains("theorem Diesis.Proving.Tests.Bottle.WidthOf_is_right (label : Option Compiled.Diesis.Proving.Tests.Sticker) :", Start("WidthOf"), StringComparison.Ordinal);
        Assert.Contains("  -- `label` may be null, which is `none` here. `cases label` gives a goal for null and one for the rest. Without null: write `(some label)` in the call, and the type without `Option`.\n", Start("WidthOf"), StringComparison.Ordinal);
        Assert.DoesNotContain("may be null", Start("LabelOf"), StringComparison.Ordinal);

        string Start(string method)
        {
            CilMethod named = Assert.Single(CodeModels.Find(assembly, $"{typeof(Bottle).FullName}.{method}"));
            var models = new CodeModels();
            models.Add(named);
            return ProofStart.Write(models, [named]);
        }
    }

    [Theory]
    [InlineData(nameof(ProposedNulls.WithALabelTheWidthIsNotZero))]
    [InlineData(nameof(ProposedNulls.ThereIsAlwaysALabel))]
    [InlineData(nameof(ProposedNulls.EveryLabelHasItsSize))]
    [InlineData(nameof(ProposedNulls.WithAnArrayThereIsAFirstDrop))]
    [InlineData(nameof(ProposedNulls.TheLabelIsGiven))]
    [InlineData(nameof(ProposedNulls.TheWidthNeedsNoTest))]
    [InlineData(nameof(ProposedNulls.NoLabelIsWide))]
    public void A_wrong_claim_about_null_gets_an_example(string name)
    {
        (int exit, string text) = ProposeTests.Propose($"{typeof(ProposedNulls).FullName}.{name}");
        Assert.True(exit == CheckExport.ExitRejected, text);
        Assert.Contains($"NO: ProposedNulls.{name}(", text, StringComparison.Ordinal);
        // The example is written as C#, and not with a word of the search.
        Assert.DoesNotContain("Perhaps", text, StringComparison.Ordinal);
    }
}

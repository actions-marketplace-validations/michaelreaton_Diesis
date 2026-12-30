// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Linq;
using Diesis.Cli;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>Scores that keep the array that they are given.</summary>
internal sealed class Scores(int[] points)
{
    private readonly int[] _points = points;

    public int First => _points[0];

    public int Total() { int total = 0; foreach (int one in _points) total = unchecked(total + one); return total; }
}

/// <summary>Conditions about an array that two have. They are read in their compiled form.</summary>
internal static class ProposedScores
{
    public static bool ALaterWriteIsSeen(int first, int then)
    {
        int[] points = [first, 2];
        var scores = new Scores(points);
        points[0] = then;
        return scores.First == then && scores.Total() == unchecked(then + 2);
    }

    public static bool ALambdaSeesTheArray(int[] values) => values.Length == 0 || values.Count(v => v == values[0]) <= values.Length;

    /// <summary>Wrong for every two numbers that are not the same: the scores have no copy of the array.</summary>
    public static bool TheScoresStayAsTheyWere(int first, int then)
    {
        int[] points = [first, 2];
        var scores = new Scores(points);
        points[0] = then;
        return scores.First == first;
    }
}

public class KeptClaimsTests
{
    [Theory]
    [InlineData(nameof(ProposedScores.ALaterWriteIsSeen))]
    [InlineData(nameof(ProposedScores.ALambdaSeesTheArray))]
    public void There_is_no_example_against_a_right_claim_about_an_array_that_is_kept(string name)
    {
        (int exit, string text) = ProposeTests.Propose($"{typeof(ProposedScores).FullName}.{name}");
        Assert.DoesNotContain("NO:", text, StringComparison.Ordinal);
        Assert.NotEqual(CheckExport.ExitRejected, exit);
        Assert.DoesNotContain("No model", text, StringComparison.Ordinal);
    }

    [Fact]
    public void A_claim_that_takes_the_kept_array_for_a_copy_gets_an_example()
    {
        (int exit, string text) = ProposeTests.Propose($"{typeof(ProposedScores).FullName}.{nameof(ProposedScores.TheScoresStayAsTheyWere)}");
        Assert.Equal(CheckExport.ExitRejected, exit);
        Assert.Contains($"NO: ProposedScores.{nameof(ProposedScores.TheScoresStayAsTheyWere)}(", text, StringComparison.Ordinal);
    }
}

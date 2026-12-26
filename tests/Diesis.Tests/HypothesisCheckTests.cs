// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.IO;
using System.Linq;
using System.Text.Json;
using Diesis.Cli;
using Diesis.Cli.Project;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Theorems whose hypotheses contradict each other are named, and no others. The theorems are those of
/// <c>tests/fixtures/project/Cases/Contradiction.lean</c>.
/// </summary>
public sealed class HypothesisCheckTests : IDisposable
{
    private readonly CompiledFixture _fixture = new();

    public void Dispose() => _fixture.Dispose();

    [Fact]
    public void Contradictory_hypotheses_are_named_and_the_theorem_still_passes()
    {
        Answer answer = _fixture.Ask(["Cases.Contradiction"]);
        Assert.True(answer.ExitCode == CheckExport.ExitAccepted, answer.ToText(all: true));
        // Not among them: two refutations, a theorem that is there to be used with a contradiction, one with an
        // impossible case beside a possible one, and one whose conclusion has the contradiction.
        // For uses_carried the search has a wrong idea, and the kernel refuses it.
        Assert.Equal(
            ["straight: h no", "in_both_cases: h na nb", "never: h", "without_names: "],
            answer.SayNothing.Select(theorem => $"{theorem.Name}: {string.Join(' ', theorem.Hypotheses)}"));
        Assert.Equal(11, answer.Theorems.Count);
        Assert.EndsWith(" But 4 of them say nothing.", answer.Summary, StringComparison.Ordinal);
        Assert.Contains("straight", answer.Next, StringComparison.Ordinal);

        string text = answer.ToText(all: false);
        Assert.Contains("  Cases/Contradiction.lean:10  straight says nothing: its hypotheses h, no contradict each other (the kernel checked a proof of False from them)\n", text, StringComparison.Ordinal);
        Assert.Contains("  never says nothing: its hypothesis h can never hold (the kernel checked a proof of False from it)\n", text, StringComparison.Ordinal);
        Assert.Contains("  without_names says nothing: its hypotheses contradict each other (", text, StringComparison.Ordinal);
    }

    [Fact]
    public void The_JSON_names_them_too()
    {
        var written = new MemoryStream();
        _fixture.Ask(["Cases.Contradiction"]).WriteJson(written);
        JsonElement first = JsonElement.Parse(written.ToArray()).GetProperty("sayNothing")[0];
        Assert.Equal(("straight", "Cases/Contradiction.lean", 10), (first.GetProperty("name").GetString(), first.GetProperty("file").GetString(), first.GetProperty("line").GetInt32()));
        Assert.Equal(["h", "no"], first.GetProperty("hypotheses").EnumerateArray().Select(name => name.GetString()));
    }

    [Theory]
    [InlineData("Small")]
    [InlineData("Parts")]
    [InlineData("Cases.OtherCode")]
    public void Nothing_is_said_about_other_theorems(string module)
    {
        Answer answer = _fixture.Ask([module]);
        Assert.Empty(answer.SayNothing);
        Assert.DoesNotContain("nothing", answer.ToText(all: true), StringComparison.Ordinal);
    }

    /// <summary>The proof of False comes from an axiom, or from an unfinished proof, and says nothing about the hypotheses.</summary>
    [Fact]
    public void A_contradiction_from_an_axiom_is_not_one_of_the_hypotheses()
    {
        Answer answer = _fixture.Ask(["Cases.Oracle"]);
        Assert.Equal(CheckExport.ExitRefused, answer.ExitCode);
        Assert.Equal(["oracle"], answer.Findings.Select(finding => finding.Declaration));
        Assert.Empty(answer.SayNothing);
    }
}

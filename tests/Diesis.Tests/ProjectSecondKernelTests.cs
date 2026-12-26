// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.IO;
using System.Text;
using System.Text.Json;
using Diesis.Cli;
using Diesis.Cli.Project;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// In a project folder too a verdict on something small is that of two kernels. A contradiction is never
/// a PASS, and the answer says whether the second one was there.
/// </summary>
public sealed class ProjectSecondKernelTests : IDisposable
{
    private readonly CompiledFixture _fixture = new();

    public void Dispose()
    {
        ProjectHost.SecondReadsForTesting = null;
        _fixture.Dispose();
    }

    private static JsonElement Json(Answer answer)
    {
        var written = new MemoryStream();
        answer.WriteJson(written);
        return JsonElement.Parse(Encoding.UTF8.GetString(written.ToArray()));
    }

    // Gives the second kernel another text than the first one, so that no fault of either is needed for a contradiction.
    private static void SecondReads(Func<string, string> change) => ProjectHost.SecondReadsForTesting = export =>
    {
        using var reader = new StreamReader(export);
        return new MemoryStream(Encoding.UTF8.GetBytes(change(reader.ReadToEnd())));
    };

    private static string WithoutAProof(string export, string theorem)
    {
        ExportModel model = ExportModel.Parse(export);
        model.Break(theorem);
        return model.Write();
    }

    [Fact]
    public void A_PASS_of_both_says_two_kernels()
    {
        int asked = 0;
        SecondReads(text => { asked++; return text; });
        Answer answer = _fixture.Ask(CompiledFixture.Good);
        Assert.Equal((CheckExport.ExitAccepted, 1), (answer.ExitCode, asked));
        Assert.Contains(": two kernels checked them and all they rest on, ", answer.Summary, StringComparison.Ordinal);
        Assert.True(Json(answer).GetProperty("checkedTwice").GetBoolean());
        Assert.StartsWith("accepted too: ", Json(answer).GetProperty("secondOpinion").GetString(), StringComparison.Ordinal);
    }

    [Fact]
    public void Who_waits_sees_the_first_verdict_before_the_second_kernel_begins()
    {
        var waiting = new StringWriter();
        string? before = null;
        SecondReads(text => { before = waiting.ToString(); return text; });
        ProjectCheck.Run(LeanProject.Find(_fixture.Project, name => name == "LEAN_SYSROOT" ? _fixture.Lean : null)!,
            new ProjectRequest(CompiledFixture.Good, 1, null, TextWriter.Null) { Waiting = waiting });
        Assert.StartsWith("First kernel: accepted: every declaration was checked. A second one looks at it now, at most 10 s", before, StringComparison.Ordinal);
    }

    [Theory]
    [InlineData(0, null)]
    [InlineData(1e-9, "The second kernel was not asked, because a file of this size would take it longer than ")]
    public void A_PASS_of_one_says_one_kernel(double limit, string? why)
    {
        Answer answer = _fixture.Ask(CompiledFixture.Good, secondLimit: limit);
        Assert.Equal(CheckExport.ExitAccepted, answer.ExitCode);
        Assert.Contains(": one kernel checked them and all they rest on, ", answer.Summary, StringComparison.Ordinal);
        Assert.False(Json(answer).GetProperty("checkedTwice").GetBoolean());
        string? said = Json(answer).GetProperty("secondOpinion").GetString();
        if (why is null) Assert.Null(said);
        else Assert.Contains(why, said, StringComparison.Ordinal);
    }

    [Fact]
    public void What_the_second_one_rejects_does_not_pass()
    {
        SecondReads(text => WithoutAProof(text, "Point.swap_swap"));
        Answer answer = _fixture.Ask(CompiledFixture.Good);
        Assert.Equal((CheckExport.ExitDeclined, "DECLINED", false), (answer.ExitCode, answer.Word, answer.CheckedTwice));
        Assert.Contains("do not agree", answer.Summary, StringComparison.Ordinal);
        Finding finding = Assert.Single(answer.Findings);
        Assert.Equal((FindingKind.Declined, "Point.swap_swap", "Small/Numbers.lean"), (finding.Kind, finding.Declaration, finding.File));
        Assert.True(finding.Line > 0);
        Assert.Contains("the second rejects it", finding.Text, StringComparison.Ordinal);
        Assert.Contains("issues", answer.Next, StringComparison.Ordinal);
        Assert.False(File.Exists(LastAccepted.PathIn(_fixture.Project)));
    }

    [Fact]
    public void What_only_the_first_one_rejects_has_no_verdict()
    {
        string? good = null;
        SecondReads(text => good = text);
        _fixture.Ask(["Small.Numbers"]);
        SecondReads(_ => good!);
        _fixture.GiveOneProofToAnother("Small.Numbers", "huge", "big");
        Answer answer = _fixture.Ask(["Small.Numbers"]);
        Assert.Equal(CheckExport.ExitDeclined, answer.ExitCode);
        Assert.Contains("the second accepts it", Assert.Single(answer.Findings).Text, StringComparison.Ordinal);
    }

    [Fact]
    public void What_both_reject_is_rejected()
    {
        _fixture.GiveOneProofToAnother("Small.Numbers", "huge", "big");
        Answer answer = _fixture.Ask(["Small.Numbers"]);
        Assert.Equal((CheckExport.ExitRejected, true), (answer.ExitCode, answer.CheckedTwice));
        Assert.StartsWith("rejected too: ", answer.SecondOpinion, StringComparison.Ordinal);
    }
}

// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.IO;
using System.Text.Json;
using Diesis.Cli;
using Xunit;

namespace Diesis.Tests;

/// <summary>The command <c>diesis</c> without a file, run through the real entry point in a project folder.</summary>
public sealed class ProjectCommandTests : IDisposable
{
    private readonly CompiledFixture _fixture = new();
    private readonly string _before = Environment.CurrentDirectory;
    private readonly string? _leanBefore = Environment.GetEnvironmentVariable("LEAN_SYSROOT");

    public ProjectCommandTests()
    {
        Environment.CurrentDirectory = _fixture.Project;
        Environment.SetEnvironmentVariable("LEAN_SYSROOT", _fixture.Lean);
    }

    public void Dispose()
    {
        Environment.CurrentDirectory = _before;
        Environment.SetEnvironmentVariable("LEAN_SYSROOT", _leanBefore);
        _fixture.Dispose();
    }

    [Fact]
    public void Answers_in_one_line_when_all_is_well()
    {
        (int exit, string text, string errors) = Cli.Run("Small", "Parts");
        Assert.Equal((CheckExport.ExitAccepted, ""), (exit, errors));
        Assert.StartsWith("PASS  10 theorems", text, StringComparison.Ordinal);
        Assert.DoesNotContain("VERDICT", text, StringComparison.Ordinal);
    }

    [Fact]
    public void Finds_the_project_from_a_folder_inside_and_takes_a_file_name_from_there()
    {
        Environment.CurrentDirectory = Path.Combine(_fixture.Project, "Cases");
        Assert.Equal(CheckExport.ExitAccepted, Cli.Run("OneMeaning.lean").Exit);
        Assert.Equal(CheckExport.ExitRefused, Cli.Run("Unfinished.lean").Exit);
    }

    [Fact]
    public void Takes_the_whole_project_without_an_argument()
    {
        (int exit, string text, _) = Cli.Run();
        Assert.Equal(CheckExport.ExitRefused, exit);
        Assert.Contains("meaning is declared in", text, StringComparison.Ordinal);
    }

    [Fact]
    public void Writes_JSON_and_nothing_else_to_standard_output()
    {
        (int exit, string text, string errors) = Cli.Run("Cases.Assumed", "--json", "-");
        Assert.Equal((CheckExport.ExitRefused, ""), (exit, errors));
        JsonElement json = JsonElement.Parse(text);
        Assert.Equal("refused", json.GetProperty("verdict").GetString());
        Assert.Equal("shortcut", json.GetProperty("findings")[0].GetProperty("declaration").GetString());
    }

    [Fact]
    public void Writes_JSON_into_a_file_beside_the_answer()
    {
        string path = Path.Combine(_fixture.Folder("report"), "answer.json");
        (int exit, string text, _) = Cli.Run("Parts", "--json", path);
        Assert.Equal(CheckExport.ExitAccepted, exit);
        Assert.StartsWith("PASS", text, StringComparison.Ordinal);
        Assert.Equal(0, JsonElement.Parse(File.ReadAllBytes(path)).GetProperty("exitCode").GetInt32());
    }

    [Fact]
    public void Gives_no_verdict_when_the_JSON_cannot_be_written()
    {
        (int exit, string text, _) = Cli.Run("Parts", "--json", Path.Combine(_fixture.Project, "nowhere", "answer.json"));
        Assert.NotEqual(CheckExport.ExitAccepted, exit);
        Assert.DoesNotContain("PASS", text, StringComparison.Ordinal);
    }

    [Theory]
    [InlineData("off", "one kernel")]
    [InlineData("all", "two kernels")]
    public void Asks_a_second_kernel_as_told(string limit, string said)
    {
        Assert.Contains(said, Cli.Run("Parts", "--second", limit).Out, StringComparison.Ordinal);
        Assert.Contains(said, Cli.Run("--second", limit, "Parts").Out, StringComparison.Ordinal);
        Assert.Equal(limit == "all", Cli.Run("Parts", "--second", limit, "--verbose").Out.Contains("SECOND    accepted too", StringComparison.Ordinal));
    }

    [Fact]
    public void Shows_the_kernels_report_when_asked()
        => Assert.Contains("VERDICT", Cli.Run("Parts", "--verbose").Out, StringComparison.Ordinal);

    [Theory]
    [InlineData("--jobs")]
    [InlineData("Parts", "--jobs", "many")]
    [InlineData("Parts", "--memory-limit", "-1")]
    [InlineData("--json")]
    [InlineData("Parts", "--second")]
    [InlineData("Parts", "--second", "half")]
    [InlineData("Parts", "--unknown")]
    public void Refuses_what_it_does_not_understand(params string[] args)
        => Assert.Equal(CheckExport.ExitUsage, Cli.Run(args).Exit);

    [Fact]
    public void Says_how_to_call_it_outside_of_a_project()
    {
        Environment.CurrentDirectory = _fixture.Lean;
        (int exit, string text, string errors) = Cli.Run();
        Assert.Equal((CheckExport.ExitUsage, ""), (exit, text));
        Assert.Contains("no Lean project", errors, StringComparison.Ordinal);
        Assert.Contains("--check-export", errors, StringComparison.Ordinal);
    }
}

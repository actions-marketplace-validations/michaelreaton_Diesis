// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using Diesis.Cli;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary><c>diesis --changed-tests</c>: which classes of tests are left out, what is remembered, and when nothing may be left out. <c>dotnet test</c> itself is played here.</summary>
public sealed class ChangedTestsTests : IDisposable
{
    private const string Space = TestReachTests.Space;

    private const string List = """
        { "runtimeTarget": { "name": ".NETCoreApp,Version=v11.0" },
          "targets": { ".NETCoreApp,Version=v11.0": {
            "Tests/1.0.0": { "runtime": { "Tests.dll": {} } },
            "Diesis.Samples/1.0.0": { "runtime": { "Diesis.Samples.dll": {} } },
            "Package/3.0.0": { "runtime": { "lib/net11.0/Package.dll": {} } } } },
          "libraries": { "Tests/1.0.0": { "type": "project" }, "Diesis.Samples/1.0.0": { "type": "project" }, "Package/3.0.0": { "type": "package", "sha512": "a" } } }
        """;

    private readonly string _folder = Directory.CreateTempSubdirectory("diesis-changed-").FullName;
    private readonly List<IReadOnlyList<string>> _started = [];

    /// <summary>The classes that have tests here, with the seconds that each takes.</summary>
    private readonly Dictionary<string, int> _classes = new() { ["DirectTests"] = 40, ["NothingTests"] = 20, ["ClockTests"] = 10, ["Outer+InsideTests"] = 5 };

    private readonly HashSet<string> _failing = [];
    private string _runtimes = "Microsoft.NETCore.App 11.0.0";

    private string Tests => In("Tests.dll");

    public ChangedTestsTests()
    {
        Directory.CreateDirectory(In(""));
        File.Copy(TestReachTests.Tests, Tests);
        File.Copy(CompiledCodeSupport.Samples(true), In("Diesis.Samples.dll"));
        File.WriteAllText(In("Tests.deps.json"), List);
        File.WriteAllText(In("Package.dll"), "one");
    }

    public void Dispose() => Directory.Delete(_folder, recursive: true);

    private string In(string file) => Path.Combine(_folder, "out", file);

    private void Change(int number, int to) => File.WriteAllBytes(Tests, TestReachTests.Changed(File.ReadAllBytes(Tests), BitConverter.GetBytes(number), BitConverter.GetBytes(to)));

    /// <summary>What <c>dotnet test</c> does: it leaves out every test whose name has the text of the filter in it, in small or capital letters.</summary>
    private int Play(IReadOnlyList<string> arguments)
    {
        _started.Add(arguments);
        string filter = After("--filter") ?? "";
        string[] without = [.. filter.Split('&').Where(static f => f.StartsWith("FullyQualifiedName!~", StringComparison.Ordinal)).Select(static f => f["FullyQualifiedName!~".Length..])];
        KeyValuePair<string, int>[] ran = [.. _classes.Where(c => !without.Any(w => $"{Space}{c.Key}.Test".Contains(w, StringComparison.OrdinalIgnoreCase)))];
        if (ran.Length > 0)
            File.WriteAllText(Path.Combine(After("--results-directory")!, "results.trx"), $"""
                <TestRun xmlns="http://microsoft.com/schemas/VisualStudio/TeamTest/2010"><Results>
                {string.Concat(ran.Select(c => $"""<UnitTestResult testId="{c.Key}" duration="00:00:{c.Value:00}" outcome="{(_failing.Contains(c.Key) ? "Failed" : "Passed")}" />"""))}
                </Results><TestDefinitions>
                {string.Concat(ran.Select(static c => $"""<UnitTest id="{c.Key}"><TestMethod className="{Space}{c.Key}" name="Test" /></UnitTest>"""))}
                </TestDefinitions></TestRun>
                """);
        return ran.Any(c => _failing.Contains(c.Key)) ? 1 : 0;

        string? After(string name) => arguments.SkipWhile(a => a != name).Skip(1).FirstOrDefault();
    }

    private (int Exit, string Output, string Error) Run(bool all = false, string[]? also = null, params string[] arguments)
    {
        using StringWriter output = new() { NewLine = "\n" }, error = new() { NewLine = "\n" };
        int exit = new ChangedTestsCommand(output, error, Play, () => _runtimes).Run(Tests, Path.Combine(_folder, "kept"), also ?? [], all, arguments);
        return (exit, output.ToString(), error.ToString());
    }

    private string? LastFilter() => _started[^1].SkipWhile(static a => a != "--filter").Skip(1).FirstOrDefault();

    private void EveryTestRan(string because)
    {
        int before = _started.Count;
        (int exit, string output, _) = Run();
        Assert.Equal(CheckExport.ExitAccepted, exit);
        Assert.Equal(before + 1, _started.Count);
        Assert.Null(LastFilter());
        Assert.Contains($"Every test ran. {because}", output, StringComparison.Ordinal);
    }

    [Fact]
    public void What_cannot_have_changed_is_left_out_the_second_time()
    {
        EveryTestRan("Nothing is remembered from an earlier run.\n");
        (int exit, string output, string error) = Run();
        Assert.Equal((CheckExport.ExitAccepted, ""), (exit, error));
        Assert.Equal($"FullyQualifiedName!~{Space}DirectTests.&FullyQualifiedName!~{Space}NothingTests.&FullyQualifiedName!~{Space}Outer+InsideTests.", LastFilter());
        Assert.StartsWith("Left out 3 of 4 tests, in 3 of 4 classes. Their own times add up to 65.0 s from when they passed, and nothing that they can reach has changed since then.\n", output, StringComparison.Ordinal);
        Assert.Contains($"\n  clock: 1 class, 10.0 s, such as {Space}ClockTests in {Space}ClockTests.Now\n", output, StringComparison.Ordinal);
        // The third time is as the second: what was left out is still remembered.
        Assert.Equal(output, Run().Output);
    }

    [Fact]
    public void A_change_runs_the_classes_that_reach_it()
    {
        Run();
        Change(0x51A70001, 0x51A700FE);
        string output = Run().Output;
        Assert.Equal($"FullyQualifiedName!~{Space}NothingTests.&FullyQualifiedName!~{Space}Outer+InsideTests.", LastFilter());
        Assert.Contains($"\n1 class ran because of a change (40.0 s): {Space}DirectTests\n", output, StringComparison.Ordinal);
        Assert.DoesNotContain("DirectTests", Run().Output, StringComparison.Ordinal);
    }

    [Fact]
    public void A_person_can_say_what_the_results_do_not_depend_on()
    {
        Run();
        (int exit, string output, _) = Run(also: ["clock"]);
        // Nothing is left to run, and nothing is started.
        Assert.Equal((CheckExport.ExitAccepted, 1), (exit, _started.Count));
        Assert.Equal("Left out 4 of 4 tests, in 4 of 4 classes. Their own times add up to 75.0 s from when they passed, and nothing that they can reach has changed since then.\n", output);
        (exit, _, string error) = Run(also: ["reflection"]);
        Assert.Equal(CheckExport.ExitRefused, exit);
        Assert.StartsWith("Reflection cannot be left aside", error, StringComparison.Ordinal);
    }

    /// <summary>What failed is not remembered, so it runs until it passes, also when the change is taken back.</summary>
    [Fact]
    public void A_failure_is_not_remembered()
    {
        Run();
        Change(0x51A70001, 0x51A700FE);
        _failing.Add("DirectTests");
        for (int i = 0; i < 2; i++)
        {
            (int exit, string output, _) = Run();
            Assert.Equal(1, exit);
            Assert.StartsWith("Some tests failed, or the run did not end. Nothing is remembered of it.\nLeft out 2 of 4 tests, in 2 of 4 classes.", output, StringComparison.Ordinal);
            Assert.DoesNotContain("DirectTests", LastFilter()!, StringComparison.Ordinal);
        }
    }

    /// <summary>The control: with <c>--all</c>, a failure that would have stayed unseen is named.</summary>
    [Fact]
    public void All_shows_what_should_not_have_been_left_out()
    {
        Run();
        _failing.Add("NothingTests");
        Assert.Equal(CheckExport.ExitAccepted, Run().Exit);
        (int exit, string output, _) = Run(all: true);
        Assert.Equal(1, exit);
        Assert.Null(LastFilter());
        Assert.Contains($"These failed, although nothing that they can reach has changed since they passed: {Space}NothingTests. They depend on something else", output, StringComparison.Ordinal);
    }

    [Theory]
    [InlineData("a package")]
    [InlineData("a new file")]
    [InlineData("another version in the list")]
    public void A_change_beside_the_code_runs_every_test(string change)
    {
        Run();
        string name;
        switch (change)
        {
            case "a package":
                File.WriteAllText(In("Package.dll"), "two");
                name = "Package.dll";
                break;
            case "a new file":
                Directory.CreateDirectory(In("data"));
                File.WriteAllText(In("data/table.csv"), "1");
                name = "data/table.csv";
                break;
            default:
                File.WriteAllText(In("Tests.deps.json"), List.Replace("Package/3.0.0", "Package/3.0.1", StringComparison.Ordinal));
                name = "Tests.deps.json: Package/3.0.0, Tests.deps.json: Package/3.0.1";
                break;
        }
        EveryTestRan($"Beside the tests, this is not the same as in the last run: {name}\n");
    }

    /// <summary>They say nothing to a test: symbols, comments, and the version of the project's own file.</summary>
    [Fact]
    public void Files_for_people_and_debuggers_do_not_count()
    {
        Run();
        File.WriteAllText(In("Tests.pdb"), "1");
        File.WriteAllText(In("Package.xml"), "1");
        File.WriteAllText(In("Tests.deps.json"), List.Replace("Diesis.Samples/1.0.0", "Diesis.Samples/1.0.1", StringComparison.Ordinal));
        Assert.StartsWith("Left out 3 of 4 tests", Run().Output, StringComparison.Ordinal);
        // This one is no comment on code.
        File.WriteAllText(In("data.xml"), "1");
        EveryTestRan("Beside the tests, this is not the same as in the last run: data.xml\n");
    }

    [Fact]
    public void Another_version_of_dotnet_runs_every_test()
    {
        Run();
        _runtimes = "Microsoft.NETCore.App 11.0.1";
        EveryTestRan("The machine, .NET, Diesis or the arguments are not the same as in the last run.\n");
    }

    /// <summary>Other arguments can choose other tests, so they are remembered apart. A file among them counts with its content.</summary>
    [Fact]
    public void Each_set_of_arguments_is_remembered_apart()
    {
        string settings = Path.Combine(_folder, "tests.runsettings");
        File.WriteAllText(settings, "1");
        Assert.Contains("Nothing is remembered", Run(arguments: ["--settings", settings]).Output, StringComparison.Ordinal);
        Assert.Contains("Nothing is remembered", Run().Output, StringComparison.Ordinal);
        Assert.StartsWith("Left out 3", Run(arguments: ["--settings", settings]).Output, StringComparison.Ordinal);
        Assert.Equal(["test", Tests, "--settings", settings], _started[^1].Take(4));
        File.WriteAllText(settings, "2");
        Assert.Contains("Every test ran. The machine, .NET, Diesis or the arguments", Run(arguments: ["--settings", settings]).Output, StringComparison.Ordinal);
    }

    /// <summary>The same options as <c>dotnet test</c> takes them.</summary>
    [Theory]
    [InlineData("--settings={0}")]
    [InlineData("--settings:{0}")]
    [InlineData("-s:{0}")]
    [InlineData("-s{0}")]
    public void A_file_counts_with_its_content_however_it_is_given(string option)
    {
        string settings = Path.Combine(_folder, "tests.runsettings"), argument = string.Format(System.Globalization.CultureInfo.InvariantCulture, option, settings);
        File.WriteAllText(settings, "1");
        Run(arguments: [argument]);
        Assert.StartsWith("Left out 3", Run(arguments: [argument]).Output, StringComparison.Ordinal);
        File.WriteAllText(settings, "2");
        Assert.Contains("Every test ran. The machine, .NET, Diesis or the arguments", Run(arguments: [argument]).Output, StringComparison.Ordinal);
    }

    /// <summary><c>dotnet test</c> loads what has one of four names from such a folder. It is often the whole project, in which other files change all the time.</summary>
    [Fact]
    public void A_folder_counts_with_the_parts_of_the_test_platform_in_it()
    {
        string folder = Path.Combine(_folder, "adapters"), argument = "--test-adapter-path:" + folder;
        Directory.CreateDirectory(Path.Combine(folder, "inside"));
        File.WriteAllText(Path.Combine(folder, "inside", "Some.TestLogger.dll"), "1");
        Run(arguments: [argument]);
        File.WriteAllText(Path.Combine(folder, "inside", "Shop.dll"), "1");
        Assert.StartsWith("Left out 3", Run(arguments: [argument]).Output, StringComparison.Ordinal);
        File.WriteAllText(Path.Combine(folder, "inside", "Some.TestLogger.dll"), "2");
        Assert.Contains("Every test ran. The machine, .NET, Diesis or the arguments", Run(arguments: [argument]).Output, StringComparison.Ordinal);
    }

    [Fact]
    public void A_file_with_more_arguments_is_refused()
    {
        (int exit, _, string error) = Run(arguments: ["@more.rsp"]);
        Assert.Equal((CheckExport.ExitRefused, 0), (exit, _started.Count));
        Assert.Contains("@more.rsp would be a file with more arguments.", error, StringComparison.Ordinal);
    }

    [Fact]
    public void A_filter_of_the_caller_stays()
    {
        Run(arguments: ["--filter", "Speed!=Slow"]);
        Assert.Equal("Speed!=Slow", LastFilter());
        Run(arguments: ["--filter", "Speed!=Slow"]);
        Assert.StartsWith($"(Speed!=Slow)&FullyQualifiedName!~{Space}DirectTests.&", LastFilter(), StringComparison.Ordinal);
        Assert.Equal(CheckExport.ExitRefused, Run(arguments: ["--filter"]).Exit);
        Assert.Equal(CheckExport.ExitRefused, Run(arguments: ["--results-directory", "here"]).Exit);
    }

    /// <summary>The filter compares only parts of names, so a class whose name is in a text of the tests, such as an argument, is not left out.</summary>
    [Fact]
    public void A_name_that_is_in_a_text_of_the_tests_is_not_left_out()
    {
        Run();
        Run();
        Assert.Contains($"{Space}NothingTests.", LastFilter()!, StringComparison.Ordinal);
        // The sample has a text with this name, and a letter in the place of the dot behind it.
        File.WriteAllBytes(Tests, TestReachTests.Changed(File.ReadAllBytes(Tests), System.Text.Encoding.Unicode.GetBytes("NothingTestsX"), System.Text.Encoding.Unicode.GetBytes("NothingTests.")));
        Run();
        Assert.DoesNotContain("NothingTests", LastFilter()!, StringComparison.Ordinal);
        Assert.Contains($"{Space}DirectTests.", LastFilter()!, StringComparison.Ordinal);
    }

    [Fact]
    public void A_run_without_tests_is_refused()
    {
        _classes.Clear();
        (int exit, _, string error) = Run();
        Assert.Equal(CheckExport.ExitRefused, exit);
        Assert.StartsWith("No test has run, so nothing is remembered.", error, StringComparison.Ordinal);
        Assert.False(Directory.Exists(Path.Combine(_folder, "kept")));
    }

    /// <summary>A class that did not change and was not left out has to have results again. This is what shows that the filter does no more than it should.</summary>
    [Fact]
    public void Tests_that_go_missing_are_an_error()
    {
        Run();
        _classes.Remove("ClockTests");
        _classes["Metre"] = 1;
        (int exit, _, string error) = Run();
        Assert.Equal(CheckExport.ExitRefused, exit);
        Assert.StartsWith($"These did not run, although they should have: {Space}ClockTests.", error, StringComparison.Ordinal);
    }

    /// <summary>Without the list of the build nobody can say what belongs to the project, and with a damaged record nothing is remembered.</summary>
    [Fact]
    public void Missing_or_damaged_files()
    {
        Run();
        string record = Assert.Single(Directory.GetFiles(Path.Combine(_folder, "kept")));
        File.WriteAllText(record, File.ReadAllText(record)[..^20]);
        EveryTestRan("Nothing is remembered from an earlier run.\n");
        File.Delete(In("Tests.deps.json"));
        (int exit, _, string error) = Run();
        Assert.Equal(CheckExport.ExitRefused, exit);
        Assert.Contains("Tests.deps.json is missing.", error, StringComparison.Ordinal);
        File.WriteAllText(In("Tests.deps.json"), "{}");
        Assert.Equal(CheckExport.ExitRefused, Run().Exit);
        File.Delete(Tests);
        Assert.Equal(CheckExport.ExitRefused, Run().Exit);
    }
}

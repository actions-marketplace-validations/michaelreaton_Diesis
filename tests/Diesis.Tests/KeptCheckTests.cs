// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Text.Json.Nodes;
using System.Threading;
using Diesis.Cli;
using Diesis.Cli.Project;
using Diesis.Cli.Server;
using Diesis.Cli.Session;
using Diesis.Load.Compiled;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// A check of a project on top of what was checked before and is kept. It says what a check of everything says, and
/// nothing of what is kept is used once a file it came from is another one.
/// </summary>
public sealed class KeptCheckTests : IDisposable
{
    private readonly CompiledFixture _fixture = new();
    private readonly ProjectSession _session = new(jobs: 1, secondLimit: 0);

    // What the project takes from its package is more than it has itself. Otherwise nothing is gained by keeping it.
    public KeptCheckTests() => _fixture.MakePackage();

    public void Dispose()
    {
        ProjectCheck.InspectedForTesting = null;
        _fixture.Dispose();
    }

    private static Answer Check(CompiledFixture fixture, ProjectSession? kept, params string[] modules)
        => ProjectCheck.Run(LeanProject.Find(fixture.Project, name => name == "LEAN_SYSROOT" ? fixture.Lean : null)!,
            new ProjectRequest(modules, 1, null, TextWriter.Null) { SecondLimit = 0, Kept = kept });

    private Answer Kept(params string[] modules) => Check(_fixture, _session, modules);

    // The whole answer but for how much was checked for it, with what the next run is told of it.
    private string Told(ProjectSession? kept, string[] modules, out int declarations)
    {
        string record = LastAccepted.PathIn(_fixture.Project);
        if (File.Exists(record)) File.Delete(record);
        Answer answer = Check(_fixture, kept, modules);
        declarations = answer.Declarations;
        using var json = new MemoryStream();
        answer.WriteJson(json);
        JsonNode said = JsonNode.Parse(json.ToArray())!;
        Assert.True(said.AsObject().Remove("declarationsChecked"));
        string summary = answer.Summary;
        if (answer.ExitCode == CheckExport.ExitAccepted)
        {
            int count = summary.IndexOf(" on, ", StringComparison.Ordinal), axioms = summary.IndexOf("axioms", StringComparison.Ordinal);
            Assert.True(count > 0 && axioms > count, summary);
            summary = summary[..count] + summary[axioms..];
        }
        else if (answer.Findings.Count == 0) summary = "";
        said["summary"] = summary;
        string all = said.ToJsonString();
        if (!File.Exists(record)) return all;
        JsonNode next = JsonNode.Parse(File.ReadAllBytes(record))!;
        Assert.True(next.AsObject().Remove("when"));
        return all + "\n" + next.ToJsonString();
    }

    // ---- the same answer

    /// <summary>An inspection that fails at its end has written down everything. The one after the whole check begins with nothing.</summary>
    [Theory]
    [InlineData("Cases.OneMeaning")]
    [InlineData("Cases.Contradiction")]
    [InlineData("Cases.Assumed")]
    [InlineData("Cases.BorrowedName")]
    [InlineData("Cases.Oracle")]
    [InlineData("Cases.Unfinished")]
    [InlineData("Cases.NoTheorem")]
    public void Nothing_is_told_twice_when_an_inspection_on_what_is_kept_fails(string module)
    {
        string whole = Told(null, [module], out int all);
        Exception[] failures = [new BudgetExceededException("The table of terms is full."), new InsufficientMemoryException()];
        foreach (Exception failure in failures)
        {
            int inspected = 0;
            ProjectCheck.InspectedForTesting = () =>
            {
                if (++inspected == 1) throw failure;
            };
            Assert.Equal(whole, Told(_session, [module], out int declarations));
            Assert.Equal((2, all), (inspected, declarations));
        }
    }

    [Theory]
    [InlineData("Cases.OneMeaning", CheckExport.ExitAccepted)]
    [InlineData("Cases.OtherProof", CheckExport.ExitAccepted)]
    [InlineData("Cases.OtherCode", CheckExport.ExitAccepted)]
    [InlineData("Cases.Contradiction", CheckExport.ExitAccepted)]
    [InlineData("Cases.Assumed", CheckExport.ExitRefused)]
    [InlineData("Cases.BorrowedName", CheckExport.ExitRefused)]
    [InlineData("Cases.Oracle", CheckExport.ExitRefused)]
    [InlineData("Cases.Unfinished", CheckExport.ExitRefused)]
    [InlineData("Cases.NoTheorem", CheckExport.ExitRefused)]
    [InlineData("Cases.OneMeaning Cases.OtherProof Cases.OtherCode", CheckExport.ExitAccepted)]
    public void It_says_what_a_check_of_everything_says(string asked, int exit)
    {
        string[] modules = asked.Split(' ');
        Assert.Equal(exit, Check(_fixture, null, modules).ExitCode);
        string whole = Told(null, modules, out int all);
        for (int i = 0; i < 3; i++)
        {
            Assert.Equal(whole, Told(_session, modules, out int own));
            Assert.InRange(own, 1, all - 1);
        }
        Assert.Equal(1, _session.BasesMade);
    }

    [Fact]
    public void It_says_how_much_was_checked_now_and_how_much_was_kept()
    {
        Kept("Cases.OneMeaning");
        Assert.Contains($" declarations on top of {_session.Count} constants that it checked once and kept. No axioms.", Kept("Cases.OneMeaning").Summary, StringComparison.Ordinal);
        Assert.DoesNotContain("kept", Check(_fixture, null, "Cases.OneMeaning").Summary, StringComparison.Ordinal);
    }

    [Fact]
    public void Other_questions_between_change_nothing()
    {
        string[] asked = ["Cases.OneMeaning", "Cases.OtherMeaning", "Cases.Unfinished", "Cases.Contradiction", "Cases.OtherProof", "Cases.Assumed", "Cases.BorrowedName",
            "Cases.OneMeaning Cases.OtherMeaning", "Small.Logic Cases.OneMeaning", ""];
        Dictionary<string, string> whole = asked.ToDictionary(static one => one, one => Told(null, one.Split(' ', StringSplitOptions.RemoveEmptyEntries), out _));
        var random = new Random(7);
        for (int i = 0; i < 40; i++)
        {
            string one = asked[random.Next(asked.Length)];
            Assert.Equal(whole[one], Told(_session, one.Split(' ', StringSplitOptions.RemoveEmptyEntries), out _));
        }
    }

    // ---- the project's own files are read and checked at every call

    [Fact]
    public void A_proof_that_goes_wrong_is_rejected_and_the_good_one_passes_again()
    {
        string compiled = _fixture.Olean("Cases.Unfinished"), trace = _fixture.Trace("Cases.Unfinished");
        byte[] good = File.ReadAllBytes(compiled), record = File.ReadAllBytes(trace);
        string before = Told(_session, ["Cases.Unfinished"], out _);
        _fixture.GiveOneProofToAnother("Cases.Unfinished", "finished", "rests_on_step");
        Assert.Equal(CheckExport.ExitRejected, Kept("Cases.Unfinished").ExitCode);
        Assert.Equal(Told(null, ["Cases.Unfinished"], out _), Told(_session, ["Cases.Unfinished"], out _));
        File.WriteAllBytes(compiled, good);
        File.WriteAllBytes(trace, record);
        Assert.Equal(before, Told(_session, ["Cases.Unfinished"], out _));
        // Nothing of the package changed.
        Assert.Equal(1, _session.BasesMade);
    }

    [Fact]
    public void What_is_not_built_from_the_text_is_refused()
    {
        Assert.Equal(CheckExport.ExitAccepted, Kept("Cases.OneMeaning").ExitCode);
        CompiledFixture.Append(_fixture.Source("Cases.OneMeaning"), "\n-- more\n");
        Assert.Equal(CheckExport.ExitRefused, Kept("Cases.OneMeaning").ExitCode);
    }

    // ---- what is kept, by which key

    // One part of what a file is known by changes and the others stay. Each of them alone gives up what is kept.
    [Theory]
    [InlineData("written")]
    [InlineData("made")]
    [InlineData("record")]
    public void A_package_file_that_is_another_one_is_checked_again(string part)
    {
        string file = Path.Combine(_fixture.PackageCompiled, "Small", "Logic.olean");
        // Without Lake's record it is a file like Lean's own, and nothing else tells that it changed.
        string trace = Path.ChangeExtension(file, ".trace");
        if (part != "record") File.Delete(trace);
        for (int i = 0; i < 2; i++) Assert.Equal(CheckExport.ExitAccepted, Kept("Cases.OneMeaning").ExitCode);
        Assert.Equal(1, _session.BasesMade);
        FileInfo was = new(file);
        (DateTime made, DateTime written, long length) = (was.CreationTimeUtc, was.LastWriteTimeUtc, was.Length);
        switch (part)
        {
            case "written":
                File.SetLastWriteTimeUtc(file, written.AddSeconds(1));
                break;
            case "record":
                CompiledFixture.Append(trace, "\n");
                break;
            default:
                Thread.Sleep(20);
                File.WriteAllBytes(file + ".new", File.ReadAllBytes(file));
                File.SetLastWriteTimeUtc(file + ".new", written);
                File.Move(file + ".new", file, overwrite: true);
                break;
        }
        FileInfo now = new(file);
        Assert.Equal((true, part != "written"), (now.Length == length, now.LastWriteTimeUtc == written));
        // Not every system tells when a file was made. Under Linux it is said to be made when it was last changed.
        if (part == "made" && now.CreationTimeUtc == made) return;
        Assert.Equal(CheckExport.ExitAccepted, Kept("Cases.OneMeaning").ExitCode);
        Assert.Equal(2, _session.BasesMade);
    }

    // A file of another length is another module. Here nothing but the length tells it.
    [Fact]
    public void A_package_file_of_another_length_gives_up_what_is_kept()
    {
        string file = Path.Combine(_fixture.PackageCompiled, "Small", "Copy.olean");
        File.Copy(_fixture.Olean("Cases.Contradiction"), file);
        DateTime written = File.GetLastWriteTimeUtc(file);
        Assert.Equal(QuestionVerdict.Accepted, AskPackage("Small.Copy", "straight"));
        Assert.Equal(QuestionVerdict.Accepted, AskPackage("Small.Copy", "straight"));
        Assert.Equal(1, _session.BasesMade);
        File.WriteAllBytes(file, File.ReadAllBytes(_fixture.Olean("Cases.OneMeaning")));
        File.SetLastWriteTimeUtc(file, written);
        Assert.Equal(QuestionVerdict.Accepted, AskPackage("Small.Copy", "meaning_is_one"));
        Assert.Equal(2, _session.BasesMade);
    }

    private QuestionVerdict AskPackage(string module, string theorem)
    {
        using var library = new CompiledLibrary([_fixture.PackageCompiled]);
        var texts = new CompiledNameTexts(library.Names);
        library.Load(module);
        Assert.True(texts.TryFind(library, theorem, out _, out _, out int name));
        return _session.Ask(library, static _ => true, [name], new CheckCancellation()).Verdict;
    }

    // A module can be several files. The proofs are not in the first.
    [Fact]
    public void Each_file_of_a_module_counts()
    {
        Directory.CreateDirectory(Path.Combine(_fixture.PackageCompiled, "Parts"));
        foreach (string file in Directory.GetFiles(Path.Combine(_fixture.Compiled, "Parts"), "Base.*"))
            File.Move(file, Path.Combine(_fixture.PackageCompiled, "Parts", Path.GetFileName(file)));
        for (int i = 0; i < 2; i++) Assert.Contains(" checked once and kept", Kept("Parts.Uses").Summary, StringComparison.Ordinal);
        Assert.Equal(1, _session.BasesMade);
        string proofs = Path.Combine(_fixture.PackageCompiled, "Parts", "Base.olean.private");
        File.SetLastWriteTimeUtc(proofs, File.GetLastWriteTimeUtc(proofs).AddSeconds(1));
        Assert.Equal(CheckExport.ExitAccepted, Kept("Parts.Uses").ExitCode);
        Assert.Equal(2, _session.BasesMade);
    }

    // The same module from another folder, with the same length and the same times.
    [Fact]
    public void A_module_from_another_folder_is_checked_again()
    {
        Assert.Equal(CheckExport.ExitAccepted, Kept("Cases.OneMeaning").ExitCode);
        string packages = Path.Combine(_fixture.Project, ".lake", "packages");
        Directory.Move(Path.Combine(packages, "small"), Path.Combine(packages, "other"));
        File.WriteAllText(Path.Combine(_fixture.Project, "lake-manifest.json"), """{"packages":[{"type":"git","name":"other"}]}""");
        // Nothing of the base is used: all that the theorem rests on is checked with it.
        Answer answer = Kept("Cases.OneMeaning");
        Assert.Equal((CheckExport.ExitAccepted, Check(_fixture, null, "Cases.OneMeaning").Declarations), (answer.ExitCode, answer.Declarations));
    }

    [Fact]
    public void A_package_file_with_the_old_times_is_told_by_the_record()
    {
        Assert.Equal(CheckExport.ExitAccepted, Kept("Cases.OneMeaning").ExitCode);
        string file = Path.Combine(_fixture.PackageCompiled, "Small", "Logic.olean");
        DateTime written = File.GetLastWriteTimeUtc(file);
        _fixture.BreakInPackage("Small.Logic", "Eq.symm");
        File.SetLastWriteTimeUtc(file, written);
        Answer answer = Kept("Cases.OneMeaning");
        Assert.Equal(CheckExport.ExitRefused, answer.ExitCode);
        Assert.Contains("not the one Lake's record is about", Assert.Single(answer.Findings).Text, StringComparison.Ordinal);
    }

    // ---- when what is kept is of no use

    // The package has a module that the project's own does not import, with names that this one has too: for something else, or for the same.
    [Theory]
    [InlineData("Cases.OtherMeaning", "meaning_is_two", "Cases.OneMeaning", false)]
    [InlineData("Cases.Contradiction", "straight", "Cases.Contradiction", true)]
    [InlineData("Cases.OtherProof", "both", "Cases.OtherProof", true)]
    public void A_name_that_is_kept_does_not_stand_in_the_way(string packaged, string theorem, string asked, bool isSame)
    {
        string copy = Path.Combine(_fixture.PackageCompiled, "Small", "Copy.olean");
        File.Copy(_fixture.Olean(packaged), copy);
        string whole = Told(null, [asked], out _);
        Assert.Equal(QuestionVerdict.Accepted, AskPackage("Small.Copy", theorem));
        for (int i = 0; i < 2; i++) Assert.Equal(whole, Told(_session, [asked], out _));
        Assert.Equal(isSame, Kept(asked).Summary.Contains(" checked once and kept", StringComparison.Ordinal));
    }

    [Fact]
    public void What_is_wrong_in_a_package_is_said_as_by_a_check_of_everything()
    {
        File.Delete(Path.Combine(_fixture.PackageCompiled, "Small", "Logic.trace"));
        _fixture.BreakInPackage("Small.Logic", "Eq.symm");
        string whole = Told(null, ["Cases.Assumed", "Cases.OtherProof"], out _);
        Assert.Contains("\"verdict\":\"rejected\"", whole, StringComparison.Ordinal);
        for (int i = 0; i < 3; i++) Assert.Equal(whole, Told(_session, ["Cases.Assumed", "Cases.OtherProof"], out _));
    }

    [Fact]
    public void A_project_that_has_more_than_it_uses_is_checked_whole()
    {
        using var alone = new CompiledFixture();
        for (int i = 0; i < 2; i++)
        {
            Answer answer = Check(alone, _session, CompiledFixture.Good);
            Assert.Equal(CheckExport.ExitAccepted, answer.ExitCode);
            Assert.DoesNotContain("kept", answer.Summary, StringComparison.Ordinal);
        }
    }
}

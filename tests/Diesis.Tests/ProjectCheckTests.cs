// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Text;
using System.Text.Json;
using Diesis.Cli;
using Diesis.Cli.Project;
using Diesis.Load.Compiled;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// What <c>diesis</c> answers about a project. A PASS has to be earned: each way in which the
/// compiled modules can say something else than the source files is tried here, and has to be
/// refused or named.
/// </summary>
public sealed class ProjectCheckTests : IDisposable
{
    private readonly CompiledFixture _fixture = new();

    public void Dispose() => _fixture.Dispose();

    private Answer Good() => _fixture.Ask(CompiledFixture.Good);

    private static void AssertRefused(Answer answer, FindingKind kind, string file, string says, int line = 0)
    {
        Assert.Equal(CheckExport.ExitRefused, answer.ExitCode);
        Assert.StartsWith("REFUSED", answer.ToText(all: false), StringComparison.Ordinal);
        Finding finding = Assert.Single(answer.Findings, finding => finding.Kind == kind && finding.File == file && finding.Line == line);
        Assert.Contains(says, finding.Text, StringComparison.Ordinal);
        Assert.NotNull(answer.Next);
    }

    // ---- a PASS

    [Fact]
    public void Theorems_that_hold_pass_in_one_line()
    {
        Answer answer = Good();
        Assert.Equal(CheckExport.ExitAccepted, answer.ExitCode);
        Assert.Empty(answer.Findings);
        Assert.Null(answer.Next);
        Assert.StartsWith("PASS  10 theorems in 6 modules: two kernels checked them and all they rest on, ", answer.ToText(all: false), StringComparison.Ordinal);
        Assert.EndsWith(" No axioms.", answer.Summary, StringComparison.Ordinal);
        Assert.Contains(answer.Theorems, theorem => theorem is { Name: "Point.swap_swap", File: "Small/Numbers.lean", Line: 25, Axioms.Count: 0 });
        Assert.Contains(answer.Theorems, theorem => theorem is { Name: "secret", File: "Small/Numbers.lean" });
        Assert.Contains(answer.Theorems, theorem => theorem is { Name: "same_twice", File: "Parts/Uses.lean", Line: 6 });
        Assert.Equal(["Parts", "Parts.Base", "Parts.Uses", "Small", "Small.Logic", "Small.Numbers"], answer.Modules.Order(StringComparer.Ordinal));
    }

    [Fact]
    public void One_file_can_be_asked_for()
    {
        Answer answer = _fixture.Ask([_fixture.Source("Small.Logic")]);
        Assert.Equal(CheckExport.ExitAccepted, answer.ExitCode);
        Assert.Equal(["Small.Logic"], answer.Modules);
        Assert.Equal(["Eq.symm", "congrArg"], answer.Theorems.Select(theorem => theorem.Name));
    }

    [Fact]
    public void Only_a_text_that_is_the_compiled_one_passes_and_line_ends_do_not_matter()
    {
        string path = _fixture.Source("Small.Numbers");
        File.WriteAllText(path, File.ReadAllText(path).Replace("\n", "\r\n", StringComparison.Ordinal));
        Assert.Equal(CheckExport.ExitAccepted, Good().ExitCode);
    }

    // ---- compiled modules that are not what the source says

    [Fact]
    public void A_source_file_that_was_changed_after_the_build_is_refused()
    {
        CompiledFixture.Append(_fixture.Source("Small.Numbers"), "\ntheorem new : False := new\n");
        AssertRefused(Good(), FindingKind.SourceChanged, "Small/Numbers.lean", "changed after it was compiled");
    }

    [Fact]
    public void A_change_below_the_module_that_is_asked_for_is_refused()
    {
        CompiledFixture.Append(_fixture.Source("Small.Logic"), "\n-- new\n");
        AssertRefused(_fixture.Ask(["Cases.OneMeaning"]), FindingKind.SourceChanged, "Small/Logic.lean", "changed after it was compiled");
    }

    [Fact]
    public void A_module_compiled_against_an_older_import_is_refused()
    {
        // The import was compiled again and is in order for itself.
        _fixture.RewriteAsCompiled("Small.Logic", text => text + "\n-- compiled again\n");
        _fixture.RewriteAsBuilt("Small.Logic", ChangeNothingThatMatters);
        AssertRefused(Good(), FindingKind.ImportChanged, "Small/Numbers.lean", "compiled against an older Small.Logic");
    }

    [Fact]
    public void A_compiled_file_that_is_not_the_one_in_the_record_is_refused()
    {
        CompiledFixture.Damage(_fixture.Olean("Small.Numbers"), ChangeNothingThatMatters);
        AssertRefused(Good(), FindingKind.CompiledFile, ".lake/build/lib/lean/Small/Numbers.olean", "not the one Lake's record is about");
    }

    [Theory]
    [InlineData(".server")]
    [InlineData(".private")]
    public void A_missing_part_of_a_module_is_refused(string part)
    {
        File.Delete(_fixture.Olean("Parts.Uses") + part);
        AssertRefused(Good(), FindingKind.CompiledFile, ".lake/build/lib/lean/Parts/Uses.olean", $"Uses.olean{part} is missing");
    }

    [Fact]
    public void A_compiled_file_without_a_record_is_refused()
    {
        File.Delete(_fixture.Trace("Small.Numbers"));
        AssertRefused(Good(), FindingKind.CompiledFile, ".lake/build/lib/lean/Small/Numbers.olean", "without Lake's record");
    }

    [Theory]
    [InlineData("{")]
    [InlineData("{}")]
    [InlineData("""{"schemaVersion":"2031-01-01"}""")]
    [InlineData("""{"schemaVersion":"2025-09-10","outputs":{"o":["0123456789abcdef.olean"]}}""")]
    [InlineData("""{"schemaVersion":"2025-09-10","outputs":{"o":["short.olean"]},"inputs":[["/a/Small/Numbers.lean","0123456789abcdef"]]}""")]
    public void A_record_that_cannot_be_read_is_refused(string record)
    {
        File.WriteAllText(_fixture.Trace("Small.Numbers"), record);
        AssertRefused(Good(), FindingKind.CompiledFile, ".lake/build/lib/lean/Small/Numbers.trace", "cannot be read");
    }

    // ---- files and theorems that Lean left out

    [Fact]
    public void A_file_of_the_library_that_did_not_compile_is_refused()
    {
        foreach (string clash in new[] { "Cases.OtherMeaning", "Cases.Unfinished", "Cases.Assumed", "Cases.BorrowedName", "Cases.Oracle" }) RemoveWithSource(clash);
        Assert.Equal(CheckExport.ExitAccepted, _fixture.Ask([]).ExitCode);
        File.WriteAllText(_fixture.Source("Small.Extra"), "prelude\ntheorem extra : False := extra\n");
        AssertRefused(_fixture.Ask([]), FindingKind.NotCompiled, "Small/Extra.lean", "was not compiled");
    }

    [Fact]
    public void A_file_outside_of_the_libraries_is_named()
    {
        foreach (string clash in new[] { "Cases.OtherMeaning", "Cases.Unfinished", "Cases.Assumed", "Cases.BorrowedName", "Cases.Oracle" }) RemoveWithSource(clash);
        File.WriteAllText(Path.Combine(_fixture.Project, "Scratch.lean"), "theorem extra : False := extra\n");
        Answer answer = _fixture.Ask([]);
        Assert.Equal(CheckExport.ExitAccepted, answer.ExitCode);
        Assert.Contains(answer.Notes, note => note.Contains("not compiled", StringComparison.Ordinal) && note.Contains("Scratch.lean", StringComparison.Ordinal));
    }

    [Fact]
    public void A_module_whose_source_is_gone_is_named_and_refused_when_something_imports_it()
    {
        foreach (string clash in new[] { "Cases.OtherMeaning", "Cases.Unfinished", "Cases.Assumed", "Cases.BorrowedName", "Cases.Oracle" }) RemoveWithSource(clash);
        File.Delete(_fixture.Source("Cases.OneMeaning"));
        Answer answer = _fixture.Ask([]);
        Assert.Equal(CheckExport.ExitAccepted, answer.ExitCode);
        Assert.Contains(answer.Notes, note => note.Contains("Cases.OneMeaning", StringComparison.Ordinal) && note.Contains("the source file is gone", StringComparison.Ordinal));
        Assert.DoesNotContain(answer.Theorems, theorem => theorem.Name == "meaning_is_one");

        File.Delete(_fixture.Source("Small.Numbers"));
        AssertRefused(_fixture.Ask([]), FindingKind.CompiledFile, ".lake/build/lib/lean/Small/Numbers.olean", "its source file is gone");
    }

    [Fact]
    public void A_link_to_a_folder_above_is_not_followed()
    {
        if (OperatingSystem.IsWindows()) return;
        Directory.CreateSymbolicLink(Path.Combine(_fixture.Project, "Small", "up"), _fixture.Project);
        Directory.CreateSymbolicLink(Path.Combine(_fixture.Project, "Small", "again"), _fixture.Project);
        Assert.Contains("meaning is declared in", _fixture.Ask([]).ToText(all: true), StringComparison.Ordinal);
    }

    [Fact]
    public void An_import_that_is_not_there_is_refused()
    {
        _fixture.Remove("Small.Numbers");
        AssertRefused(_fixture.Ask(["Cases.OneMeaning"]), FindingKind.CompiledFile, ".lake/build/lib/lean/Small.olean", "the compiled module Small.Numbers is in none of the folders");
    }

    [Fact]
    public void A_theorem_that_Lean_left_out_of_a_module_is_refused()
    {
        // As after an error that something in the file kept from being reported.
        _fixture.RewriteAsCompiled("Small.Numbers", text => text + "\ntheorem lost : Eq (1 : Nat) 2 := Eq.refl 1\n");
        int line = File.ReadAllLines(_fixture.Source("Small.Numbers")).ToList().FindIndex(text => text.StartsWith("theorem lost", StringComparison.Ordinal)) + 1;
        AssertRefused(Good(), FindingKind.TheoremMissing, "Small/Numbers.lean", "theorem lost is in the text and not in the compiled module", line);
    }

    [Fact]
    public void A_theorem_with_the_name_of_another_one_elsewhere_in_the_file_is_refused()
    {
        _fixture.RewriteAsCompiled("Small.Numbers", text => text.Replace("theorem twice_two", "theorem big", StringComparison.Ordinal));
        AssertRefused(Good(), FindingKind.TheoremMissing, "Small/Numbers.lean", "theorem big is in the text", 28);
    }

    [Fact]
    public void What_only_may_state_a_theorem_is_named()
    {
        _fixture.RewriteAsCompiled("Cases.OneMeaning", text => text + "\n#check lemma maybe : Nat\n");
        Answer answer = _fixture.Ask(["Cases.OneMeaning"]);
        Assert.Equal(CheckExport.ExitAccepted, answer.ExitCode);
        Assert.Contains(answer.Notes, note => note.StartsWith("no lemma maybe was compiled at Cases/OneMeaning.lean:8", StringComparison.Ordinal));
    }

    [Fact]
    public void Nothing_to_prove_is_no_pass()
    {
        Answer answer = _fixture.Ask(["Cases.NoTheorem"]);
        Assert.Equal(CheckExport.ExitRefused, answer.ExitCode);
        Assert.Contains("there is no theorem", answer.Summary, StringComparison.Ordinal);
    }

    // ---- what is not proved

    [Fact]
    public void An_unfinished_proof_is_named_with_all_that_rests_on_it()
    {
        Answer answer = _fixture.Ask(["Cases.Unfinished"]);
        AssertRefused(answer, FindingKind.Sorry, "Cases/Unfinished.lean", "open_step is not finished: it uses `sorry`; one more theorem rests on it: rests_on_step", 7);
        AssertRefused(answer, FindingKind.Sorry, "Cases/Unfinished.lean", "open_point is not finished: it uses `sorry`", 9);
        Assert.Contains("Cases/Unfinished.lean:7", answer.Next, StringComparison.Ordinal);
        Assert.Equal(["finished"], answer.Theorems.Where(theorem => theorem.Axioms.Count == 0).Select(theorem => theorem.Name));
    }

    [Fact]
    public void What_most_theorems_rest_on_comes_first()
    {
        Finding a = new(FindingKind.Sorry, "a", "a", "A.lean", 3), b = new(FindingKind.Sorry, "b", "b", "A.lean", 9),
            c = new(FindingKind.Axiom, "c", "c", "B.lean", 1), d = new(FindingKind.Sorry, "d", "d", "C.lean", 2);
        var resting = new Dictionary<Finding, int> { [a] = 0, [b] = 2, [c] = 5, [d] = 2 };
        List<Finding> findings = [d, a, b, c];
        ProjectCheck.SortByUse(findings, resting);
        Assert.Equal([c, b, d, a], findings);
    }

    [Fact]
    public void An_axiom_is_named_with_what_rests_on_it()
    {
        Answer answer = _fixture.Ask(["Cases.Assumed"]);
        AssertRefused(answer, FindingKind.Axiom, "Cases/Assumed.lean", "shortcut is an axiom, assumed and not proved; this theorem rests on it: rests_on_shortcut", 4);
        Assert.Single(answer.Findings);
        Assert.Contains(answer.Notes, note => note.StartsWith("unused is an axiom", StringComparison.Ordinal));
    }

    [Fact]
    public void An_axiom_with_the_name_of_one_of_Leans_and_another_statement_is_refused()
        => AssertRefused(_fixture.Ask(["Cases.BorrowedName"]), FindingKind.Axiom, "Cases/BorrowedName.lean", "not the one Lean has under this name", 4);

    [Fact]
    public void What_runs_and_what_is_unsafe_is_named()
    {
        Answer answer = _fixture.Ask(["Cases.OtherCode"]);
        Assert.Equal(CheckExport.ExitAccepted, answer.ExitCode);
        Assert.Contains("unsafe, so the kernel does not look at it: outside", answer.Notes);
        Assert.Contains("theorems speak of the definition, and other code runs: stated (runs runs)", answer.Notes);
    }

    // ---- names that mean two things

    [Fact]
    public void A_name_with_two_meanings_is_refused()
    {
        Answer answer = _fixture.Ask(["Cases.OneMeaning", "Cases.OtherMeaning"]);
        AssertRefused(answer, FindingKind.NameClash, "Cases/OtherMeaning.lean", "meaning is declared in Cases.OneMeaning and in Cases.OtherMeaning");
        Assert.Equal(CheckExport.ExitAccepted, _fixture.Ask(["Cases.OneMeaning"]).ExitCode);
        Assert.Equal(CheckExport.ExitAccepted, _fixture.Ask(["Cases.OtherMeaning"]).ExitCode);
    }

    [Fact]
    public void A_name_with_two_meanings_that_no_theorem_speaks_of_is_named()
    {
        // As the `main` of two programs in one project.
        Answer answer = _fixture.Ask(["Cases.OtherCode", "Cases.NoTheorem"]);
        Assert.Equal(CheckExport.ExitAccepted, answer.ExitCode);
        Assert.Contains("declared in two modules with two meanings, so not looked at: program", answer.Notes);
    }

    [Fact]
    public void A_module_in_two_folders_is_refused()
    {
        string other = _fixture.Folder("other");
        Directory.CreateDirectory(Path.Combine(other, "Small"));
        File.Copy(_fixture.Olean("Small.Logic"), Path.Combine(other, "Small", "Logic.olean"));
        Answer answer = _fixture.Ask(CompiledFixture.Good, name => name == "LEAN_PATH" ? other : null);
        Assert.Equal(CheckExport.ExitRefused, answer.ExitCode);
        Assert.Contains("Small.Logic is also in", Assert.Single(answer.Findings).Text, StringComparison.Ordinal);
    }

    // ---- packages

    [Fact]
    public void A_package_beside_the_project_is_held_to_its_source_too()
    {
        string beside = MoveSmallTo(Path.Combine("..", "beside"), """{"type":"path","name":"beside","dir":"../beside"}""");
        Assert.Equal(CheckExport.ExitAccepted, _fixture.Ask(["Cases.OneMeaning"]).ExitCode);
        CompiledFixture.Append(Path.Combine(beside, "Small", "Logic.lean"), "\n-- new\n");
        Answer answer = _fixture.Ask(["Cases.OneMeaning"]);
        Assert.Equal((CheckExport.ExitRefused, FindingKind.SourceChanged), (answer.ExitCode, Assert.Single(answer.Findings).Kind));
    }

    [Fact]
    public void A_package_that_was_fetched_is_held_to_its_record()
    {
        string package = MoveSmallTo(Path.Combine(".lake", "packages", "fetched"), """{"type":"git","name":"fetched"}""");
        Assert.Equal(CheckExport.ExitAccepted, _fixture.Ask(["Cases.OneMeaning"]).ExitCode);
        CompiledFixture.Damage(Path.Combine(package, ".lake", "build", "lib", "lean", "Small", "Logic.olean"), ChangeNothingThatMatters);
        AssertRefused(_fixture.Ask(["Cases.OneMeaning"]), FindingKind.CompiledFile, ".lake/packages/fetched/.lake/build/lib/lean/Small/Logic.olean", "not the one Lake's record is about");
    }

    // ---- the Lean that compiled it

    [Fact]
    public void Another_version_of_Lean_is_declined_and_the_tool_for_it_is_named()
    {
        string other = CompiledFixture.Versions.Last(version => version is not ("4.35.0" or "4.36.0") && version != LeanProfile.Version);
        string unpacked = Path.Combine(_fixture.Folder("other"), "project");
        CompiledFixture.Unpack(other, unpacked);
        File.Copy(Path.Combine(unpacked, ".lake", "build", "lib", "lean", "Small", "Logic.olean"), Path.Combine(_fixture.Lean, "lib", "lean", "Init.olean"), overwrite: true);
        Answer answer = Good();
        Assert.Equal(CheckExport.ExitDeclined, answer.ExitCode);
        Assert.Contains(other, answer.Summary, StringComparison.Ordinal);
        Assert.Contains("dotnet tool update --global Diesis`", answer.Next, StringComparison.Ordinal);
    }

    [Fact]
    public void An_unknown_version_of_Lean_is_declined_by_name()
    {
        CompiledFixture.Damage(Path.Combine(_fixture.Lean, "lib", "lean", "Init.olean"), WithVersion("9.9.9"));
        Answer answer = Good();
        Assert.Equal(CheckExport.ExitDeclined, answer.ExitCode);
        Assert.Contains("there is no Diesis for Lean 9.9.9", answer.Next, StringComparison.Ordinal);
    }

    [Fact]
    public void A_module_from_another_version_of_Lean_is_refused()
    {
        _fixture.RewriteAsBuilt("Small.Logic", WithVersion("9.9.9"));
        Answer answer = _fixture.Ask(["Small"]);
        Assert.Equal(CheckExport.ExitRefused, answer.ExitCode);
        Assert.Contains("compiled by Lean 9.9.9", Assert.Single(answer.Findings).Text, StringComparison.Ordinal);
    }

    [Fact]
    public void Without_a_Lean_or_without_a_build_there_is_no_answer()
    {
        Answer noLean = _fixture.Ask(CompiledFixture.Good, name => name == "LEAN_SYSROOT" ? "" : null);
        Assert.Equal((CheckExport.ExitNoInput, "NO ANSWER"), (noLean.ExitCode, noLean.Word));
        Directory.Delete(Path.Combine(_fixture.Project, ".lake"), recursive: true);
        Answer noBuild = _fixture.Ask([]);
        Assert.Equal(CheckExport.ExitNoInput, noBuild.ExitCode);
        Assert.Contains("lake build", noBuild.Next, StringComparison.Ordinal);
    }

    [Theory]
    [InlineData("Small.Nothing")]
    [InlineData("Smal")]
    [InlineData("Nothing.lean")]
    public void A_module_that_is_not_there_is_no_input(string module)
        => Assert.Equal(CheckExport.ExitNoInput, _fixture.Ask([module]).ExitCode);

    // ---- the kernel's own verdict

    [Fact]
    public void A_proof_that_does_not_fit_is_rejected_with_its_name_place_and_reason()
    {
        _fixture.GiveOneProofToAnother("Small.Numbers", "huge", "big");
        Answer answer = _fixture.Ask(["Small.Numbers"]);
        Assert.True(answer.ExitCode == CheckExport.ExitRejected, answer.ToText(all: true));
        Finding finding = answer.Findings[0];
        Assert.Equal((FindingKind.Rejected, "Small/Numbers.lean"), (finding.Kind, finding.File));
        Assert.True(finding.Declaration is "huge" or "big", finding.Declaration);
        Assert.Equal($"{finding.Declaration}: The value of {finding.Declaration} does not have its declared type.", finding.Text);
        Assert.True(finding.Line > 0);
    }

    // ---- the text and the JSON

    [Fact]
    public void The_JSON_has_the_facts_of_the_text()
    {
        Answer answer = _fixture.Ask(["Cases.Unfinished"]);
        var written = new MemoryStream();
        answer.WriteJson(written);
        JsonElement json = JsonElement.Parse(written.ToArray());
        Assert.Equal(Answer.Schema, json.GetProperty("schema").GetString());
        Assert.Equal(3, json.GetProperty("exitCode").GetInt32());
        Assert.Equal(answer.Summary, json.GetProperty("summary").GetString());
        Assert.Equal(answer.Next, json.GetProperty("next").GetString());
        Assert.Equal(answer.Findings.Select(finding => (finding.Declaration, finding.File, finding.Line, finding.Text)),
            json.GetProperty("findings").EnumerateArray().Select(finding => (finding.GetProperty("declaration").GetString(),
                finding.GetProperty("file").GetString(), finding.GetProperty("line").GetInt32(), finding.GetProperty("text").GetString()!)));
        Assert.Equal("sorry", json.GetProperty("findings")[0].GetProperty("kind").GetString());
        Assert.Equal(["sorryAx"], json.GetProperty("theorems").EnumerateArray().First(theorem => theorem.GetProperty("name").GetString() == "rests_on_step")
            .GetProperty("axioms").EnumerateArray().Select(axiom => axiom.GetString()));
    }

    [Fact]
    public void A_long_answer_is_cut_and_says_how_to_get_the_rest()
    {
        var answer = new Answer
        {
            ExitCode = CheckExport.ExitRefused,
            Summary = new string('s', 1000),
            Findings = [.. Enumerable.Range(1, 30).Select(i => new Finding(FindingKind.Sorry, $"{new string('t', 1000)} number {i}", File: "A.lean", Line: i))],
            Notes = [.. Enumerable.Range(1, 30).Select(i => $"note {i}")],
        };
        string text = answer.ToText(all: false), all = answer.ToText(all: true);
        Assert.Contains("and 22 more (--all shows them)", text, StringComparison.Ordinal);
        Assert.Contains("and 22 more notes (--all shows them)", text, StringComparison.Ordinal);
        Assert.True(text.Length < 20 * (Answer.ShownCharacters + 50));
        Assert.Contains("number 30", all, StringComparison.Ordinal);
        Assert.Contains("note 30", all, StringComparison.Ordinal);
    }

    [Fact]
    public void Control_characters_in_a_name_do_not_reach_the_terminal()
        => Assert.DoesNotContain('\u001b', new Answer { ExitCode = 3, Summary = "\u001b[2K", Findings = [new Finding(FindingKind.Sorry, "\u001b[1A", File: "\u001b.lean")] }.ToText(all: true));

    // ---- helpers

    // A letter in a comment that Lean keeps with the module.
    private static void ChangeNothingThatMatters(byte[] bytes)
    {
        int at = Math.Max(bytes.AsSpan().IndexOf("Twice a number"u8), bytes.AsSpan().IndexOf("What the other files need"u8));
        bytes[at] = (byte)'X';
    }

    private static Action<byte[]> WithVersion(string version) => bytes =>
    {
        bytes.AsSpan(7, 33).Clear();
        Encoding.ASCII.GetBytes(version, bytes.AsSpan(7));
    };

    private void RemoveWithSource(string module)
    {
        _fixture.Remove(module);
        File.Delete(_fixture.Source(module));
    }

    // Moves the library Small, with its compiled modules, into a package that the project uses.
    private string MoveSmallTo(string folder, string inManifest)
    {
        string package = Path.GetFullPath(folder, _fixture.Project), compiled = Path.Combine(package, ".lake", "build", "lib", "lean");
        Directory.CreateDirectory(compiled);
        File.Copy(Path.Combine(_fixture.Project, "lakefile.toml"), Path.Combine(package, "lakefile.toml"));
        File.Move(_fixture.Source("Small"), Path.Combine(package, "Small.lean"));
        Directory.Move(Path.Combine(_fixture.Project, "Small"), Path.Combine(package, "Small"));
        foreach (string file in new[] { "Small.olean", "Small.trace" }) File.Move(Path.Combine(_fixture.Compiled, file), Path.Combine(compiled, file));
        Directory.Move(Path.Combine(_fixture.Compiled, "Small"), Path.Combine(compiled, "Small"));
        File.WriteAllText(Path.Combine(_fixture.Project, "lake-manifest.json"), $$"""{"packagesDir":".lake/packages","packages":[{{inManifest}}]}""");
        return package;
    }
}

// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Text.Json;
using System.Text.Json.Nodes;
using Diesis.Cli;
using Diesis.Cli.Compare;
using Diesis.Cli.Project;
using Diesis.Load;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// What an answer says about the last run that passed. The file kept for it can hold anything, so
/// it may add a sentence and never change a verdict.
/// </summary>
public sealed class LastAcceptedTests : IDisposable
{
    private static readonly string[] Changed = ["Point.swap_swap", "Point.swap", "Point", "twice"];
    private static readonly string[] SmallNames = ["P", "h", "k", "t", "Q", "d", "u"];

    private readonly CompiledFixture _fixture = new();

    public void Dispose() => _fixture.Dispose();

    private string Kept => LastAccepted.PathIn(_fixture.Project);

    private Answer Pass()
    {
        Answer answer = _fixture.Ask(CompiledFixture.Good);
        Assert.True(answer.ExitCode == CheckExport.ExitAccepted, answer.ToText(all: true));
        return answer;
    }

    private void Edit(Action<JsonObject, List<JsonNode?>> change)
    {
        JsonObject root = JsonNode.Parse(File.ReadAllText(Kept))!.AsObject();
        var declarations = root["declarations"]!.AsArray().Select(one => one?.DeepClone()).ToList();
        change(root, declarations);
        root["declarations"] = new JsonArray([.. declarations]);
        File.WriteAllText(Kept, root.ToJsonString());
    }

    private static JsonNode Named(List<JsonNode?> declarations, string name) => declarations.Single(one => one!["name"]!.GetValue<string>() == name)!;

    [Fact]
    public void The_first_run_and_a_run_without_a_change_add_nothing()
    {
        Answer first = Pass();
        Assert.Null(first.Since);
        Assert.DoesNotContain("since", first.ToText(all: true), StringComparison.Ordinal);
        Answer second = Pass();
        Assert.True(second.Since!.IsNothing);
        Assert.Equal(first.ToText(all: true), second.ToText(all: true));
        Assert.Equal([Kept], Directory.GetFiles(Path.GetDirectoryName(Kept)!));
    }

    [Fact]
    public void New_and_restated_theorems_are_named_with_the_definition_behind_them()
    {
        Pass();
        Edit((root, declarations) =>
        {
            root["when"] = "2026-01-02T03:04:05Z";
            foreach (string changed in Changed) Named(declarations, changed)["meaning"] = "00";
            declarations.Remove(Named(declarations, "twice_two"));
        });
        Answer answer = Pass();
        SinceLastAccepted since = answer.Since!;
        Assert.Equal(["twice_two"], since.New);
        Assert.Equal(["Point.swap_swap"], since.OtherMeaning);
        // Point.swap changed because Point did, and no changed theorem speaks of twice.
        Assert.Equal(["Point"], since.Because);
        Assert.Equal("  since the last PASS (2026-01-02 03:04 UTC): 1 theorem states something else: Point.swap_swap, because of a change in Point; new: twice_two",
            answer.ToText(all: false).Split('\n')[1]);
        Assert.True(Pass().Since!.IsNothing);
    }

    [Fact]
    public void A_theorem_that_is_gone_is_named_when_the_whole_project_is_asked_about()
    {
        foreach (string module in new[] { "Cases.OtherMeaning", "Cases.Unfinished", "Cases.Assumed", "Cases.BorrowedName", "Cases.Oracle" })
        {
            _fixture.Remove(module);
            File.Delete(_fixture.Source(module));
        }
        Assert.Equal(CheckExport.ExitAccepted, _fixture.Ask([]).ExitCode);
        Edit((_, declarations) =>
        {
            JsonNode gone = Named(declarations, "big").DeepClone();
            gone["name"] = "_private.Small.Numbers.0.lost";
            declarations.Add(gone);
        });
        Answer answer = _fixture.Ask([]);
        Assert.Equal(CheckExport.ExitAccepted, answer.ExitCode);
        Assert.Equal(["lost"], answer.Since!.Gone);
        Assert.Contains("no longer there: lost", answer.ToText(all: false), StringComparison.Ordinal);
    }

    [Fact]
    public void Asking_about_a_part_keeps_what_is_known_of_the_rest()
    {
        Pass();
        Assert.Equal(CheckExport.ExitAccepted, _fixture.Ask(["Small.Logic"]).ExitCode);
        Assert.True(Pass().Since!.IsNothing);
    }

    [Theory]
    [InlineData("Cases.Unfinished")]
    [InlineData("Cases.Assumed")]
    public void A_run_that_does_not_pass_keeps_nothing(string module)
    {
        Assert.Equal(CheckExport.ExitRefused, _fixture.Ask([module]).ExitCode);
        Assert.False(File.Exists(Kept));
        Pass();
        byte[] before = File.ReadAllBytes(Kept);
        Answer answer = _fixture.Ask([module]);
        Assert.Equal(CheckExport.ExitRefused, answer.ExitCode);
        Assert.NotEmpty(answer.Since!.New);
        Assert.Equal(before, File.ReadAllBytes(Kept));
    }

    [Theory]
    [InlineData("")]
    [InlineData("{")]
    [InlineData("[]")]
    [InlineData("{}")]
    [InlineData("""{"schema":"another"}""")]
    [InlineData("""{"schema":3}""")]
    [InlineData("""{"schema":"diesis-last-accepted-v1","when":"yesterday","lean":"4.37.1","declarations":[]}""")]
    [InlineData("""{"schema":"diesis-last-accepted-v1","when":"2026-01-02T03:04:05Z","lean":"4.37.1","declarations":[7]}""")]
    [InlineData("""{"schema":"diesis-last-accepted-v1","when":"2026-01-02T03:04:05Z","lean":"4.37.1","declarations":[{"name":null,"module":"a","theorem":true,"meaning":""}]}""")]
    public void A_file_that_cannot_be_understood_counts_as_none_and_is_replaced(string text)
    {
        Directory.CreateDirectory(Path.GetDirectoryName(Kept)!);
        File.WriteAllText(Kept, text);
        Assert.Null(Pass().Since);
        Assert.True(Pass().Since!.IsNothing);
    }

    [Fact]
    public void A_place_that_cannot_be_written_to_changes_nothing()
    {
        Directory.CreateDirectory(Kept);
        Assert.Null(Pass().Since);
        Assert.Null(Pass().Since);
        Assert.Empty(Directory.GetFiles(Path.GetDirectoryName(Kept)!));
    }

    [Fact]
    public void After_another_Lean_only_names_are_compared()
    {
        Pass();
        Edit((root, declarations) =>
        {
            root["lean"] = "4.1.0";
            foreach (JsonNode? one in declarations) one!["meaning"] = "00";
            declarations.Remove(Named(declarations, "twice_two"));
        });
        SinceLastAccepted since = Pass().Since!;
        Assert.Empty(since.OtherMeaning);
        Assert.Equal(["twice_two"], since.New);
    }

    /// <summary>The file says that all was accepted as it stands, and the kernel is asked all the same.</summary>
    [Fact]
    public void Nothing_is_believed_because_it_passed_before()
    {
        Pass();
        _fixture.GiveOneProofToAnother("Small.Numbers", "huge", "big");
        Assert.Equal(CheckExport.ExitRejected, _fixture.Ask(["Small.Numbers"]).ExitCode);
        Assert.Equal(CheckExport.ExitRefused, _fixture.Ask(["Cases.Unfinished"]).ExitCode);
    }

    [Fact]
    public void The_JSON_has_all_names()
    {
        Pass();
        Edit((_, declarations) => declarations.RemoveAll(one => one!["module"]!.GetValue<string>() == "Small.Numbers"));
        var written = new MemoryStream();
        Answer answer = Pass();
        answer.WriteJson(written);
        JsonElement since = JsonElement.Parse(written.ToArray()).GetProperty("sinceLastAccepted");
        Assert.Equal(answer.Since!.New, since.GetProperty("new").EnumerateArray().Select(name => name.GetString()));
        Assert.True(answer.Since.New.Count > Answer.ShownNames);
        Assert.Contains($" and {answer.Since.New.Count - Answer.ShownNames} more", answer.ToText(all: false), StringComparison.Ordinal);
        Assert.DoesNotContain(" more", answer.ToText(all: true), StringComparison.Ordinal);
    }

    /// <summary>The statement of <c>both</c> goes through two theorems, and one of these has another proof now.</summary>
    [Fact]
    public void A_theorem_that_is_proved_in_another_way_is_no_news()
    {
        Assert.Equal(CheckExport.ExitAccepted, _fixture.Ask(["Cases.OtherProof"]).ExitCode);
        _fixture.GiveOneProofToAnother("Cases.OtherProof", "one_way", "another_way");
        Answer answer = _fixture.Ask(["Cases.OtherProof"]);
        Assert.True(answer.ExitCode == CheckExport.ExitAccepted, answer.ToText(all: true));
        Assert.True(answer.Since!.IsNothing);
    }

    /// <summary>
    /// The statement is Q d for a definition d whose value names the theorem t. Another proof of t
    /// is no other meaning, and another value of d is one.
    /// </summary>
    [Fact]
    public void Another_proof_is_no_other_meaning()
    {
        Assert.Equal(Meaning(proof: 2, value: 4, withProofs: false), Meaning(proof: 3, value: 4, withProofs: false));
        Assert.NotEqual(Meaning(proof: 2, value: 4, withProofs: true), Meaning(proof: 3, value: 4, withProofs: true));
        Assert.NotEqual(Meaning(proof: 2, value: 4, withProofs: false), Meaning(proof: 2, value: 2, withProofs: false));
    }

    private Fingerprint Meaning(int proof, int value, bool withProofs)
    {
        string path = Path.Combine(_fixture.Folder("export"), "small.ndjson");
        File.WriteAllLines(path,
        [
            ProfileFixtures.Header,
            .. SmallNames.Select((name, i) => $$$"""{"in":{{{i + 1}}},"str":{"pre":0,"str":"{{{name}}}"}}"""),
            """{"ie":0,"sort":0}""",
            """{"ie":1,"const":{"name":1,"us":[]}}""",
            """{"ie":2,"const":{"name":2,"us":[]}}""",
            """{"ie":3,"const":{"name":3,"us":[]}}""",
            """{"ie":4,"const":{"name":4,"us":[]}}""",
            """{"ie":5,"forallE":{"binderInfo":"default","body":0,"name":0,"type":1}}""",
            """{"ie":6,"const":{"name":5,"us":[]}}""",
            """{"ie":7,"const":{"name":6,"us":[]}}""",
            """{"ie":8,"app":{"arg":7,"fn":6}}""",
            """{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}""",
            """{"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":1}}""",
            """{"axiom":{"isUnsafe":false,"levelParams":[],"name":3,"type":1}}""",
            $$$"""{"thm":{"all":[4],"levelParams":[],"name":4,"type":1,"value":{{{proof}}}}}""",
            """{"axiom":{"isUnsafe":false,"levelParams":[],"name":5,"type":5}}""",
            $$$"""{"def":{"all":[6],"hints":"abbrev","levelParams":[],"name":6,"safety":"safe","type":1,"value":{{{value}}}}}""",
            """{"axiom":{"isUnsafe":false,"levelParams":[],"name":7,"type":8}}""",
        ]);
        ExportFile file = ExportReader.ReadFile(path);
        return new StatementFingerprints(file, withProofs).Of(file.Names.FromParts("u"))!.Value;
    }
}

// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Text;
using System.Text.Json.Nodes;
using System.Threading;
using Diesis.Cli.Project;
using Diesis.Cli.Server;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// What <c>diesis mcp</c> answers about a compiled project. PASS is said of theorems with a complete proof
/// alone, and of the files as they are now, however many questions came before.
/// </summary>
public sealed class ProjectToolsTests : IDisposable
{
    private readonly CompiledFixture _fixture = new();
    private readonly ProjectTools _tools;

    public ProjectToolsTests()
        => _tools = new ProjectTools(_fixture.Project, name => name == "LEAN_SYSROOT" ? _fixture.Lean : null, jobs: 1, keptLimit: double.PositiveInfinity);

    public void Dispose()
    {
        ProjectHost.SecondReadsForTesting = null;
        _fixture.Dispose();
    }

    [Fact]
    public void The_second_kernel_is_asked_when_the_call_wants_it()
    {
        int asked = 0;
        ProjectHost.SecondReadsForTesting = export => { asked++; return export; };
        var tools = new ProjectTools(_fixture.Project, name => name == "LEAN_SYSROOT" ? _fixture.Lean : null, jobs: 1);
        ToolAnswer Call(string tool, params (string, string)[] arguments)
            => tools.All.Single(t => t.Name == tool).Call(arguments.ToDictionary(static a => a.Item1, static a => a.Item2), CancellationToken.None);

        Assert.StartsWith("PASS  ", Call("about", ("name", "Eq.symm")).Text, StringComparison.Ordinal);
        Assert.Equal(0, asked);
        string text = Call("check", ("module", "Small")).Text;
        Assert.Contains(": one kernel checked", text, StringComparison.Ordinal);
        Assert.EndsWith("\n  Second kernel: not asked, the argument 'second' does that.\n", text, StringComparison.Ordinal);
        Assert.Equal(0, asked);

        text = Call("check", ("module", "Small"), ("second", "all")).Text;
        Assert.Contains(": two kernels checked", text, StringComparison.Ordinal);
        Assert.DoesNotContain("Second kernel:", text, StringComparison.Ordinal);
        Assert.Equal(1, asked);

        ToolAnswer wrong = Call("check", ("second", "half"));
        Assert.True(wrong.IsError);
        Assert.StartsWith("NO ANSWER  'half' is no time", wrong.Text, StringComparison.Ordinal);
    }

    private string Ask(string tool, string argument, string value, bool isError = false)
    {
        ToolAnswer answer = _tools.All.Single(t => t.Name == tool).Call(new Dictionary<string, string> { [argument] = value }, CancellationToken.None);
        Assert.True(isError == answer.IsError, answer.Text);
        return answer.Text;
    }

    private string Try(string file = "Try.lean", bool isError = false) => Ask("try", "file", file, isError);

    private string About(string name, bool isError = false) => Ask("about", "name", name, isError);

    // A module of the project under another name, as if it had been compiled by itself from a file beside the lakefile.
    private void CompileAsTrial(string module, string name = "Try")
    {
        foreach (string part in (string[])["", ".server", ".private"])
        {
            string from = _fixture.Olean(module) + part, to = Path.Combine(_fixture.Project, name + ".olean" + part);
            if (File.Exists(from)) File.Copy(from, to, overwrite: true);
            else File.Delete(to);
        }
        string source = Path.Combine(_fixture.Project, name + ".lean");
        File.Copy(_fixture.Source(module), source, overwrite: true);
        File.SetLastWriteTimeUtc(source, File.GetLastWriteTimeUtc(source[..^4] + "olean").AddSeconds(-1));
    }

    // ---- try

    [Fact]
    public void A_proof_that_holds_passes_with_what_it_states()
    {
        CompileAsTrial("Cases.OneMeaning");
        foreach (string file in (string[])["Try.lean", "Try.olean", Path.Combine(_fixture.Project, "Try.lean")])
        {
            string text = Try(file);
            Assert.StartsWith("PASS  1 theorem in Try.lean: one kernel checked it and all it rests on. No axioms.\n", text, StringComparison.Ordinal);
            Assert.Contains("  Try.lean:6  meaning_is_one : meaning = 1\n", text, StringComparison.Ordinal);
        }
    }

    [Fact]
    public void What_is_not_proved_is_refused_and_comes_first()
    {
        CompileAsTrial("Cases.Unfinished");
        string text = Try();
        Assert.StartsWith("REFUSED  2 theorems of 3 in Try.lean are not proved.\n  Try.lean:7  open_step : 1 = 2  (rests on sorry)\n", text, StringComparison.Ordinal);
        Assert.True(text.IndexOf("rests_on_step", StringComparison.Ordinal) < text.IndexOf("finished", StringComparison.Ordinal), text);

        CompileAsTrial("Cases.Assumed");
        Assert.Contains("rests_on_shortcut : 2 = 1  (rests on the axiom shortcut)", Try(), StringComparison.Ordinal);
        Assert.Contains("Next: prove the first one without that axiom", Try(), StringComparison.Ordinal);
        // An axiom with the name of one of Lean's three is not one of them.
        CompileAsTrial("Cases.BorrowedName");
        Assert.Contains("rests_on_name : 1 = 2  (rests on the axiom propext)", Try(), StringComparison.Ordinal);
        CompileAsTrial("Cases.NoTheorem");
        Assert.StartsWith("REFUSED  There is no theorem in Try.lean.", Try(), StringComparison.Ordinal);
    }

    [Fact]
    public void A_wrong_proof_is_rejected()
    {
        _fixture.GiveOneProofToAnother("Small.Numbers", "huge", "big");
        CompileAsTrial("Small.Numbers");
        Assert.StartsWith("REJECTED  Try.lean: the kernel does not accept ", Try(), StringComparison.Ordinal);
        // The same below what is asked about.
        CompileAsTrial("Cases.OneMeaning");
        Assert.StartsWith("PASS", Try(), StringComparison.Ordinal);
        string text = About("huge");
        Assert.True(text.StartsWith("REJECTED", StringComparison.Ordinal) || About("big").StartsWith("REJECTED", StringComparison.Ordinal), text);
    }

    [Fact]
    public void A_file_that_was_changed_or_not_compiled_gets_no_PASS()
    {
        Assert.Contains("There is no file Try.lean.", Try(isError: true), StringComparison.Ordinal);
        CompileAsTrial("Cases.OneMeaning");
        Assert.StartsWith("PASS", Try(), StringComparison.Ordinal);

        string source = Path.Combine(_fixture.Project, "Try.lean");
        File.SetLastWriteTimeUtc(source, File.GetLastWriteTimeUtc(source).AddMinutes(1));
        foreach (string file in (string[])["Try.lean", "Try.olean"])
        {
            string changed = Try(file);
            Assert.StartsWith("REFUSED  Try.lean was changed after it was compiled.", changed, StringComparison.Ordinal);
            Assert.Contains("`lake env lean -o Try.olean Try.lean`", changed, StringComparison.Ordinal);
        }
        File.Delete(Path.Combine(_fixture.Project, "Try.olean"));
        Assert.Contains("Next: run `lake env lean -o Try.olean Try.lean`", Try(isError: true), StringComparison.Ordinal);
    }

    [Theory]
    [InlineData("../elsewhere/Try.olean")]
    [InlineData("/etc/passwd")]
    [InlineData("lakefile.toml")]
    public void Nothing_else_is_read(string file) => Assert.StartsWith("NO ANSWER", Try(file, isError: true), StringComparison.Ordinal);

    [Fact]
    public void Damaged_files_get_no_verdict_on_a_proof()
    {
        CompileAsTrial("Cases.OneMeaning");
        string compiled = Path.Combine(_fixture.Project, "Try.olean");
        byte[] good = File.ReadAllBytes(compiled);
        var random = new Random(3);
        for (int i = 0; i < 60; i++)
        {
            byte[] bytes = [.. good];
            bytes[random.Next(bytes.Length)] ^= (byte)(1 << random.Next(8));
            File.WriteAllBytes(compiled, i % 10 == 0 ? bytes[..random.Next(bytes.Length)] : bytes);
            string text = Try();
            // A change where the proof is not touched is seen in what the answer states, or is none.
            if (text.StartsWith("PASS", StringComparison.Ordinal)) Assert.Contains(" meaning_is_one : meaning = 1\n", text, StringComparison.Ordinal);
        }
        File.WriteAllBytes(compiled, good);
        Assert.StartsWith("PASS", Try(), StringComparison.Ordinal);
    }

    // ---- the base

    [Fact]
    public void What_is_imported_is_checked_once()
    {
        _fixture.MakePackage();
        CompileAsTrial("Cases.OneMeaning");
        Assert.StartsWith("PASS", Try(), StringComparison.Ordinal);
        int count = _tools.Session.Count;
        Assert.True(count > 5, $"{count} constants");
        for (int i = 0; i < 5; i++) Assert.StartsWith("PASS", Try(), StringComparison.Ordinal);
        Assert.Equal(1, _tools.Session.BasesMade);
    }

    [Fact]
    public void What_is_kept_is_checked_by_both_kernels()
    {
        _fixture.MakePackage();
        CompileAsTrial("Cases.OneMeaning");
        int asked = 0;
        string broken = "";
        // The second kernel is given another text, so that no fault of either is needed for a contradiction.
        ProjectHost.SecondReadsForTesting = export =>
        {
            asked++;
            if (broken.Length == 0) return export;
            using var reader = new StreamReader(export);
            ExportModel model = ExportModel.Parse(reader.ReadToEnd());
            model.Break(broken);
            return new MemoryStream(Encoding.UTF8.GetBytes(model.Write()));
        };
        Assert.StartsWith("PASS", Try(), StringComparison.Ordinal);
        Assert.True(asked > 0);

        broken = "Point.swap_swap";
        string text = About("Point.swap_swap");
        // The first answer may still come from the question itself. Once it is kept, both have to agree.
        for (int i = 0; i < 40 && text.StartsWith("PASS", StringComparison.Ordinal); i++) text = About("Point.swap_swap");
        Assert.StartsWith("DECLINED", text, StringComparison.Ordinal);
        Assert.Contains("the two kernels of Diesis do not agree", text, StringComparison.Ordinal);
        Assert.Contains("Point.swap_swap", text, StringComparison.Ordinal);
        // A check does not pass over it either. This module uses the theorem.
        broken = "Eq.symm";
        text = Ask("check", "module", "Cases.Assumed");
        Assert.StartsWith("DECLINED", text, StringComparison.Ordinal);
        Assert.Contains("the two kernels of Diesis do not agree", text, StringComparison.Ordinal);
    }

    [Fact]
    public void A_check_with_the_second_kernel_uses_nothing_that_is_kept()
    {
        _fixture.MakePackage();
        var tools = new ProjectTools(_fixture.Project, name => name == "LEAN_SYSROOT" ? _fixture.Lean : null, jobs: 1);
        string Check(string? second)
        {
            var arguments = new Dictionary<string, string> { ["module"] = "Cases.OneMeaning" };
            if (second is not null) arguments.Add("second", second);
            return tools.All.Single(static t => t.Name == "check").Call(arguments, CancellationToken.None).Text;
        }
        var read = new List<string>();
        ProjectHost.SecondReadsForTesting = export =>
        {
            using var reader = new StreamReader(export);
            read.Add(reader.ReadToEnd());
            return new MemoryStream(Encoding.UTF8.GetBytes(read[^1]));
        };
        for (int i = 0; i < 2; i++) Assert.Contains(" checked once and kept", Check(null), StringComparison.Ordinal);
        Assert.Empty(read);
        string text = Check("all");
        Assert.StartsWith("PASS  1 theorem in Cases.OneMeaning: two kernels checked it", text, StringComparison.Ordinal);
        Assert.DoesNotContain("kept", text, StringComparison.Ordinal);
        // Both read all that the theorem rests on, and not only what is new to the server.
        Assert.Contains("\"OfNat\"", Assert.Single(read), StringComparison.Ordinal);
        Assert.DoesNotContain("kept", Check("off"), StringComparison.Ordinal);
        Assert.Contains(" checked once and kept", Check(null), StringComparison.Ordinal);
        Assert.Equal(1, tools.Session.BasesMade);
    }

    [Fact]
    public void The_base_grows_with_what_is_asked()
    {
        _fixture.MakePackage();
        CompileAsTrial("Cases.OneMeaning");
        Try();
        Assert.StartsWith("PASS", About("Point.swap_swap"), StringComparison.Ordinal);
        Assert.StartsWith("PASS", About("uses_secret"), StringComparison.Ordinal);
        for (int i = 0; i < 40; i++) Assert.StartsWith("PASS", About(i % 2 == 0 ? "Point.swap_swap" : "uses_secret"), StringComparison.Ordinal);
        int made = _tools.Session.BasesMade;
        Assert.InRange(made, 2, 4);
        // Now it has everything that was asked for.
        for (int i = 0; i < 40; i++) About(i % 2 == 0 ? "Point.swap_swap" : "uses_secret");
        Try();
        Assert.Equal(made, _tools.Session.BasesMade);
    }

    [Fact]
    public void A_package_that_was_built_again_is_checked_again()
    {
        _fixture.MakePackage();
        string numbers = Path.Combine(_fixture.PackageCompiled, "Small", "Numbers.olean");
        byte[] good = File.ReadAllBytes(numbers);
        Assert.StartsWith("PASS", About("big"), StringComparison.Ordinal);
        Assert.StartsWith("PASS", About("huge"), StringComparison.Ordinal);
        using (var other = new CompiledFixture())
        {
            other.GiveOneProofToAnother("Small.Numbers", "huge", "big");
            // As Lake does it, a new file takes the place of the old one.
            File.Delete(numbers);
            File.Copy(other.Olean("Small.Numbers"), numbers);
        }
        Assert.Contains("REJECTED", About("big") + About("huge"), StringComparison.Ordinal);
        File.Delete(numbers);
        File.WriteAllBytes(numbers, good);
        Assert.StartsWith("PASS", About("big"), StringComparison.Ordinal);
        Assert.StartsWith("PASS", About("huge"), StringComparison.Ordinal);
    }

    [Fact]
    public void A_name_the_base_has_for_something_else_is_free_where_it_is_not_imported()
    {
        // The package has a module that the trial does not import, with another `meaning`.
        _fixture.MakePackage();
        string compiled = _fixture.PackageCompiled;
        File.Move(_fixture.Olean("Cases.OtherMeaning"), Path.Combine(compiled, "Small", "OtherMeaning.olean"));
        // The project's own module that imports nothing of it is one question, and one of the package another.
        CompileAsTrial("Cases.OneMeaning");
        Assert.StartsWith("PASS", Try(), StringComparison.Ordinal);
        string own = Path.Combine(compiled, "Small", "OtherMeaning.olean");
        File.Copy(own, Path.Combine(_fixture.Project, "Other.olean"));
        Assert.Contains("meaning_is_two : meaning = 2", Try("Other.olean"), StringComparison.Ordinal);
        Assert.Contains("meaning_is_one : meaning = 1", Try(), StringComparison.Ordinal);
    }

    [Fact]
    public void What_is_wrong_in_a_package_is_no_burden_on_other_questions()
    {
        _fixture.GiveOneProofToAnother("Small.Numbers", "huge", "big");
        _fixture.MakePackage();
        string[] names = ["big", "huge"];
        Assert.Contains(names, name => About(name).StartsWith("REJECTED", StringComparison.Ordinal));
        for (int i = 0; i < 3; i++)
        {
            Assert.StartsWith("PASS", About("Point.swap_swap"), StringComparison.Ordinal);
            Assert.StartsWith("PASS", About("Eq.symm"), StringComparison.Ordinal);
            Assert.Contains(names, name => About(name).StartsWith("REJECTED", StringComparison.Ordinal));
        }
    }

    // ---- about

    [Fact]
    public void It_is_said_what_a_constant_states_and_rests_on()
    {
        string text = About("Eq.symm");
        Assert.StartsWith("PASS  Eq.symm is proved: one kernel checked it and all it rests on. No axioms.\n  Eq.symm : ∀ {α : Sort u} {a b : α}", text.Replace("{a : α} {b : α}", "{a b : α}", StringComparison.Ordinal), StringComparison.Ordinal);
        Assert.Contains("  stands in Small.Logic, line ", text, StringComparison.Ordinal);
        Assert.StartsWith("REFUSED  rests_on_step is not proved: it rests on sorry.\n", About("rests_on_step"), StringComparison.Ordinal);
        Assert.StartsWith("NO THEOREM  shortcut is an axiom, and the kernel accepts it. It is assumed and not proved.\n", About("shortcut"), StringComparison.Ordinal);
        Assert.StartsWith("NO THEOREM  open_point is a definition, and the kernel accepts it. It rests on sorryAx.\n", About("open_point"), StringComparison.Ordinal);
        Assert.StartsWith("NO THEOREM  Tree.rec is a recursor", About("Tree.rec"), StringComparison.Ordinal);
    }

    [Fact]
    public void What_is_not_proved_below_a_theorem_is_named_with_its_place()
    {
        string text = About("rests_on_step");
        Assert.Contains("  Cases/Unfinished.lean:7  open_step uses `sorry`\n", text, StringComparison.Ordinal);
        Assert.EndsWith("Next: prove what is at Cases/Unfinished.lean:7\n", text, StringComparison.Ordinal);
        // What else is unfinished in the same file is not needed for it, and is not named.
        Assert.DoesNotContain("open_point", text, StringComparison.Ordinal);
        Assert.EndsWith("Next: prove what is at Cases/Unfinished.lean:7\n", About("open_step"), StringComparison.Ordinal);

        text = About("rests_on_shortcut");
        Assert.Contains("  Cases/Assumed.lean:4  shortcut is an axiom, assumed and not proved\n", text, StringComparison.Ordinal);
        Assert.EndsWith("Next: prove what is at Cases/Assumed.lean:4\n", text, StringComparison.Ordinal);
        Assert.DoesNotContain("unused", text, StringComparison.Ordinal);
        Assert.DoesNotContain("Next", About("Eq.symm"), StringComparison.Ordinal);
    }

    [Fact]
    public void A_name_can_be_written_in_more_than_one_way()
        => Assert.Equal(About("Eq.symm"), About("«Eq».«symm»"));

    [Fact]
    public void A_name_that_is_not_there_gets_the_ones_like_it()
    {
        Assert.Contains("ask for one of Point.swap_swap", About("swap_swap", isError: true), StringComparison.Ordinal);
        Assert.Contains("look the name up in the source", About("nothing.like.it", isError: true), StringComparison.Ordinal);
        Assert.Contains("no kernel looks at", About("outside", isError: true), StringComparison.Ordinal);
    }

    // ---- check, and all of it as an agent calls it

    [Fact]
    public void The_project_is_checked_as_the_command_checks_it()
    {
        Assert.StartsWith(_fixture.Ask(["Small"], secondLimit: 0).ToText(all: false), Ask("check", "module", "Small"), StringComparison.Ordinal);
        Assert.StartsWith("REFUSED", Ask("check", "module", "Cases.Unfinished"), StringComparison.Ordinal);
        Assert.StartsWith("PASS", Ask("check", "module", "Small/Logic.lean"), StringComparison.Ordinal);
    }

    [Fact]
    public void A_whole_conversation()
    {
        CompileAsTrial("Cases.OneMeaning");
        string[] messages =
        [
            """{"jsonrpc":"2.0","id":0,"method":"initialize","params":{"protocolVersion":"2025-06-18","capabilities":{},"clientInfo":{"name":"t","version":"1"}}}""",
            """{"jsonrpc":"2.0","method":"notifications/initialized"}""",
            """{"jsonrpc":"2.0","id":1,"method":"tools/list"}""",
            """{"jsonrpc":"2.0","id":2,"method":"tools/call","params":{"name":"try","arguments":{"file":"Try.lean"}}}""",
            """{"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"about","arguments":{"name":"twice_two"}}}""",
        ];
        using var output = new MemoryStream();
        new ToolServer(_tools.All, ProjectTools.Instructions, "0").Run(new MemoryStream(Encoding.UTF8.GetBytes(string.Join('\n', messages) + "\n")), output);
        JsonNode[] answers = [.. Encoding.UTF8.GetString(output.ToArray()).TrimEnd('\n').Split('\n').Select(line => JsonNode.Parse(line)!)];
        Assert.Equal([0, 1, 2, 3], answers.Select(a => a["id"]!.GetValue<int>()));
        Assert.Equal(["check", "try", "about"], answers[1]["result"]!["tools"]!.AsArray().Select(t => t!["name"]!.GetValue<string>()));
        Assert.StartsWith("PASS", answers[2]["result"]!["content"]![0]!["text"]!.GetValue<string>(), StringComparison.Ordinal);
        Assert.Contains("twice_two : twice 2 = 4", answers[3]["result"]!["content"]![0]!["text"]!.GetValue<string>(), StringComparison.Ordinal);
    }
}

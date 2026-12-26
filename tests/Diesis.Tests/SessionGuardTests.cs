// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Text;
using System.Threading;
using Diesis.Cli;
using Diesis.Cli.Project;
using Diesis.Cli.Server;
using Diesis.Cli.Session;
using Diesis.Load;
using Xunit;

namespace Diesis.Tests;

/// <summary>What a session refuses although it looks right: a quotient by name, a file beside the project.</summary>
public sealed class SessionGuardTests
{
    /// <summary>A name of a quotient constant for something else is refused in a question as in the whole file.</summary>
    [Fact]
    public void The_end_of_a_question_asks_about_quotients_as_the_end_of_a_file()
    {
        ExportModel model = ExportModel.Parse(File.ReadAllText(ExportText.FixturePath("gate-a.ndjson")));
        int first = model.Declarations.FindIndex(static d => d.Whole.StartsWith("{\"quot\":", StringComparison.Ordinal));
        Assert.True(first > 0);
        int cases = 0;
        for (int stated = 0; stated < 4; stated++)
            for (int other = Math.Max(stated, 1); other < 4; other++)
            {
                ExportModel.Node[] quotients = [.. model.Declarations.Skip(first).Take(4)];
                ExportModel.Node axiom = model.Declarations.First(static d => d.Whole.StartsWith("{\"axiom\":", StringComparison.Ordinal)).Copy();
                axiom["name"] = quotients[other]["name"];
                string before = SessionComparison.Part(model, 0, first);
                List<ExportModel.Node> kept = [.. model.Declarations];
                model.Declarations.Clear();
                model.Declarations.AddRange([.. kept.Take(first), .. quotients.Take(stated), axiom]);
                string all = model.Write();
                model.Declarations.Clear();
                model.Declarations.AddRange(kept);

                CheckedBase? session = null;
                Assert.Equal(CheckExport.ExitAccepted, Run(before, (file, checker) => session = new CheckedBase(file, checker, static () => { })));
                int exit = Run(all, static (_, _) => { });
                SessionAnswer answer = session!.Ask(() => new ExportReader(CheckedBase.ReaderOptions).Read(new MemoryStream(Encoding.UTF8.GetBytes(all))), [], new QuestionLimits());
                Assert.Equal(exit == CheckExport.ExitAccepted, answer.Verdict == QuestionVerdict.Accepted);
                if (exit != CheckExport.ExitAccepted) cases++;
            }
        Assert.True(cases > 0);
    }

    private static int Run(string export, Action<ExportFile, TypeChecker> read)
    {
        var text = new ExportInMemory();
        text.Write(Encoding.UTF8.GetBytes(export));
        return CheckExport.RunFor(new ProjectHost(text, TextWriter.Null, (file, checker) => read(file, checker), secondLimit: 0), "the test", 1, null);
    }

    /// <summary>A file that is there, compiled and in order, but beside the project.</summary>
    [Fact]
    public void A_good_file_outside_of_the_project_is_not_read()
    {
        using var fixture = new CompiledFixture();
        var tools = new ProjectTools(fixture.Project, name => name == "LEAN_SYSROOT" ? fixture.Lean : null, jobs: 1);
        string built = Directory.GetFiles(fixture.Project, "Small.olean", SearchOption.AllDirectories).Single();
        string outside = Path.Combine(Path.GetDirectoryName(fixture.Project)!, "Outside" + Guid.NewGuid().ToString("N"));
        Directory.CreateDirectory(outside);
        try
        {
            foreach (string part in Directory.GetFiles(Path.GetDirectoryName(built)!, "Small.*")) File.Copy(part, Path.Combine(outside, "Try" + Path.GetFileName(part)[5..]));
            foreach (string part in Directory.GetFiles(outside)) File.Copy(part, Path.Combine(fixture.Project, Path.GetFileName(part)));
            string Try(string file) => tools.All.Single(t => t.Name == "try").Call(new Dictionary<string, string> { ["file"] = file }, CancellationToken.None).Text;
            foreach (string file in (string[])[Path.Combine(outside, "Try.olean"), Path.Combine("..", Path.GetFileName(outside), "Try.olean")])
            {
                string text = Try(file);
                Assert.Contains("nothing outside of it is read", text, StringComparison.Ordinal);
            }
            Assert.DoesNotContain("nothing outside of it is read", Try("Try.olean"), StringComparison.Ordinal);
        }
        finally
        {
            Directory.Delete(outside, recursive: true);
        }
    }
}

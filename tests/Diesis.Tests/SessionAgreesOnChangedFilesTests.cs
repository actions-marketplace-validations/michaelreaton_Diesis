// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using Diesis.Kernel;
using Xunit;

namespace Diesis.Tests;

/// <summary>Files with random changes: a session answers about the changed part as the check of the whole file does.</summary>
public sealed class SessionAgreesOnChangedFilesTests : SessionComparison
{
    /// <summary>
    /// Changed declarations over a base that is not changed, hundreds on the same session. Most
    /// have the names of the ones before them.
    /// </summary>
    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    [InlineData(3)]
    [InlineData(4)]
    public void Changed_declarations_get_the_verdict_of_the_whole_file(int seed)
        => Compare(ExportModel.Load(ExportText.FixturePath(seed % 2 == 0 ? "gate-a.ndjson" : "gate-b.ndjson")).Write(), seed, rounds: 100, cuts: [0, 4, 9, 14, 19, 23], atLeast: 15);

    [Theory]
    [InlineData(5)]
    [InlineData(6)]
    public void Changed_built_ins_get_the_verdict_of_the_whole_file(int seed)
        => Compare(ExportModel.Parse(LeanCorePrelude.Text()).Write(), seed, rounds: 10, cuts: [0, 20, 60], atLeast: 1);

    private void Compare(string original, int seed, int rounds, int[] cuts, int atLeast)
    {
        var random = new Random(seed);
        var sessions = new List<(int Cut, string Text, ProofSession Session)>();
        foreach (int cut in cuts)
        {
            string text = Part(ExportModel.Parse(original), 0, cut);
            sessions.Add((cut, text, ProofSession.Open(Write(text, "base.ndjson"))));
            Assert.Equal(CheckVerdict.Accepted, sessions[^1].Session.Base.Verdict);
        }

        var verdicts = new int[3];
        int overBase = 0, overAnother = 0;
        for (int round = 0; round < rounds; round++)
        {
            ExportModel model = ExportModel.Parse(original);
            string what = "";
            for (int edits = random.Next(1, 4); edits > 0; edits--) what += RandomEdits.Edit(model, random) + "; ";
            string all = model.Write(), path = Write(all);
            CheckResult whole = ProofChecker.Check(path);
            string[] names = whole.Verdict == CheckVerdict.Accepted ? DeclaredNames(all) : [];
            if (names.Length > 0) whole = ProofChecker.Check(path, new CheckOptions { Names = names });
            verdicts[(int)whole.Verdict]++;
            model.PartsBackwards = false;
            foreach ((int cut, string text, ProofSession session) in sessions)
            {
                // What was changed has to be in the question.
                if (Part(model, 0, cut) != text)
                {
                    // Over a base that says something else a changed declaration is refused. If none is, what
                    // was accepted is the base with everything new after it, and as a file that has to hold.
                    CheckResult over = Ask(session, all, new QuestionOptions { Names = names });
                    if (over.Verdict != CheckVerdict.Accepted) continue;
                    ExportModel joined = ExportModel.Parse(original);
                    joined.Declarations.RemoveRange(cut, joined.Declarations.Count - cut);
                    HashSet<string> known = [.. joined.Declarations.Select(joined.NameOf)];
                    joined.Declarations.AddRange(model.Declarations.Where(d => !known.Contains(model.NameOf(d))));
                    CheckResult together = ProofChecker.Check(Write(joined.Write()), new CheckOptions { Names = DeclaredNames(all) });
                    string how = $"seed {seed}, round {round}, cut {cut}: {what}";
                    Assert.True(together.Verdict == CheckVerdict.Accepted, $"{how}\n{together.FailedDeclaration} {together.Reason}");
                    AssertSame(together.Declarations, over.Declarations, how);
                    overAnother++;
                    continue;
                }
                if (cut > 0) overBase++;
                CheckResult result = Ask(session, Part(model, cut, int.MaxValue), new QuestionOptions { Names = names });
                string at = $"seed {seed}, round {round}, cut {cut}: {what}";
                Assert.True((whole.Verdict, whole.FailedDeclaration) == (result.Verdict, result.FailedDeclaration),
                    $"{at}\nwhole: {whole.Verdict} {whole.FailedDeclaration} {whole.Reason}\nsession: {result.Verdict} {result.FailedDeclaration} {result.Reason}");
                AssertSame(whole.Declarations, result.Declarations, at);

                // With what the base has stated again, as an export does.
                CheckResult repeated = Ask(session, all, new QuestionOptions { Names = names });
                Assert.True((whole.Verdict, whole.FailedDeclaration) == (repeated.Verdict, repeated.FailedDeclaration), $"{at}, repeated: {repeated.Reason}");
                AssertSame(whole.Declarations, repeated.Declarations, at + ", repeated");
            }
        }
        Assert.True(verdicts[1] >= atLeast && verdicts[2] >= atLeast && overBase >= rounds / 2 && overAnother >= rounds / 20,
            $"declined, rejected, accepted: {string.Join(", ", verdicts)}; over a base {overBase}, over one that differs {overAnother}");
    }
}

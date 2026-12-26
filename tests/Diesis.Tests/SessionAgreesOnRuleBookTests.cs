// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using Diesis.Kernel;
using Diesis.Tests.Rulebook;
using Xunit;

namespace Diesis.Tests;

/// <summary>The files of the rule book, asked of a session. The two large groups have classes of their own, "builtin" two.</summary>
public abstract class SessionOnRuleBook : SessionComparison
{
    /// <summary>The groups that have classes of their own.</summary>
    protected static string[] Large { get; } = ["kernel", "builtin"];

    /// <summary>
    /// The files of the rule book, each of which breaks or satisfies one condition of Lean's
    /// kernel, cut before each of their declarations. The files of the later groups begin with a
    /// small library, and are cut before its first and before the last three.
    /// </summary>
    /// <remarks>
    /// One rule differs on purpose. A file that declares a name twice is rejected, also when both
    /// declarations are the same. A question may state a declaration of the base once more, in the same words, and that is then no
    /// new declaration. So the answer has to be that of the file without the repeated line.
    /// </remarks>
    /// <param name="part">The group of the rule book.</param>
    /// <param name="share">Which of the shares: every so many-th file, from this one on.</param>
    /// <param name="shares">Into how many the group is divided.</param>
    protected void AnswerAsWholeFiles(string part, int share = 0, int shares = 1)
    {
        bool everywhere = part is "inductive" or "quotient" or "written";
        int asked = 0, refused = 0, repeats = 0;
        var differ = new List<string>();
        foreach (Row row in RuleGroups.All[part]().Where(static r => r.Versions.Contains(LeanProfile.Version)).Where((_, i) => i % shares == share))
        {
            foreach (Action<Book>? build in (Action<Book>?[])[row.Breaks, row.Satisfies])
            {
                if (build is null) continue;
                var book = new Book(LeanProfile.Version);
                build(book);
                string[] lines = book.Text.TrimEnd('\n').Split('\n');
                CheckResult file = ProofChecker.Check(Write(book.Text));
                int[] declarations = [.. Enumerable.Range(0, lines.Length).Where(i => IsDeclaration(lines[i]))];
                foreach (int cut in everywhere ? declarations : [.. declarations.Take(1).Concat(declarations.TakeLast(3)).Distinct()])
                {
                    ProofSession session = ProofSession.Open(Write(string.Join('\n', lines[..cut]) + "\n", "base.ndjson"));
                    // A base that breaks the condition by itself is refused, as the whole file is.
                    if (session.Base.Verdict != CheckVerdict.Accepted)
                    {
                        Assert.NotEqual(CheckVerdict.Accepted, file.Verdict);
                        continue;
                    }
                    // Base and question have the same lines for names, levels and terms, so the same line is the same declaration.
                    int[] repeated = [.. declarations.Where(i => i >= cut && lines.AsSpan(0, cut).Contains(lines[i])).DistinctBy(i => lines[i])];
                    CheckResult whole = file;
                    if (repeated.Length > 0)
                    {
                        Assert.Equal(CheckVerdict.Rejected, file.Verdict);
                        whole = ProofChecker.Check(Write(string.Join('\n', lines.Where((_, i) => !repeated.Contains(i))) + "\n"));
                        repeats++;
                    }
                    string question = string.Join('\n', lines.Where((line, i) => i >= cut || !IsDeclaration(line))) + "\n";
                    CheckResult result = Ask(session, question);
                    if ((whole.Verdict, whole.FailedDeclaration) != (result.Verdict, result.FailedDeclaration) || !SaysTheSame(whole.Reason, result.Reason))
                        differ.Add($"{row.Id}, {(build == row.Breaks ? "broken" : "satisfied")}, cut before line {cut + 1}\nwhole: {whole.Verdict} {whole.FailedDeclaration} {whole.Reason}\nsession: {result.Verdict} {result.FailedDeclaration} {result.Reason}");
                    asked++;
                    if (whole.Verdict != CheckVerdict.Accepted) refused++;
                }
            }
        }
        Assert.True(differ.Count == 0, $"{differ.Count} of {asked} questions\n{string.Join('\n', differ)}");
        if (part == "kernel") Assert.True(repeats > 0, "no question repeats a declaration of its base");
        if (everywhere) Assert.True(asked > 20 && refused > 5, $"{asked} questions, {refused} not accepted");
    }
}

/// <summary>All other groups, also one that is added later.</summary>
public sealed class SessionAgreesOnRuleBookTests : SessionOnRuleBook
{
    public static TheoryData<string> Groups => [.. RuleGroups.All.Keys.Except(Large)];

    [Theory]
    [MemberData(nameof(Groups))]
    public void The_rule_book_is_answered_as_whole_files_are(string part) => AnswerAsWholeFiles(part);
}

/// <summary>The group "kernel". It is not divided, for it is asked whether any of its files repeats a declaration.</summary>
public sealed class SessionAgreesOnKernelRulesTests : SessionOnRuleBook
{
    [Fact]
    public void The_rule_book_is_answered_as_whole_files_are() => AnswerAsWholeFiles("kernel");
}

/// <summary>The first half of the group "builtin".</summary>
public sealed class SessionAgreesOnBuiltinRulesFirstHalfTests : SessionOnRuleBook
{
    [Fact]
    public void The_rule_book_is_answered_as_whole_files_are() => AnswerAsWholeFiles("builtin", share: 0, shares: 2);
}

/// <summary>The second half of the group "builtin".</summary>
public sealed class SessionAgreesOnBuiltinRulesSecondHalfTests : SessionOnRuleBook
{
    [Fact]
    public void The_rule_book_is_answered_as_whole_files_are() => AnswerAsWholeFiles("builtin", share: 1, shares: 2);
}

// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.IO;
using System.Linq;
using Diesis.Cli;
using Diesis.LeanAgreement;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The tool that looks for files on which Diesis and Lean disagree (tools/Diesis.LeanAgreement), as far as it can be
/// tested without an installed Lean: the files it makes, what it calls a difference, and how it makes one small.
/// </summary>
public sealed class LeanAgreementTests : IDisposable
{
    private readonly string _path = Path.GetTempFileName();
    private readonly Samples _samples = new(ExportFile.Read(File.ReadAllText(Path.Combine(ProfileFixtures.GateDirectory, "gate-a.ndjson"))));

    public void Dispose() => File.Delete(_path);

    private int Check(string text)
    {
        File.WriteAllText(_path, text);
        return Cli.Run("--check-export", _path, "--jobs", "1").Exit;
    }

    private Declaration Sample(string name) => _samples.Find(Name.Of(name))!;

    [Fact]
    public void A_file_that_is_read_and_written_again_means_the_same()
    {
        string text = _samples.FileOf([.. _samples.All]).ToString();
        Assert.Equal(CheckExport.ExitAccepted, Check(text));
        Assert.Equal(text, ExportFile.Read(text).ToString());
        Assert.Equal(text, ExportFile.Read(text.Replace("{\"in\":1,", "{\"in\":1e0,", StringComparison.Ordinal).Replace("\"pre\":1}", "\"pre\":1e0}", StringComparison.Ordinal)).ToString());
    }

    [Fact]
    public void A_sample_brings_what_it_needs_and_no_more()
    {
        ExportFile file = _samples.FileOf(Sample("Quot.lift"));
        Assert.Equal(["Eq", "Quot", "Quot.mk", "Quot.lift", "Quot.ind"], file.Declarations.Select(static declaration => $"{declaration.Name}"));
        Assert.Equal(CheckExport.ExitAccepted, Check(file.ToString()));
    }

    /// <summary>
    /// Of each kind of file a few, because each is checked as a whole: the tool itself asks about all of them.
    /// </summary>
    [Fact]
    public void What_the_tool_makes_gets_an_answer()
    {
        ExportFile file = _samples.FileOf(Sample("Nonempty"));
        TestFile[] fields = [.. Rules.Fields(file, file.Declarations.Length - 1)], texts = [.. FileText.Changes(_samples)];
        Assert.True(fields.Length > 100 && texts.Length > 1000);
        var random = new RandomChanges(_samples, seed: 7);
        TestFile[] some = [.. fields.Where(static (_, i) => i % 8 == 0), .. texts.Where(static (_, i) => i % 60 == 0),
            .. Enumerable.Range(0, 30).Select(_ => random.Next())];
        foreach (TestFile made in some) Assert.True(Check(made.Text) is 0 or 1 or 2, $"{made.Rule}, {made.On}");
    }

    /// <summary>Thirty functions, each calling the one before two, three or five times: accepted, and at once.</summary>
    [Fact]
    public void Nested_calls_do_not_multiply_the_work()
    {
        TestFile[] files = [.. Rules.All(_samples).Where(static file => file.Rule.StartsWith("nested calls", StringComparison.Ordinal))];
        Assert.Equal(12, files.Length);
        Assert.All(files, file => Assert.Equal(CheckExport.ExitAccepted, Check(file.Text)));
    }

    [Fact]
    public void The_same_seed_makes_the_same_files()
    {
        RandomChanges first = new(_samples, seed: 7), second = new(_samples, seed: 7), other = new(_samples, seed: 8);
        string[] files = [.. Enumerable.Range(0, 100).Select(_ => first.Next().Text)];
        Assert.Equal(files, Enumerable.Range(0, 100).Select(_ => second.Next().Text));
        Assert.NotEqual(files, Enumerable.Range(0, 100).Select(_ => other.Next().Text));
    }

    [Fact]
    public void A_difference_is_named_by_its_reason_and_not_by_the_file()
    {
        var accepts = new Answer(Verdict.Accepts, "");
        var none = new Answer(Verdict.GivesNoAnswer, "no end after 20 seconds");
        Answer Refuses(string reason) => new(Verdict.Refuses, reason);

        Assert.Equal("", new Outcome(accepts, accepts, "").Difference);
        Assert.Equal("", new Outcome(Refuses("a"), Refuses("b"), "").Difference);
        Assert.Equal("", new Outcome(accepts, none, "").Difference);
        Assert.Equal("ACCEPTS WHAT LEAN REFUSES: (kernel) invalid return type for '_'",
            new Outcome(accepts, Refuses("while replaying declaration 'T': (kernel) invalid return type for 'T.mk'"), "").Difference);
        Assert.Equal("ACCEPTS WHAT LEAN REFUSES: Invalid recursor (inductive.recs[].k)",
            new Outcome(accepts, Refuses("Invalid recursor T.rec"), "inductive.recs[].k: true").Difference);
        Assert.Equal("refuses what Lean accepts: [other] a message", new Outcome(Refuses("!! FIRST FAILURE: T index=3/8 [other] a message"), accepts, "").Difference);
        Assert.StartsWith("gives no answer", new Outcome(none, Refuses("a"), "").Difference, StringComparison.Ordinal);
        Assert.StartsWith("fails", new Outcome(new(Verdict.Fails, "exit status 70"), none, "").Difference, StringComparison.Ordinal);
    }

    /// <summary>What is said before the second kernel begins is no reason: it has words around it that no list of known differences has.</summary>
    [Fact]
    public void The_reason_is_not_what_was_said_before_the_second_kernel()
    {
        const string Reason = "REJECTED  the export is not well formed: InvalidEnumValue at line 7: The export contains an unsafe declaration";
        Assert.Equal(Reason, Comparison.Reason($"Reading a.ndjson ...\nFIRST     {Reason} (a second kernel looks at it now, at most 10 s)\n{Reason}\n"));
        Assert.Equal("!! FIRST FAILURE: T index=3/8 [other] a message",
            Comparison.Reason("FIRST     REJECTED (a second kernel looks at it now, at most 10 s)\n  !! FIRST FAILURE: T index=3/8 [other] a message\nVERDICT   rejected\n"));
        Assert.Equal("the two kernels of Diesis do not agree, second: a numeral, but 'Nat' is odd",
            Comparison.Reason("SECOND    the two kernels of Diesis do not agree:\n  first     accepted: every declaration was checked\n  second    rejected: A.b_1: a numeral, but 'Nat' is odd\nVERDICT   declined: the two kernels of Diesis do not agree\n"));
    }

    /// <summary>A program that gives no answer never disagrees, so the search must not begin with one.</summary>
    [Fact]
    public void Nothing_is_compared_unless_both_accept_the_samples()
    {
        Answer accepts = new(Verdict.Accepts, ""), none = new(Verdict.GivesNoAnswer, "no answer");
        Assert.Null(new Outcome(accepts, accepts, "").WhyNothingIsCompared);
        Assert.Contains("no answer", new Outcome(accepts, none, "").WhyNothingIsCompared, StringComparison.Ordinal);
        Assert.Contains("no answer", new Outcome(none, accepts, "").WhyNothingIsCompared, StringComparison.Ordinal);
        Assert.NotNull(new Outcome(new(Verdict.Refuses, "a"), new(Verdict.Refuses, "b"), "").WhyNothingIsCompared);
    }

    [Fact]
    public void A_refusal_counts_only_where_Lean_looks_at_the_file()
    {
        var known = new KnownDifferences(["# a comment", "refuses what Lean accepts: on purpose\tnumIndices\tthe reason"], _samples);
        ExportFile file = _samples.FileOf(Sample("Eq"), Sample("pick"));
        const string Refusal = "refuses what Lean accepts: something";
        static TestFile Made(ExportFile file, string rule = "") => new(rule, "", () => file);
        Assert.Null(known.Why(Refusal, Made(file)));
        Assert.Equal("the reason", known.Why("refuses what Lean accepts: on purpose, as always", Made(file, "types[].numIndices: one more")));
        Assert.Null(known.Why("refuses what Lean accepts: on purpose, as always", Made(file, "types[].type: annotated")));

        // Nat is Lean's own: another one under its name is not looked at by Lean's literals.
        int nat = Array.IndexOf(file.Declarations, Sample("Nat"));
        ExportFile forged = file.With(nat, new("axiom", new([("name", new NameValue(Name.Of("Nat"))), ("type", new TermValue(Term.Type))])));
        Assert.NotNull(known.Why(Refusal, Made(forged)));
        Assert.NotNull(known.Why(Refusal, new("text", "", null, forged.ToString())));
        Assert.NotNull(known.Why(Refusal, Made(file.With(file.Declarations.Reverse()))));
        Assert.Null(known.Why("ACCEPTS WHAT LEAN REFUSES: something", Made(forged)));
        Assert.Null(known.Why(Refusal, new("text", "", null, "no record")));

        // Up to 4.37 Lean adds its own quotient constants, so that those of the file must be the same to count.
        ExportFile quotients = _samples.FileOf(Sample("Quot.lift"));
        int mk = Array.FindIndex(quotients.Declarations, static declaration => declaration.Name == Name.Of("Quot.mk"));
        Declaration made = quotients.Declarations[mk];
        ExportFile[] others =
        [
            quotients.With(mk, made.MapTerms(static _ => Term.Type)), quotients.With(mk, made with { Body = made.Body.With("kind", new Word("\"lift\"")) }),
            quotients.With(quotients.Declarations.Where(declaration => declaration != made)),
        ];
        foreach ((string version, bool isExcused) in new[] { ("4.36.0", true), ("4.37.1", true), ("4.38.0-rc1", false) })
        {
            var ofVersion = new KnownDifferences([], new Samples(new ExportFile("{\"meta\":{\"lean\":{\"version\":\"" + version + "\"}}}", [.. _samples.All])));
            Assert.Null(ofVersion.Why(Refusal, Made(quotients)));
            foreach (ExportFile other in others[..2]) Assert.Equal(isExcused, ofVersion.Why(Refusal, Made(other)) is not null);

            // One that is missing Lean adds in every version. (Asked: 4.38.0-rc1 accepts a use of Quot.mk in a file that declares only Quot.)
            Assert.NotNull(ofVersion.Why(Refusal, Made(others[2])));
        }
    }

    /// <summary>Lean up to 4.37 is asked again with shorter levels, and only an equation between types is excused.</summary>
    [Fact]
    public void An_acceptance_is_excused_only_by_levels_that_are_equal()
    {
        Level u = new(LeanAgreement.LevelKind.Param, Parameter: Name.Of("u")), v = new(LeanAgreement.LevelKind.Param, Parameter: Name.Of("v"));
        Assert.Equal(u, new Level(LeanAgreement.LevelKind.IMax, Level.One, new(LeanAgreement.LevelKind.Max, Level.Zero, new(LeanAgreement.LevelKind.Max, u, u))).Shorter());
        Assert.Equal(u, new Level(LeanAgreement.LevelKind.Max, u, Level.Zero).Shorter());
        foreach (Level other in new Level[] { new(LeanAgreement.LevelKind.IMax, u, Level.Zero), new(LeanAgreement.LevelKind.Max, Level.One, u), new(LeanAgreement.LevelKind.IMax, u, v), Level.Succ(u) })
            Assert.Equal(other, other.Shorter());

        var accepts = new Answer(Verdict.Accepts, "");
        Outcome Accepted(string reason) => new(accepts, new(Verdict.Refuses, reason), "");
        TestFile file = new("", "", () => _samples.FileOf(Sample("Eq")));
        KnownDifferences With(string version) => new([], new Samples(ExportFile.Read("{\"meta\":{\"lean\":{\"version\":\"" + version + "\"}}}\n")));
        Outcome agree = new(accepts, accepts, ""), differ = Accepted("(kernel) application type mismatch");
        Assert.NotNull(With("4.37.1").WhyOfLevels(differ, file, _ => agree));
        Assert.Null(With("4.37.1").WhyOfLevels(differ, file, _ => differ));
        Assert.Null(With("4.37.1").WhyOfLevels(Accepted("Invalid recursor"), file, _ => agree));
        Assert.Null(With("4.38.0").WhyOfLevels(differ, file, _ => agree));

        // The first kernel accepts and the second refuses as Lean does. Any other missing answer is no such thing.
        Outcome Unanswered(string reason) => new(new(Verdict.GivesNoAnswer, reason), differ.Lean, "");
        Assert.NotNull(With("4.37.1").WhyOfLevels(Unanswered("VERDICT   declined: the two kernels of Diesis do not agree"), file, _ => agree));
        Assert.Null(With("4.37.1").WhyOfLevels(Unanswered("VERDICT   declined: the two kernels of Diesis do not agree"), file, _ => differ));
        Assert.Null(With("4.37.1").WhyOfLevels(Unanswered("no end after 20 seconds"), file, _ => agree));
    }

    [Fact]
    public void A_file_is_made_small_as_long_as_the_question_has_the_same_answer()
    {
        ExportFile all = _samples.FileOf([.. _samples.All]);
        ExportFile small = new Reducer(static file => file.Declarations.Any(static declaration => declaration.Terms
            .Any(static term => term.Inside().Any(static t => t.Kind == TermKind.Pi && t.Parts[1].Kind == TermKind.Variable))),
            TimeSpan.FromMinutes(1)).Reduce(all);
        Declaration left = Assert.Single(small.Declarations);
        Assert.Contains(left.Terms, static term => term.Size == 3);
    }
}

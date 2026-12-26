// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Threading;
using Diesis.Cli;
using Diesis.Kernel;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The verdict of two kernels: it stands if both agree, there is none if they contradict each other, and
/// what was not checked twice is never passed over in silence.
/// </summary>
public sealed class SecondOpinionTests : IDisposable
{
    private readonly string _dir = Directory.CreateTempSubdirectory("diesis-second-").FullName;

    public void Dispose() => Directory.Delete(_dir, recursive: true);

    private const string Accepted = "VERDICT   accepted: every declaration was checked";
    private const string Rejected = "VERDICT   rejected: 1 declaration(s) are not valid";

    private sealed class Host(double limit) : CheckHost(limit)
    {
        public StringWriter Report { get; } = new() { NewLine = "\n" };
        public List<(string?, string)> Disagreements { get; } = [];
        public override TextWriter Out => Report;
        public override void Disagreement(string? declaration, string reason) => Disagreements.Add((declaration, reason));
    }

    private string Good()
    {
        // The rules of the second kernel follow the file. Those of the first are the build's.
        string path = Path.Combine(_dir, "good.ndjson");
        File.WriteAllText(path, ProfileFixtures.ForBuild(File.ReadAllText(ExportText.FixturePath("gate-a.ndjson"))));
        return path;
    }

    private string Bad()
    {
        ExportModel model = ExportModel.Load(Good());
        model.Break("t_propext");
        return model.Write(Path.Combine(_dir, "bad.ndjson"));
    }

    private static (int Exit, string Line) Join(string path, int exit, string line, Host host)
        => SecondOpinion.Join(path, SecondOpinion.Stamp(path), exit, line, host.SecondLimit, host);

    // The first kernel's verdict is given here, right or wrong, so that no fault of it is needed for the test.
    [Theory]
    [InlineData(true, true)]
    [InlineData(true, false)]
    [InlineData(false, true)]
    [InlineData(false, false)]
    public void Only_a_verdict_of_both_is_a_verdict(bool fileIsGood, bool firstAccepts)
    {
        var host = new Host(double.PositiveInfinity);
        (int exit, string line) = Join(fileIsGood ? Good() : Bad(),
            firstAccepts ? CheckExport.ExitAccepted : CheckExport.ExitRejected, firstAccepts ? Accepted : Rejected, host);
        string report = host.Report.ToString();
        if (fileIsGood == firstAccepts)
        {
            Assert.Equal(firstAccepts ? (CheckExport.ExitAccepted, Accepted) : (CheckExport.ExitRejected, Rejected), (exit, line));
            Assert.StartsWith(firstAccepts ? "FIRST     accepted: every " : "FIRST     rejected: 1 decl", report, StringComparison.Ordinal);
            Assert.Contains(firstAccepts ? "\nSECOND    accepted too: " : "\nSECOND    rejected too: t_propext: ", report, StringComparison.Ordinal);
            Assert.Empty(host.Disagreements);
            return;
        }
        Assert.Equal((CheckExport.ExitDeclined, "VERDICT   declined: the two kernels of Diesis do not agree"), (exit, line));
        Assert.Contains(firstAccepts ? "  first     accepted: every" : "  first     rejected: 1 decl", report, StringComparison.Ordinal);
        Assert.Contains(firstAccepts ? "  second    rejected: t_propext: " : "  second    accepted: ", report, StringComparison.Ordinal);
        Assert.Contains("Please report it", report, StringComparison.Ordinal);
        (string? declaration, _) = Assert.Single(host.Disagreements);
        Assert.Equal(firstAccepts ? "t_propext" : null, declaration);
    }

    [Fact]
    public void Without_a_second_verdict_the_first_stands_and_the_report_says_so()
    {
        var none = new Host(1e-9);
        Assert.Equal((CheckExport.ExitAccepted, Accepted), Join(Bad(), CheckExport.ExitAccepted, Accepted, none));
        Assert.StartsWith("SECOND    none, this verdict was not checked twice. The second kernel was not asked, because a file of this size", none.Report.ToString(), StringComparison.Ordinal);

        // Small enough to be asked, and the time is over before it has read the first line.
        var late = new SlowHost(1e-9);
        Assert.Equal((CheckExport.ExitAccepted, Accepted),
            SecondOpinion.Join(() => new Slow(File.ReadAllBytes(Bad()), late), 0, () => true, CheckExport.ExitAccepted, Accepted, late.SecondLimit, late));
        Assert.Contains("\nSECOND    none, this verdict was not checked twice. The second kernel was stopped after 0 s", late.Report.ToString(), StringComparison.Ordinal);

        var lost = new Host(double.PositiveInfinity);
        string unknown = Path.Combine(_dir, "unknown.ndjson");
        File.WriteAllText(unknown, File.ReadAllText(Good()).Replace("\"format\":{\"version\":\"3.", "\"format\":{\"version\":\"9.", StringComparison.Ordinal));
        Assert.Equal((CheckExport.ExitAccepted, Accepted), Join(unknown, CheckExport.ExitAccepted, Accepted, lost));
        Assert.Contains("\nSECOND    none, this verdict was not checked twice. The second kernel came to no verdict: ", lost.Report.ToString(), StringComparison.Ordinal);
    }

    /// <summary>What the second kernel says about another file means nothing for the one that was checked.</summary>
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_file_that_was_changed_during_the_check_is_not_checked_twice(bool throughALink)
    {
        if (throughALink && OperatingSystem.IsWindows()) return;
        string bad = Bad(), good = Good(), path = good;
        if (throughALink) File.CreateSymbolicLink(path = Path.Combine(_dir, "link.ndjson"), good);
        CheckExport.BeforeDeclarationForTesting = _ => File.Copy(bad, good, overwrite: true);
        try
        {
            (int exit, string output, _) = Cli.Run("--check-export", path, "--second", "all");
            Assert.Equal(CheckExport.ExitAccepted, exit);
            Assert.Contains("\nSECOND    none, this verdict was not checked twice. The second kernel was not used, because the file was changed during the check", output, StringComparison.Ordinal);
        }
        finally
        {
            CheckExport.BeforeDeclarationForTesting = null;
        }
    }

    /// <summary>Diesis asks a little more of a file than Lean does. Then the second kernel has nothing to say against the first.</summary>
    [Fact]
    public void A_rule_that_only_Diesis_has_is_no_disagreement()
    {
        ExportModel late = ExportModel.Load(Good());
        ExportModel.Node axiom = late.Declaration("propext");
        late.Declarations.Remove(axiom);
        late.Declarations.Add(axiom);
        ExportModel own = ExportModel.Load(Good());
        own.Declarations.Add(ExportModel.Axiom(own.Name("add", own.Declaration("Nat")["name"]), own.Declaration("t_none"), own.Declaration("t_none")["type"]));
        foreach ((ExportModel model, string rule) in new[] { (late, "is declared after it"), (own, "is reserved for a built-in") })
        {
            string path = model.Write(Path.Combine(_dir, "own.ndjson"));
            (int exit, string output, _) = Cli.Run("--check-export", path, "--second", "all");
            Assert.Equal(CheckExport.ExitRejected, exit);
            string second = Assert.Single(output.Split('\n'), l => l.StartsWith("SECOND", StringComparison.Ordinal));
            Assert.StartsWith("SECOND    none, this verdict was not checked twice. Lean allows this file, but Diesis asks more of one: ", second, StringComparison.Ordinal);
            Assert.Contains(rule, second, StringComparison.Ordinal);
        }
    }

    /// <summary>Gives its text only after the time was over and was looked at.</summary>
    private sealed class Slow(byte[] text, SlowHost host) : MemoryStream(text)
    {
        // The other ways to read come here, as this is not MemoryStream itself.
        public override int Read(byte[] buffer, int offset, int count)
        {
            for (TimeSpan start = Environment.CpuUsage.TotalTime; Environment.CpuUsage.TotalTime == start;) Thread.Sleep(1);
            for (int next = Volatile.Read(ref host.Started) + 1; Volatile.Read(ref host.Ended) <= next + 1;) Thread.Sleep(1);
            return base.Read(buffer, offset, count);
        }
    }

    private sealed class SlowHost(double limit) : CheckHost(limit)
    {
        public int Started, Ended;
        public StringWriter Report { get; } = new() { NewLine = "\n" };
        public override TextWriter Out => Report;
        public override CheckCancellation? Stop
        {
            get
            {
                Interlocked.Increment(ref Started);
                Thread.Sleep(100);
                Interlocked.Increment(ref Ended);
                return null;
            }
        }
    }

    /// <summary>A timer looks at the limit. What it does after the answer ends the whole process if it fails.</summary>
    [Fact]
    public void Nothing_looks_at_the_limit_after_the_answer()
    {
        var host = new SlowHost(double.PositiveInfinity);
        string path = Good();
        for (int i = 0; i < 20; i++)
        {
            SecondOpinion.Join(path, SecondOpinion.Stamp(path), CheckExport.ExitAccepted, Accepted, host.SecondLimit, host);
            int ended = Volatile.Read(ref host.Ended);
            Assert.Equal(Volatile.Read(ref host.Started), ended);
        }
    }

    /// <summary>A clock that is moved by hand, and that says how often the watch over the limit has read it.</summary>
    private sealed class ClockHost(double limit, TimeSpan now) : CheckHost(limit)
    {
        private long _now = now.Ticks;
        public int Read;
        public StringWriter Report { get; } = new() { NewLine = "\n" };
        public override TextWriter Out => Report;
        public override TimeSpan ProcessorTime
        {
            get
            {
                TimeSpan time = new(Volatile.Read(ref _now));
                Interlocked.Increment(ref Read);
                return time;
            }
        }

        public void Pass(double seconds)
        {
            Volatile.Write(ref _now, _now + TimeSpan.FromSeconds(seconds).Ticks);
            // Two looks at the new time, so that the first one is through with it.
            for (int before = Volatile.Read(ref Read); Volatile.Read(ref Read) < before + 3;) Thread.Sleep(1);
        }
    }

    private sealed class Passing(byte[] text, ClockHost host, double seconds) : MemoryStream(text)
    {
        private bool _passed;
        public override int Read(byte[] buffer, int offset, int count)
        {
            if (!_passed) host.Pass(seconds);
            _passed = true;
            return base.Read(buffer, offset, count);
        }
    }

    /// <summary>A server checks again and again in one process. The time of the first check is not taken from the second one.</summary>
    [Fact]
    public void Each_check_in_a_process_has_the_whole_limit()
    {
        byte[] text = File.ReadAllBytes(Good());
        TimeSpan now = TimeSpan.FromHours(5);
        foreach ((double needed, string said) in new[] { (9.0, "accepted too: "), (9.0, "accepted too: "), (11.0, "none, this verdict was not checked twice. The second kernel was stopped after 10 s"), (9.0, "accepted too: ") })
        {
            var host = new ClockHost(10, now);
            Assert.Equal((CheckExport.ExitAccepted, Accepted),
                SecondOpinion.Join(() => new Passing(text, host, needed), text.Length, () => true, CheckExport.ExitAccepted, Accepted, host.SecondLimit, host));
            Assert.Contains("\nSECOND    " + said, host.Report.ToString(), StringComparison.Ordinal);
            now = host.ProcessorTime;
        }
    }

    [Fact]
    public void A_declined_file_needs_no_second_opinion()
    {
        var host = new Host(double.PositiveInfinity);
        Assert.Equal((CheckExport.ExitDeclined, "x"), Join(Good(), CheckExport.ExitDeclined, "x", host));
        Assert.Empty(host.Report.ToString());
    }

    [Theory]
    [InlineData("1")]
    [InlineData("4")]
    public void The_command_line_asks_twice(string jobs)
    {
        (int exit, string output, _) = Cli.Run("--check-export", Good(), "--jobs", jobs, "--second", "all");
        Assert.Equal(CheckExport.ExitAccepted, exit);
        Assert.Equal(Accepted, Cli.LastLine(output));
        Assert.Contains("\nSECOND    accepted too: ", output, StringComparison.Ordinal);

        (exit, output, _) = Cli.Run("--check-export", Bad(), "--second", "all", "--jobs", jobs);
        Assert.Equal(CheckExport.ExitRejected, exit);
        Assert.Equal(Rejected, Cli.LastLine(output));
        Assert.Contains("\nSECOND    rejected too: t_propext: ", output, StringComparison.Ordinal);

        (exit, output, _) = Cli.Run("--check-export", Good(), "--second", "off", "--jobs", jobs);
        Assert.Equal(CheckExport.ExitAccepted, exit);
        Assert.DoesNotContain("SECOND", output, StringComparison.Ordinal);
    }

    [Fact]
    public void A_file_that_cannot_be_read_is_judged_twice_as_well()
    {
        string path = Path.Combine(_dir, "cut.ndjson");
        string[] lines = File.ReadAllLines(Good());
        File.WriteAllLines(path, [.. lines[..^1], lines[^1][..^3]]);
        (int exit, string output, _) = Cli.Run("--check-export", path, "--second", "all");
        Assert.Equal(CheckExport.ExitRejected, exit);
        Assert.Contains("SECOND    rejected too: line ", output, StringComparison.Ordinal);
        Assert.StartsWith("REJECTED  ", Cli.LastLine(output), StringComparison.Ordinal);
    }

    [Theory]
    [InlineData("--second")]
    [InlineData("--second", "some")]
    [InlineData("--second", "-1s")]
    [InlineData("--second", "s")]
    public void A_limit_that_is_none_is_a_usage_error(params string[] options)
        => Assert.Equal(CheckExport.ExitUsage, Cli.Run(["--check-export", Good(), .. options]).Exit);

    [Fact]
    public void The_library_says_whether_a_verdict_was_checked_twice()
    {
        foreach ((string path, CheckVerdict verdict) in new[] { (Good(), CheckVerdict.Accepted), (Bad(), CheckVerdict.Rejected) })
        {
            CheckResult result = ProofChecker.Check(path);
            Assert.Equal(verdict, result.Verdict);
            Assert.StartsWith(result.CheckedTwice ? (verdict == CheckVerdict.Accepted ? "accepted too: " : "rejected too: ") : "none, ",
                result.SecondOpinion, StringComparison.Ordinal);
        }
    }
}

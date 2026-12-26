// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.IO.Compression;
using System.Linq;
using System.Text;
using Diesis.Second;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Calls whose argument has nearly the type that the function wants, beside calls that differ only a little
/// and are right. The answers are those of Lean itself, of the version whose rules the build has: the name of
/// each declaration begins with <c>accepted</c> or <c>refused</c>
/// (<c>tests/fixtures/edges/Arguments.lean</c>).
/// </summary>
/// <remarks>
/// Two types can have one text and other values, or be equal to a third type and not to each other. A call can
/// also be refused although it stands inside a type that Lean has accepted.
/// </remarks>
public abstract class ArgumentTypeAgreementTestsBase(ValueKernelClassGuard guard) : DualKernelTestBase(guard)
{
    private readonly string _dir = Directory.CreateTempSubdirectory("diesis-arguments-").FullName;

    protected override void DisposeCore() => Directory.Delete(_dir, recursive: true);

    internal static string Export(string fixture = "arguments")
    {
        string version = LeanProfile.Renovated ? "438" : LeanProfile.PartialStructureEta ? "437" : "436";
        using var reader = new StreamReader(new GZipStream(
            File.OpenRead(Path.Combine(AppContext.BaseDirectory, "fixtures", "edges", $"{fixture}-{version}.ndjson.gz")), CompressionMode.Decompress));
        return LeanProfile.Renovated ? reader.ReadToEnd() : ProfileFixtures.ForBuild(reader.ReadToEnd());
    }

    /// <summary>
    /// For each call its name and a file with this call and none of the others, or with those that Lean accepts
    /// before it.
    /// </summary>
    internal static List<(string Name, string Text)> Files(bool afterAccepted = false, string fixture = "arguments")
    {
        string[] lines = Export(fixture).Split('\n', StringSplitOptions.RemoveEmptyEntries);
        var names = new Dictionary<string, string>();
        var calls = new List<(int Line, string Name)>();
        for (int i = 0; i < lines.Length; i++)
        {
            using var row = System.Text.Json.JsonDocument.Parse(lines[i]);
            if (row.RootElement.TryGetProperty("str", out var part))
            {
                names[row.RootElement.GetProperty("in").GetRawText()] =
                    names.GetValueOrDefault(part.GetProperty("pre").GetRawText(), "") + "." + part.GetProperty("str").GetString();
            }
            else if (row.RootElement.TryGetProperty("def", out var definition) && names[definition.GetProperty("name").GetRawText()] is var name
                && (name.StartsWith(".accepted.", StringComparison.Ordinal) || name.StartsWith(".refused.", StringComparison.Ordinal)))
                calls.Add((i, name[1..]));
        }
        HashSet<int> all = [.. calls.Select(c => c.Line)];
        // The call itself comes last. All that it names stands before the first of the calls or between them.
        return [.. calls.Select(c => (c.Name, string.Concat(lines.Where((_, i) => !all.Contains(i))
            .Concat(calls.Where(o => afterAccepted && o != c && AcceptedByLean(o.Name)).Select(o => lines[o.Line]))
            .Append(lines[c.Line]).Select(l => l + "\n"))))];
    }

    // With the rules of 4.37 the first kernel accepts some that Lean refuses (docs/design.md, known differences). It
    // may refuse none that Lean accepts, and the second kernel keeps the others from being accepted.
    private static bool LeavesProofsAsWritten => LeanProfile.ProofMajorsAsWritten && !LeanProfile.Renovated;

    internal static bool AcceptedByLean(string name)
    {
        Assert.Matches("^(accepted|refused)[.]", name);
        return name.StartsWith("accepted.", StringComparison.Ordinal);
    }

    /// <summary>What is remembered of the calls before must not decide the last one.</summary>
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Each_call_is_judged_as_by_Lean(bool afterAccepted)
    {
        List<(string Name, string Text)> files = Files(afterAccepted);
        Assert.Equal(32, files.Count);
        AssertJudgedAsByLean(files);
    }

    /// <summary>
    /// Two calls of one definition with two proofs are equal by their arguments. What a recursor, a quotient's
    /// <c>lift</c> or a function in a record makes of them is not, if one of the two computes and the other is stuck
    /// (<c>tests/fixtures/edges/Computed.lean</c>).
    /// </summary>
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Data_computed_from_two_proofs_is_judged_as_by_Lean(bool afterAccepted)
    {
        List<(string Name, string Text)> files = Files(afterAccepted, "computed");
        Assert.Equal(244, files.Count);
        Assert.Equal(LeanProfile.Renovated ? 0 : LeanProfile.PartialStructureEta ? 50 : 70, files.Count(f => !AcceptedByLean(f.Name)));
        AssertJudgedAsByLean(files);
    }

    private void AssertJudgedAsByLean(List<(string Name, string Text)> files)
    {
        var wrong = new List<string>();
        string path = Path.Combine(_dir, "call.ndjson");
        foreach ((string name, string text) in files)
        {
            File.WriteAllText(path, text);
            (int exit, _, _) = Cli.RunWithKernel(UseValueChecker, "--check-export", path);
            if (AcceptedByLean(name) ? exit != 0 : LeavesProofsAsWritten ? exit == 0 : exit != 1) wrong.Add(string.Create(CultureInfo.InvariantCulture, $"{name}: exit {exit}"));
        }
        Assert.Empty(wrong);
    }

    /// <summary>One checker sees the calls in the order of the file, the refused ones too.</summary>
    [Theory]
    [InlineData("arguments", true)]
    [InlineData("arguments", false)]
    [InlineData("computed", true)]
    [InlineData("computed", false)]
    public void All_calls_in_one_file_are_judged_as_by_Lean(string fixture, bool maskProofArguments)
    {
        var refused = new List<string>();
        LeanCorePrelude.Load(Export(fixture), UseValueChecker, maskProofArguments, refused);
        IEnumerable<string> byLean = Files(fixture: fixture).Select(f => f.Name).Where(n => !AcceptedByLean(n));
        if (LeavesProofsAsWritten) Assert.Empty(refused.Except(byLean));
        else Assert.Equal(byLean, refused);
    }
}

public sealed class ArgumentTypeAgreementTests(ValueKernelClassGuard guard) : ArgumentTypeAgreementTestsBase(guard)
{
    protected override bool UseValueChecker => true;

    [Theory]
    [InlineData("arguments")]
    [InlineData("computed")]
    public void The_second_kernel_judges_each_call_as_Lean_does(string fixture)
    {
        var wrong = new List<string>();
        foreach ((string name, string text) in Files(fixture: fixture))
        {
            SecondAnswer answer = SecondKernel.Check(new MemoryStream(Encoding.UTF8.GetBytes(text)), true);
            if (answer.Verdict != (AcceptedByLean(name) ? SecondVerdict.Accepted : SecondVerdict.Rejected))
                wrong.Add($"{name}: {answer.Verdict} {answer.Declaration} {answer.Reason}");
        }
        Assert.Empty(wrong);
    }
}

public sealed class ArgumentTypeAgreementTests_TermKernel(ValueKernelClassGuard guard) : ArgumentTypeAgreementTestsBase(guard)
{
    protected override bool UseValueChecker => false;
}

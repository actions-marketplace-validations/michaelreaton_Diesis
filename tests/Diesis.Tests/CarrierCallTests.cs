// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Calls of one definition that differ in what it does not read, mostly in how the carrier type is
/// written, with a variable on one side and something else in its place on the other. Such calls
/// are unfolded without a try at equal arguments. That may change the way and never the answer.
/// </summary>
/// <remarks>
/// The fixture holds 126 theorems <c>D (left) → D (right)</c>, proved by the identity, each
/// after the same constants. Lean 4.38.0-rc1 answered every one of them: 74 are accepted, among
/// them a variable against its own eta expansion and against the element of a one-element type, and
/// 52 are refused.
/// Only 4.38 leaves these arguments uncompared, and only its reader knows the form of the file, so the
/// project file leaves this class out of the builds for the versions before it.
/// </remarks>
public abstract class CarrierCallTestsBase(ValueKernelClassGuard guard) : DualKernelTestBase(guard)
{
    private readonly string _dir = Directory.CreateTempSubdirectory("diesis-carriers-").FullName;

    protected override void DisposeCore() => Directory.Delete(_dir, recursive: true);

    [Fact]
    public void The_answer_is_the_one_of_Lean()
    {
        string[] parts = ProfileFixtures.Read438("carrier-calls").Split("\n== ");
        Assert.Equal(127, parts.Length);
        var wrong = new List<string>();
        int accepted = 0;
        for (int i = 1; i < parts.Length; i++)
        {
            int end = parts[i].IndexOf('\n', StringComparison.Ordinal);
            string title = parts[i][..end];
            string path = Path.Combine(_dir, "case.ndjson");
            File.WriteAllText(path, parts[0] + parts[i][end..].TrimEnd('\n') + "\n");
            (int exit, _, _) = Cli.RunWithKernel(UseValueChecker, "--check-export", path);
            bool equal = title.StartsWith("equal ", StringComparison.Ordinal);
            if (equal) accepted++;
            if (exit != (equal ? 0 : 1)) wrong.Add($"{title}: exit {exit}");
        }

        Assert.Empty(wrong);
        Assert.Equal(74, accepted);
    }
}

public sealed class CarrierCallTests(ValueKernelClassGuard guard) : CarrierCallTestsBase(guard)
{
    protected override bool UseValueChecker => true;
}

public sealed class CarrierCallTests_TermKernel(ValueKernelClassGuard guard) : CarrierCallTestsBase(guard)
{
    protected override bool UseValueChecker => false;
}

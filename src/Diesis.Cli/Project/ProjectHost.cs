// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using Diesis.Cli.Compare;
using Diesis.Load;

namespace Diesis.Cli.Project;

/// <summary>The kernel's check of a project's declarations, which come from memory, and what it found.</summary>
/// <param name="inspect">Called with the file and the checker that accepted every declaration in it.</param>
/// <param name="secondLimit">How many seconds of processor time the second kernel may take.</param>
/// <param name="stop">A request to end the check without an answer, or null when nobody makes one.</param>
/// <param name="waiting">Where somebody who waits reads that the first kernel is done, or null.</param>
internal sealed class ProjectHost(ExportInMemory export, TextWriter report, Action<ExportFile, TypeChecker> inspect, double secondLimit, CheckCancellation? stop = null, TextWriter? waiting = null)
    : CheckHost(secondLimit)
{
    /// <summary>For the tests: what the second kernel reads in place of the export.</summary>
    internal static Func<Stream, Stream>? SecondReadsForTesting { get; set; }

    public override TextWriter Out => report;

    public override TextWriter Error => report;

    public override CheckCancellation? Stop => stop;

    public override bool WantsReport => report != TextWriter.Null;

    // The answer is about the project, so nothing in the environment may change what is checked.
    public override string? Setting(string variable) => null;

    public override PartialCheck Part { get; } = new(export.OpenRead, vouched: null);

    public override (Func<Stream> Open, long Bytes)? WholeText => (() => SecondReadsForTesting is { } other ? other(export.OpenRead()) : export.OpenRead(), export.Length);

    /// <summary>Whether a second kernel came to the same verdict.</summary>
    public bool CheckedTwice { get; private set; }

    /// <summary>What it said, or why it said nothing. Null when nobody asked it.</summary>
    public string? SecondOpinion { get; private set; }

    /// <summary>The declaration on which the two kernels differ, if one is named, and what each says. Null when they do not differ.</summary>
    public (string? Declaration, string Reason)? Contradiction { get; private set; }

    /// <summary>The declarations that were rejected or could not be finished, in the order of the check.</summary>
    public List<(string Declaration, string Reason)> Problems { get; } = [];

    public string? ReaderProblem { get; private set; }

    public bool WasAccepted { get; private set; }

    public override void Problem(string declaration, string reason)
    {
        // A check on several threads that did not accept is done again on one, and tells the same again.
        if (!Problems.Exists(problem => problem.Declaration == declaration)) Problems.Add((declaration, reason));
    }

    public override void First(string verdict, string atMost)
    {
        base.First(verdict, atMost);
        waiting?.WriteLine($"First kernel: {verdict}. A second one looks at it now, {atMost}.");
    }

    public override void Second(bool confirmed, string said)
    {
        base.Second(confirmed, said);
        (CheckedTwice, SecondOpinion) = (confirmed, said);
    }

    public override void Disagreement(string? declaration, string reason)
        => (Contradiction, SecondOpinion) = ((declaration, reason), reason);

    public override void Unreadable(ExportFormatException problem) => ReaderProblem = problem.Message;

    public override void Accepted(ExportFile file, TypeChecker checker, IResourceBudget? budget)
    {
        inspect(file, checker);
        WasAccepted = true;
    }
}

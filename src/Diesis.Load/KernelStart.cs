// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Threading;

namespace Diesis.Load;

/// <summary>What a program asks before it reads a file.</summary>
/// <remarks>
/// The command-line tool asks first of all, to end with a line about it. Whatever checks a file on behalf of
/// another program, the library among them, comes to the same driver, and that asks too.
/// </remarks>
internal static class KernelStart
{
    // The answer cannot change while the program runs.
    private static readonly string? FoundAtStart = ArrayStarts.AreAsExpected() ? null : ArrayStarts.Wrong;

    /// <summary>A fault that a test pretends, for what it starts itself. Nothing else sets it.</summary>
    internal static AsyncLocal<string?> Pretended { get; } = new();

    /// <summary>Why this program must not check anything on this runtime, or null.</summary>
    internal static string? Fault() => FoundAtStart ?? Pretended.Value;

    /// <summary>Ends whatever wants to check something on a runtime that this program does not fit.</summary>
    internal static void Require()
    {
        if (Fault() is { } fault) throw new InvalidOperationException(fault);
    }
}

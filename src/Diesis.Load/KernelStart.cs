// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

namespace Diesis.Load;

/// <summary>What a program asks once before it reads a file.</summary>
internal static class KernelStart
{
    /// <summary>Why this program must not check anything on this runtime, or null.</summary>
    internal static string? Fault() => ArrayStarts.AreAsExpected() ? null : ArrayStarts.Wrong;
}

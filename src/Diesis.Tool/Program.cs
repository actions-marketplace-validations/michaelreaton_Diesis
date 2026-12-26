// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;

namespace Diesis.Tool;

/// <summary>
/// <c>diesis</c> for every supported version of Lean: picks the kernel for the file or the project and runs it.
/// </summary>
/// <remarks>
/// <c>--lean VERSION</c> says which kernel to take, whatever the file says. Someone who checks exports from others can so
/// make sure that the file does not choose the rules it is checked by.
/// </remarks>
public static class Program
{
    /// <summary>The kernel for a command that is about no Lean at all, and for a version nobody here knows: it says so.</summary>
    private const string Usual = "4.36.0";

    private const int ExitUsage = 64, ExitInternalError = 70;

    public static int Main(string[] args)
    {
        ArgumentNullException.ThrowIfNull(args);
        string kernels = Path.Combine(AppContext.BaseDirectory, "kernels");
        if (!Directory.Exists(kernels))
        {
            Console.Error.WriteLine($"diesis: this installation has no kernels in {kernels}");
            return ExitInternalError;
        }
        List<string> versions = [.. Directory.EnumerateDirectories(kernels).Select(folder => Path.GetFileName(folder)).Order(StringComparer.Ordinal)];

        string? version;
        int at = Array.IndexOf(args, "--lean");
        if (at >= 0)
        {
            version = at + 1 < args.Length ? KernelFor(args[at + 1]) : null;
            if (version is null || !versions.Contains(version))
            {
                Console.Error.WriteLine($"diesis: --lean needs one of 4.35.0, {string.Join(", ", versions)}");
                return ExitUsage;
            }
            args = [.. args[..at], .. args[(at + 2)..]];
        }
        else
        {
            version = LeanInUse.Of(args, Environment.CurrentDirectory, Environment.GetEnvironmentVariable) is { } used ? KernelFor(used) : Usual;
            if (!versions.Contains(version)) version = Usual;
        }
        return KernelContext.Run(Path.Combine(kernels, version), args);
    }

    // Lean 4.35.0 and 4.36.0 have the same rules, and one kernel.
    private static string KernelFor(string lean) => lean == "4.35.0" ? "4.36.0" : lean;
}

// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Diagnostics;
using System.IO;
using System.Threading;

namespace Diesis.Largo;

/// <summary>Reads files that lean4export has written, and checks them. The exit status is 0 for accepted, 1 for rejected and 2 for declined, the greatest one if there is more than one file.</summary>
public static class Program
{
    private const string Usage = """
        usage: Diesis.Largo.Checker [--facts N] [--declarations N] [--trees] FILE...

          --facts N          decline a file that needs more facts than this, or has more values; the basic declarations count too
          --declarations N   stop after so many declarations, the basic ones counted
          --trees            the files hold trees, not what lean4export writes
        """;

    public static int Main(string[] arguments)
    {
        int status = 64;
        // The search calls itself once for each part of a program, and programs call each other.
        var thread = new Thread(() => status = Run(arguments), 1 << 30);
        thread.Start();
        thread.Join();
        return status;
    }

    private static int Run(string[] arguments)
    {
        int status = 0;
        long facts = long.MaxValue;
        int declarations = int.MaxValue;
        bool trees = false;
        int files = 0;
        for (int i = 0; i < arguments.Length; i++)
        {
            if (arguments[i] == "--facts" && i + 1 < arguments.Length) facts = long.Parse(arguments[++i]);
            else if (arguments[i] == "--declarations" && i + 1 < arguments.Length) declarations = int.Parse(arguments[++i]);
            else if (arguments[i] == "--trees") trees = true;
            else
            {
                files++;
                long begin = Stopwatch.GetTimestamp();
                var checker = new Checker(AppContext.BaseDirectory) { MostFacts = facts, MostDeclarations = declarations };
                Verdict verdict = checker.Check(arguments[i], trees);
                Console.WriteLine($"{Path.GetFileName(arguments[i])}\t{verdict.ToString().ToLowerInvariant()}\t{checker.Declarations} declarations\t{checker.Facts} facts\t{Stopwatch.GetElapsedTime(begin).TotalMilliseconds:F0} ms\t{checker.Reason}");
                status = Math.Max(status, (int)verdict);
            }
        }
        if (files > 0) return status;
        Console.Error.WriteLine(Usage);
        return 64;
    }
}

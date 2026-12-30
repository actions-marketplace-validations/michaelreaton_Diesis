// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.IO;
using System.Linq;
using System.Runtime.CompilerServices;
using System.Threading;

namespace Diesis.Proving.Agreement;

/// <summary>
/// For each method of an assembly that has a model: makes inputs, runs the method and follows the model, and compares the result, the exception and what was written. Nobody writes a test for that.
/// <c>check ASSEMBLY REPORT PART PARTS [INPUTS]</c> adds one line for each method to the report, and goes on where an earlier run of the same part has ended, also when a method took the process with it.
/// <c>sum REPORT...</c> counts.
/// </summary>
internal static class Program
{
    /// <summary>
    /// An object that a method makes can have a finalizer that calls native code, and it would run while another method is looked at. The finalizer of this one waits until the check is over, so no other one runs in this process. The runtime waits for a finalizer when a process ends, unless the finalizer itself ends it.
    /// </summary>
    private sealed class HoldsFinalizersBack
    {
        ~HoldsFinalizersBack()
        {
            s_isOver.Wait();
            Environment.Exit(s_status);
        }
    }

    private static readonly ManualResetEventSlim s_isOver = new();
    private static int s_status;

    [MethodImpl(MethodImplOptions.NoInlining)]
    private static void Leave() => _ = new HoldsFinalizersBack();

    private static int End(int status)
    {
        s_status = status;
        s_isOver.Set();
        Thread.Sleep(Timeout.Infinite);
        return status;
    }

    private static int Main(string[] args)
    {
        if (args is ["sum", .. string[] reports])
        {
            Report.Sum(reports, Console.Out);
            return 0;
        }
        if (args is not ["check", string assembly, string report, string part, string parts, ..])
        {
            Console.Error.WriteLine("check ASSEMBLY REPORT PART PARTS [INPUTS], or sum REPORT...");
            return 2;
        }
        Leave();
        GC.Collect();
        Exception? problem = null;
        bool isDone = false;
        // The models of long methods, and methods that call themselves, need more than an ordinary stack.
        var thread = new Thread(() =>
        {
            try
            {
                string? only = Environment.GetEnvironmentVariable("AGREEMENT_ONLY");
                var check = new LibraryCheck(Path.GetFullPath(assembly), report, args.Length > 5 ? int.Parse(args[5], System.Globalization.CultureInfo.InvariantCulture) : 200, only) { TellsCalls = only is not null };
                isDone = check.Run(int.Parse(part, System.Globalization.CultureInfo.InvariantCulture), int.Parse(parts, System.Globalization.CultureInfo.InvariantCulture));
            }
            catch (Exception e)
            {
                problem = e;
            }
        }, 512 << 20);
        thread.Start();
        thread.Join();
        if (problem is null) return End(isDone ? 0 : 3);
        Console.Error.WriteLine(problem is InvalidDataException ? problem.Message : problem.ToString());
        return End(1);
    }
}

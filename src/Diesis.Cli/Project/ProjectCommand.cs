// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Text;

namespace Diesis.Cli.Project;

/// <summary>
/// <c>diesis</c> without a file, in the folder of a built Lean project: checks its theorems and
/// answers in one line, or says first what stands against them.
/// </summary>
internal static class ProjectCommand
{
    public const string Usage =
        "usage: diesis [MODULE|FILE.lean]... [--all] [--json FILE|-] [--jobs N|auto] [--memory-limit BYTES] [--second off|N|all] [--verbose]\n" +
        "       in the folder of a built Lean project";

    private sealed record Options(List<string> Modules, bool All, bool Verbose, string? JsonPath, int Jobs, long? MemoryLimit, double Second);

    /// <summary>Whether a command line is one of this command. The others begin with an option of their own.</summary>
    public static bool Takes(string[] args)
        => args.Length == 0 || !args[0].StartsWith('-') || args[0] is "--all" or "--json" or "--jobs" or "--memory-limit" or "--second" or "--verbose";

    /// <param name="usage">Prints how to call Diesis, for a call outside of any project.</param>
    public static int Run(string[] args, Func<string, Func<int>, int> guarded, Action usage)
    {
        if (Parse(args) is not { } options)
        {
            Console.Error.WriteLine(Usage);
            return CheckExport.ExitUsage;
        }

        string folder = Environment.CurrentDirectory;
        Answer? answer = null;
        bool outside = false;
        int exit = guarded(folder, () =>
        {
            if (LeanProject.Find(folder, Environment.GetEnvironmentVariable) is not { } project)
            {
                outside = true;
                return CheckExport.ExitUsage;
            }
            if (!ResourceGuard.TryEnter(Console.Error, out IResourceBudget? budget, options.MemoryLimit)) return ResourceGuard.ResourceLimitExitCode;
            TextWriter report = options.Verbose ? options.JsonPath == "-" ? Console.Error : Console.Out : TextWriter.Null;
            answer = ProjectCheck.Run(project, new ProjectRequest(options.Modules, options.Jobs, budget, report) 
            {
                SecondLimit = options.Second,
                // For a person at a terminal. A program that reads the answer gets nothing but the answer.
                Waiting = options.Verbose || Console.IsErrorRedirected ? null : Console.Error,
            });
            return answer.ExitCode;
        });
        if (outside)
        {
            Console.Error.WriteLine("diesis: there is no Lean project (a folder with a lakefile) here or above.");
            usage();
            return exit;
        }

        // The JSON goes first, so that no verdict is printed for a run whose report was lost.
        answer ??= new Answer { ExitCode = exit, Summary = "The run ended without a verdict; the messages above say why." };
        if (options.JsonPath is { } path)
        {
            int written = guarded(path, () =>
            {
                var json = new MemoryStream();
                answer.WriteJson(json);
                json.WriteByte((byte)'\n');
                if (path == "-") Console.Out.Write(Encoding.UTF8.GetString(json.GetBuffer(), 0, (int)json.Length));
                else File.WriteAllBytes(path, json.ToArray());
                return CheckExport.ExitAccepted;
            });
            if (written != CheckExport.ExitAccepted) return written;
        }
        if (options.JsonPath != "-") Console.Out.Write(answer.ToText(options.All));
        Console.Out.Flush();
        return exit;
    }

    private static Options? Parse(string[] args)
    {
        var modules = new List<string>();
        bool all = false, verbose = false;
        string? json = null;
        int jobs = 1;
        long? memory = null;
        double second = SecondOpinion.UsualLimit;
        for (int i = 0; i < args.Length; i++)
        {
            string arg = args[i];
            switch (arg)
            {
                case "--all": all = true; continue;
                case "--verbose": verbose = true; continue;
                case var name when !name.StartsWith('-'):
                    modules.Add(name);
                    continue;
                case "--json" or "--jobs" or "--memory-limit" or "--second": break;
                default: return Fail($"unknown option {arg}");
            }
            if (++i == args.Length) return Fail($"{arg} needs a value");
            switch (arg)
            {
                case "--json": json = args[i]; break;
                case "--jobs" when CheckExport.ParseJobs(args[i]) is { } parsed: jobs = parsed; break;
                case "--memory-limit" when long.TryParse(args[i], out long bytes) && bytes > 0: memory = bytes; break;
                case "--second" when SecondOpinion.ParseLimit(args[i]) is { } limit: second = limit; break;
                default: return Fail($"{arg} cannot be '{args[i]}'");
            }
        }
        return new Options(modules, all, verbose, json, jobs, memory, second);

        static Options? Fail(string reason)
        {
            Console.Error.WriteLine($"diesis: {reason}");
            return null;
        }
    }
}

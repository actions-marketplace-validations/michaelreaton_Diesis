// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.IO;
using System.Reflection;

namespace Diesis.Cli.Server;

/// <summary><c>diesis mcp</c>: serves <see cref="ProjectTools"/> to an AI agent over standard input and output.</summary>
internal static class ServerCommand
{
    public const string Usage = "       diesis mcp [FOLDER] [--jobs N|auto]   (a Model Context Protocol server for AI agents)";

    public static bool Takes(string[] args) => args.Length > 0 && args[0] == "mcp";

    public static int Run(ReadOnlySpan<string> args)
    {
        string? folder = null;
        int jobs = 1;
        for (int i = 0; i < args.Length; i++)
        {
            if (args[i] == "--jobs" && i + 1 < args.Length && CheckExport.ParseJobs(args[i + 1]) is { } parsed)
            {
                jobs = parsed;
                i++;
            }
            else if (!args[i].StartsWith('-') && folder is null)
            {
                folder = args[i];
            }
            else
            {
                Console.Error.WriteLine("usage:" + Usage[6..]);
                return CheckExport.ExitUsage;
            }
        }
        folder = Path.GetFullPath(folder ?? Environment.CurrentDirectory);

        using Stream input = Console.OpenStandardInput(), output = Console.OpenStandardOutput();
        // Standard output carries messages of the protocol alone, whatever a part of the check may say.
        Console.SetOut(Console.Error);
        var tools = new ProjectTools(folder, Environment.GetEnvironmentVariable, jobs);
        string version = typeof(ServerCommand).Assembly.GetCustomAttribute<AssemblyInformationalVersionAttribute>()?.InformationalVersion.Split('+')[0] ?? "0";
        new ToolServer(tools.All, ProjectTools.Instructions, version).Run(input, output);
        return CheckExport.ExitAccepted;
    }
}

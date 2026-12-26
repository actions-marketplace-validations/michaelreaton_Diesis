// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.IO;
using System.Linq;
using System.Text.RegularExpressions;

namespace Diesis.LeanAgreement;

/// <summary>An installed Lean: it exports the samples and judges the files. Nothing has to be built.</summary>
internal sealed partial class LeanInstallation(string directory)
{
    /// <summary>A directory with bin/lean in it, or a version that elan has installed.</summary>
    public static LeanInstallation Find(string directoryOrVersion)
    {
        string home = Environment.GetEnvironmentVariable("ELAN_HOME")
            ?? Path.Combine(Environment.GetFolderPath(Environment.SpecialFolder.UserProfile), ".elan");
        string directory = Directory.Exists(directoryOrVersion) ? directoryOrVersion
            : Path.Combine(home, "toolchains", "leanprover--lean4---v" + directoryOrVersion);
        return Directory.Exists(Path.Combine(directory, "bin")) ? new(Path.GetFullPath(directory))
            : throw new DirectoryNotFoundException($"There is no Lean in {directory}. Give its directory, or a version that elan has installed.");
    }

    public static string JudgePath => Path.Combine(AppContext.BaseDirectory, "Judge.lean");

    public Process Start(string program, IEnumerable<string> arguments, string? alsoFrom = null)
        => Comparison.Start(Path.Combine(directory, "bin", program), arguments, info =>
        {
            string library = Path.Combine(directory, "lib", "lean");
            // leanexport asks the first `lean` on the path where its library is.
            info.Environment["PATH"] = Path.Combine(directory, "bin") + Path.PathSeparator + Environment.GetEnvironmentVariable("PATH");
            info.Environment["LEAN_PATH"] = alsoFrom is null ? library : alsoFrom + Path.PathSeparator + library;
            info.WorkingDirectory = alsoFrom ?? AppContext.BaseDirectory;
        });

    /// <summary>Compiles Samples.lean in the given empty directory and exports what it declares.</summary>
    public ExportFile ExportSamples(string scratch)
    {
        string source = File.ReadAllText(Path.Combine(AppContext.BaseDirectory, "Samples.lean"));
        File.WriteAllText(Path.Combine(scratch, "Samples.lean"), source);
        Run("lean", ["-o", "Samples.olean", "Samples.lean"], scratch);
        return ExportFile.Read(Run("leanexport",
            ["Samples", "--", .. Declared().Matches(source).Select(static match => "Sample." + match.Groups[1].Value)], scratch));
    }

    private string Run(string program, IEnumerable<string> arguments, string scratch)
    {
        using Process process = Start(program, arguments, scratch);
        process.StandardInput.Close();
        var errors = process.StandardError.ReadToEndAsync();
        string output = process.StandardOutput.ReadToEnd();
        process.WaitForExit();
        return process.ExitCode == 0 ? output : throw new InvalidOperationException($"{program} failed: {output}{errors.Result}");
    }

    [GeneratedRegex(@"^(?:noncomputable )?(?:inductive|structure|def|theorem|abbrev|opaque|axiom) (\S+)", RegexOptions.Multiline)]
    private static partial Regex Declared();
}

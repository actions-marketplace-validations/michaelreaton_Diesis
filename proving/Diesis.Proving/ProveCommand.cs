// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.ComponentModel;
using System.Diagnostics;
using System.IO;
using System.IO.Compression;
using System.Linq;
using System.Threading;
using System.Threading.Tasks;
using Diesis.Cli;
using Diesis.Cli.Compare;

namespace Diesis.Proving;

/// <summary>
/// From a folder with finished proofs to what a test project needs: Lean builds the folder, the finished theorems about compiled code go into one file, the kernels
/// check it, and the tests are printed.
/// </summary>
/// <remarks>Lean only says which theorems there are. That they are proved is what the kernels say, about the file.</remarks>
internal static class ProveCommand
{
    public const string Usage = "       diesis --prove <folder> [<Theorem>...]";

    public static int Run(ReadOnlySpan<string> args, Func<string, Func<int>, int> guarded)
    {
        if (args.Length == 0 || args.ToArray().Any(static a => a.Length == 0 || a.StartsWith("--", StringComparison.Ordinal)))
        {
            Console.Error.WriteLine("usage:" + Usage[6..]);
            return CheckExport.ExitUsage;
        }
        var folder = new ProofFolder(args[0]);
        string[] wanted = args[1..].ToArray();
        return guarded(args[0], () => Run(folder, wanted));
    }

    private static int Run(ProofFolder folder, string[] wanted)
    {
        if (!File.Exists(folder.ModelFile))
            return Refuse($"{folder.Path} has no models. Write them with: diesis --model YourProject.dll Your.Type.Method --out {folder.Path} --start YourProofs.lean");
        folder.WriteProject();
        if (folder.LeanVersion is { } version && version != LeanProfile.Version && !(version == "4.35.0" && LeanProfile.Version == "4.36.0"))
            return Refuse($"{folder.In("lean-toolchain")} asks for Lean {version}, and this diesis is for {LeanProfile.Version}. Run: diesis --lean {version} --prove {folder.Path}");
        IReadOnlyList<string> modules = folder.Proofs;
        if (modules.Count == 0)
            return Refuse($"{folder.Path} has no file with proofs. `diesis --model ... --out {folder.Path} --start YourProofs.lean` writes one with an open theorem for each method that you name.");

        if (Lean(folder, ["build"], Console.Error.WriteLine) is not { } built) return CheckExport.ExitRefused;
        if (built != 0) return Refuse($"Lean does not accept the proofs yet. The first error above says where. When it does, run this again: diesis --prove {folder.Path}");

        string work = folder.In(Path.Combine(".lake", "diesis"));
        Directory.CreateDirectory(work);
        string list = Path.Combine(work, "List.lean");
        File.WriteAllText(list, TheoremList(modules));
        var lines = new List<string>();
        if (Lean(folder, ["env", "lean", Path.GetFullPath(list)], lines.Add) is not 0)
        {
            lines.ForEach(static l => Console.Error.WriteLine(SafeText.Of(l)));
            return Refuse("Lean could not say which theorems there are.");
        }
        (string Name, string[] Open)[] all = [.. lines.Where(static l => l.StartsWith("theorem ", StringComparison.Ordinal)).Select(static l => l.Split(' ', StringSplitOptions.RemoveEmptyEntries)).Select(static w => (w[1], w[2..]))];
        int refused = 0;
        foreach (string name in wanted.Except(all.Select(static t => t.Name)))
        {
            Console.Error.WriteLine(SafeText.Of($"There is no theorem {name} whose statement names a model."));
            refused++;
        }
        var finished = new List<string>();
        foreach ((string name, string[] open) in all.Where(t => wanted.Length == 0 || wanted.Contains(t.Name)))
        {
            if (open.Length == 0) finished.Add(name);
            else
            {
                Console.Error.WriteLine(SafeText.Of(open.Contains("sorryAx") ? $"{name} is not finished: it has a `sorry`. It is left out." : $"{name} rests on {string.Join(", ", open)}, which nothing proves. It is left out."));
                refused++;
            }
        }
        if (finished.Count == 0) return Refuse($"No theorem about a model is finished, so {folder.ProofFile} was not written.");

        string made = Path.Combine(work, ProofFolder.ProofFileName);
        if (!Export(folder, modules, finished, made)) return Refuse("leanexport could not write the proofs.");
        Console.Error.WriteLine("Lean is done. Both kernels of Diesis check the file now, which can take a minute for a large one.");
        (ProvedCode? proof, string reason) = ProofFile.Check(made, Path.Combine(work, SecondOpinions.Folder));
        if (proof is null)
        {
            Console.Error.WriteLine(SafeText.Of($"The kernel does not accept the proofs, although Lean does. {reason}"));
            return CheckExport.ExitRejected;
        }
        // Only now, so that a test project never has a file that was not checked.
        File.Move(made, folder.ProofFile, overwrite: true);
        if (wanted.Length > 0) ClaimsCommand.Write(proof, finished);
        else ClaimsCommand.WriteResults(proof, finished);
        Console.Error.WriteLine(SafeText.Of($"{finished.Count} {(finished.Count == 1 ? "theorem" : "theorems")} in {folder.ProofFile}. {proof.CheckedBy}"));
        foreach (string line in Next(folder).Split('\n')) Console.Error.WriteLine(SafeText.Of(line));
        return refused == 0 ? CheckExport.ExitAccepted : CheckExport.ExitRefused;
    }

    /// <summary>What is left to do, by what the folder above looks like.</summary>
    private static string Next(ProofFolder folder)
    {
        string whole = Path.TrimEndingDirectorySeparator(Path.GetFullPath(folder.Path));
        string package = LeanProfile.Version == "4.36.0" ? "Diesis.Proving" : "Diesis.Proving.Lean." + LeanProfile.Version;
        string? project = Path.GetDirectoryName(whole) is { } above ? Directory.EnumerateFiles(above, "*.csproj").Order(StringComparer.Ordinal).FirstOrDefault() : null;
        string paste = "Paste the tests above into the test project, name the old test in Otherwise, and run it with dotnet test.";
        if (Path.GetFileName(whole) != "Proofs" || project is null)
            return $"{paste}\nThe package {package} finds the file by itself when it is Proofs/{ProofFolder.ProofFileName} in the folder of the test project. This one lies elsewhere: move the folder, or copy the file to the output and open it with CodeProofs.Open.";
        return File.ReadAllText(project).Contains(package + "\"", StringComparison.Ordinal) ? paste
            : $"{paste}\nThe test project needs the package first: dotnet add {Path.GetRelativePath(Environment.CurrentDirectory, project)} package {package}";
    }

    private static int Refuse(string text)
    {
        Console.Error.WriteLine(SafeText.Of(text));
        return CheckExport.ExitRefused;
    }

    /// <summary>A Lean file that names each theorem of some modules whose statement names a model, and the axioms beneath it that are not Lean's own three.</summary>
    private static string TheoremList(IReadOnlyList<string> modules) => $$"""
        {{string.Concat(modules.Select(static m => $"import {m}\n"))}}open Lean
        run_cmd do
          let env ← getEnv
          for m in [{{string.Join(", ", modules.Select(static m => "`" + m))}}] do
            let some i := env.getModuleIdx? m | continue
            for c in env.header.moduleData[i.toNat]!.constants do
              let .thmInfo t := c | continue
              if isPrivateName t.name || t.name.isInternalDetail then continue
              unless t.type.getUsedConstants.any (·.getRoot == `{{LeanNames.Models}}) do continue
              let open_ := (← Elab.Command.liftCoreM (collectAxioms t.name)).filter (· ∉ [``propext, ``Quot.sound, ``Classical.choice])
              IO.println s!"theorem {t.name} {" ".intercalate (open_.toList.map toString)}"

        """.ReplaceLineEndings("\n");

    private static bool Export(ProofFolder folder, IReadOnlyList<string> modules, List<string> theorems, string to)
    {
        using Process? process = Start(folder, ["env", "leanexport", .. modules, "--", .. theorems]);
        if (process is null) return false;
        Task<string> errors = process.StandardError.ReadToEndAsync();
        using (FileStream file = File.Create(to))
        using (var packed = new GZipStream(file, CompressionLevel.SmallestSize))
            process.StandardOutput.BaseStream.CopyTo(packed);
        process.WaitForExit();
        if (process.ExitCode != 0) Console.Error.WriteLine(SafeText.Of(errors.Result.Trim()));
        return process.ExitCode == 0;
    }

    /// <summary>Runs Lake and hands on each line. Null when there is no Lake here, which was said.</summary>
    /// <param name="folder">Where it runs.</param>
    /// <param name="arguments">What it is asked for.</param>
    /// <param name="line">Gets each line.</param>
    /// <param name="stop">Ends it, with everything that it has started.</param>
    internal static int? Lean(ProofFolder folder, IReadOnlyList<string> arguments, Action<string> line, CancellationToken stop = default)
    {
        using Process? process = Start(folder, arguments);
        if (process is null) return null;
        using CancellationTokenRegistration ending = stop.Register(() =>
        {
            try
            {
                process.Kill(entireProcessTree: true);
            }
            catch (Exception problem) when (problem is InvalidOperationException or Win32Exception)
            {
                // It has ended by itself.
            }
        });
        // Both end when the process does, also when it is ended.
        Task.WhenAll(Read(process.StandardError), Read(process.StandardOutput)).GetAwaiter().GetResult();
        process.WaitForExit();
        return process.ExitCode;

        async Task Read(StreamReader from)
        {
            while (await from.ReadLineAsync(CancellationToken.None).ConfigureAwait(false) is { } text)
                lock (line) line(text);
        }
    }

    private static Process? Start(ProofFolder folder, IReadOnlyList<string> arguments)
    {
        var start = new ProcessStartInfo("lake", arguments) { WorkingDirectory = folder.Path, RedirectStandardOutput = true, RedirectStandardError = true, UseShellExecute = false };
        // It would come before the folders that Lake finds.
        start.Environment.Remove("LEAN_PATH");
        try
        {
            return Process.Start(start);
        }
        catch (Win32Exception problem)
        {
            Console.Error.WriteLine(SafeText.Of($"Lean is needed to finish a proof, and `lake` did not start: {problem.Message}. Install elan (https://lean-lang.org/install), which brings Lean {LeanProfile.Version} by itself. "
                + "The tests need no Lean."));
            return null;
        }
    }
}

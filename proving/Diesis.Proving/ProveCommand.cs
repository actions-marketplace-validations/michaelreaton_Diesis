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
        foreach (string line in NotCounted(lines, wanted)) Console.Error.WriteLine(SafeText.Of(line));
        refused += wanted.Except(all.Select(static t => t.Name)).Count();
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

    /// <summary>Names the theorems that are finished or not, and get no test in any case. Nobody should believe that one of them was checked.</summary>
    /// <param name="lines">What Lean has said about the files, see <see cref="TheoremList"/>.</param>
    /// <param name="wanted">The theorems that were asked for. With none it is all of them.</param>
    internal static IEnumerable<string> NotCounted(IReadOnlyList<string> lines, string[] wanted)
    {
        string[][] all = [.. lines.Select(static l => l.Split(' ', StringSplitOptions.RemoveEmptyEntries)).Where(static w => w.Length > 1)];
        foreach (string name in wanted.Except(all.Select(static w => w[1]))) yield return $"There is no theorem {name} whose statement names a model.";
        string[][] asked = [.. all.Where(w => wanted.Length == 0 || wanted.Contains(w[1]))];
        foreach (string[] words in asked.Where(static w => w is ["through", _, _, ..]))
            yield return $"{words[1]} is not counted: its statement names no model itself, only {string.Join(", ", words[2..])}, which {(words.Length == 3 ? "leads" : "lead")} to one in the proof files. "
                + "Who reads the test would not see that, so write the name of the model in the statement.";
        foreach (string[] words in asked.Where(static w => w is ["private", _])) yield return $"{words[1]} is not counted: it is private.";
        string[] others = [.. asked.Where(static w => w is ["other", _]).Select(static w => w[1])];
        if (others.Length > 0) yield return $"Not counted, because {(others.Length == 1 ? "its statement names" : "their statements name")} no model: {string.Join(", ", others)}.";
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

    /// <summary>
    /// A Lean file that names each theorem that somebody has written in some modules. Behind <c>theorem</c> is one whose statement names a model, and the axioms beneath it that are not Lean's own three;
    /// behind <c>through</c> one whose statement names a model only by way of definitions in these modules, and these; behind <c>private</c> and <c>other</c> one that is private or that names no model.
    /// </summary>
    private static string TheoremList(IReadOnlyList<string> modules) => $$"""
        import Lean.Elab.Command
        {{string.Concat(modules.Select(static m => $"import {m}\n"))}}open Lean
        partial def leadsToModel (env : Environment) (isHere : Name → Bool) (c : Name) : StateM NameSet Bool := do
          if c.getRoot == `{{LeanNames.Models}} then return true
          if !isHere c || (← get).contains c then return false
          modify (·.insert c)
          let some i := env.find? c | return false
          i.getUsedConstantsAsSet.toList.anyM (leadsToModel env isHere)
        run_cmd do
          let env ← getEnv
          let here := [{{string.Join(", ", modules.Select(static m => "`" + m))}}].filterMap env.getModuleIdx?
          let isHere := fun c => (env.getModuleIdxFor? c).any here.contains
          for m in [{{string.Join(", ", modules.Select(static m => "`" + m))}}] do
            let some i := env.getModuleIdx? m | continue
            for c in env.header.moduleData[i.toNat]!.constants do
              let .thmInfo t := c | continue
              let name := (privateToUserName? t.name).getD t.name
              -- What Lean adds to a definition by itself has no place in the file, and what a structure says of its fields is no theorem of its own.
              if name.isInternalDetail || (← findDeclarationRanges? t.name).isNone || (env.getProjectionFnInfo? t.name).isSome then continue
              if isPrivateName t.name then IO.println s!"private {name}"; continue
              let used := t.type.getUsedConstants
              unless used.any (·.getRoot == `{{LeanNames.Models}}) do
                let through := used.filter fun c => (leadsToModel env isHere c |>.run {}).1
                IO.println (if through.isEmpty then s!"other {name}" else s!"through {name} {" ".intercalate (through.toList.map toString)}")
                continue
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
            catch (Exception problem) when (problem is InvalidOperationException or Win32Exception or AggregateException)
            {
                // It has ended by itself, or one that it has started cannot be ended.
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

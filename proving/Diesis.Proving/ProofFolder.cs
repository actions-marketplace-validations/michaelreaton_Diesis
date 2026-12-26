// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Text.RegularExpressions;

namespace Diesis.Proving;

/// <summary>
/// A folder with models and the proofs about them, as a whole Lean project: an editor and <c>lake build</c> find in it what they need, and elan fetches the right Lean.
/// </summary>
internal sealed partial class ProofFolder(string path)
{
    /// <summary>The name the package looks for in the folder <c>Proofs</c> of a test project.</summary>
    public const string ProofFileName = "proofs.ndjson.gz";

    private const string Models = "Compiled", ModelFrom = "-- of ";
    private const string Ours = "# Written by diesis, which keeps the list of files up to date. Take this line away, and it leaves the file as it is.";

    public string Path { get; } = path;

    public string ModelFile => In(Models + ".lean");

    public string ProofFile => In(ProofFileName);

    public string In(string name) => System.IO.Path.Combine(Path, name);

    /// <summary>The files that somebody has written here, by the names of their modules. What diesis writes itself is not among them.</summary>
    public IReadOnlyList<string> Proofs => !Directory.Exists(Path) ? [] :
        [.. Directory.EnumerateFiles(Path, "*.lean").Select(static f => System.IO.Path.GetFileNameWithoutExtension(f))
            .Where(static m => IsModule(m) && m != Models && !CodeModels.LibraryFiles.Contains(m + ".lean")).Order(StringComparer.Ordinal)];

    /// <summary>The Lean version that the folder asks for, or null when it does not say.</summary>
    public string? LeanVersion => File.Exists(In("lean-toolchain")) ? File.ReadAllText(In("lean-toolchain")).Trim().Split(':')[^1].TrimStart('v') : null;

    /// <summary>Whether a file of this name can be imported without quotes.</summary>
    public static bool IsModule(string name) => Module().IsMatch(name);

    /// <summary>What <c>--model</c> was asked for when it wrote the models that are here, one name in a line.</summary>
    public IReadOnlyList<string> Modeled => !File.Exists(ModelFile) ? [] :
        [.. File.ReadLines(ModelFile).TakeWhile(static l => l.StartsWith("--", StringComparison.Ordinal)).Where(static l => l.StartsWith(ModelFrom, StringComparison.Ordinal)).Select(static l => l[ModelFrom.Length..])];

    /// <summary>Writes the models and the library, with the names they were asked by.</summary>
    public void WriteModels(string text, IEnumerable<string> names)
    {
        Directory.CreateDirectory(Path);
        foreach (string file in CodeModels.LibraryFiles) File.WriteAllText(In(file), CodeModels.LibraryFile(file));
        int first = text.IndexOf('\n', StringComparison.Ordinal) + 1;
        File.WriteAllText(ModelFile, text[..first] + string.Concat(names.Select(static n => ModelFrom + n + "\n")) + text[first..]);
    }

    /// <summary>Writes what makes the folder a Lean project. What somebody has written in its place stays.</summary>
    public void WriteProject()
    {
        WriteIfMissing("lean-toolchain", $"leanprover/lean4:v{LeanProfile.Version}\n");
        WriteIfMissing(".gitignore", "/.lake/\n");
        string lakefile = In("lakefile.toml");
        if (File.Exists(In("lakefile.lean")) || (File.Exists(lakefile) && File.ReadLines(lakefile).FirstOrDefault() != Ours)) return;
        // Two libraries: Lake builds the proofs, and of the files of Diesis only what they import. All of these would take a minute.
        string text = $"""
            {Ours}
            name = "proofs"
            defaultTargets = ["Proofs"]

            [[lean_lib]]
            name = "Library"
            roots = [{Quoted(CodeModels.LibraryFiles.Select(static f => System.IO.Path.GetFileNameWithoutExtension(f)))}]

            [[lean_lib]]
            name = "Proofs"
            roots = [{Quoted(Proofs.Prepend(Models))}]

            """.ReplaceLineEndings("\n");
        // Lake builds everything again after a change of its file.
        if (!File.Exists(lakefile) || File.ReadAllText(lakefile) != text) File.WriteAllText(lakefile, text);
    }

    private static string Quoted(IEnumerable<string> modules) => string.Join(", ", modules.Select(static m => $"\"{m}\""));

    private void WriteIfMissing(string name, string text)
    {
        if (!File.Exists(In(name))) File.WriteAllText(In(name), text);
    }

    [GeneratedRegex("^[A-Za-z_][A-Za-z0-9_]*$")]
    private static partial Regex Module();
}

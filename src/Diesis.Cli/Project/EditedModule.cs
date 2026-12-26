// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using Diesis.Load.Compiled;

namespace Diesis.Cli.Project;

/// <summary>A module of the project, or of a package that is edited beside it: its source and what Lake says about its compiled form.</summary>
internal sealed class EditedModule
{
    private EditedModule(string name, string compiled, bool own)
    {
        Name = name;
        Compiled = compiled;
        Own = own;
    }

    public string Name { get; }

    /// <summary>The path of its <c>.olean</c>.</summary>
    public string Compiled { get; }

    /// <summary>Whether it is the project's own, and no other package's.</summary>
    public bool Own { get; }

    /// <summary>The path of its source file, or null when there is none any more.</summary>
    public string? Source { get; private set; }

    /// <summary>The folder its library's sources begin in.</summary>
    public string? SourceRoot { get; private set; }

    public string Text { get; private set; } = "";

    public BuildRecord? Record { get; private set; }

    /// <summary>Why the compiled form cannot be taken for the source, or null.</summary>
    public Finding? Problem { get; private set; }

    /// <summary>All compiled modules in a folder.</summary>
    /// <param name="package">The folder of the package they belong to.</param>
    /// <param name="shown">Writes a path as the answer shows it.</param>
    public static IEnumerable<EditedModule> In(string compiledFolder, string package, bool own, Func<string, string> shown)
    {
        var all = new EnumerationOptions { RecurseSubdirectories = true, AttributesToSkip = 0, IgnoreInaccessible = false };
        foreach (string path in Directory.EnumerateFiles(compiledFolder, "*.olean", all).Order(StringComparer.Ordinal))
        {
            string relative = Path.ChangeExtension(Path.GetRelativePath(compiledFolder, path), null);
            string[] parts = relative.Split(Path.DirectorySeparatorChar);
            var module = new EditedModule(string.Join('.', parts), path, own);
            module.Read(package, parts, shown);
            yield return module;
        }
    }

    private void Read(string package, string[] parts, Func<string, string> shown)
    {
        string recordPath = Path.ChangeExtension(Compiled, ".trace");
        if (!File.Exists(recordPath))
        {
            Problem = new Finding(FindingKind.CompiledFile, $"{Name} was compiled without Lake's record of it, so nothing says from which text", File: shown(Compiled));
            Source = SourceBeside(package, parts);
            return;
        }
        try
        {
            Record = BuildRecord.Read(recordPath);
            if (Record.SourcePath.Length == 0) throw new InvalidDataException("it does not say from which source file the module was compiled");
        }
        catch (InvalidDataException ex)
        {
            Problem = new Finding(FindingKind.CompiledFile, $"Lake's record of {Name} cannot be read: {ex.Message}", File: shown(recordPath));
            return;
        }

        Source = SourceIn(package, Record.SourcePath, parts.Length);
        if (Source is null) return;
        string root = Source;
        for (int i = 0; i < parts.Length; i++) root = Path.GetDirectoryName(root) ?? root;
        SourceRoot = root;
        byte[] source = File.ReadAllBytes(Source);
        if (LeanHash.OfTextFile(source) != Record.SourceHash)
            Problem = new Finding(FindingKind.SourceChanged, $"{Name} was changed after it was compiled", File: shown(Source));
        Text = System.Text.Encoding.UTF8.GetString(source);
    }

    // The record has the path the file had when it was compiled. The project may have been moved or
    // copied since, and then a file at the old path is another project's. So the file is
    // looked for in this package, by the end of the path.
    private static string? SourceIn(string package, string recorded, int parts)
    {
        string[] pieces = recorded.Split('/', '\\');
        for (int from = 0; from <= pieces.Length - parts; from++)
        {
            string path = Path.Combine([package, .. pieces[from..]]);
            if (LeanProject.IsBelow(path, package) && File.Exists(path)) return path;
        }
        return null;
    }

    private static string? SourceBeside(string package, string[] parts)
    {
        string path = Path.Combine([package, .. parts]) + ".lean";
        return File.Exists(path) ? path : null;
    }

    /// <summary>Compares the files the kernel is given with those that Lake wrote down, and the modules it was compiled against with those there now.</summary>
    /// <param name="hashOf">The hash of the named files of a module, or null when the module is not known.</param>
    public Finding? CompareWith(CompiledModule module, Func<string, string, ulong?> hashOf, Func<string, string> shown)
    {
        if (Problem is not null || Record is null) return Problem;
        if (!Record.IsAbout(module))
            return new Finding(FindingKind.CompiledFile, $"the compiled {Name} is not the one Lake's record is about", File: shown(Compiled));
        foreach ((string imported, string files, ulong hash) in Record.Imports)
        {
            if (hashOf(imported, files) is { } now && now != hash)
                return new Finding(FindingKind.ImportChanged, $"{Name} was compiled against an older {imported}", File: Source is null ? null : shown(Source));
        }
        return null;
    }
}

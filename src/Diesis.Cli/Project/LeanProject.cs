// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Text.Json;
using System.Text.RegularExpressions;

namespace Diesis.Cli.Project;

/// <summary>A built package of Lake on this machine: its folders and the Lean it asks for.</summary>
/// <remarks>
/// Nothing is run to find this out, neither Lake nor the project's own <c>lakefile.lean</c>. What
/// cannot be told from the files alone is taken from the variables that <c>lake env</c> sets.
/// </remarks>
internal sealed partial class LeanProject
{
    private const string UsualBuild = ".lake/build", CompiledIn = "lib/lean";

    private LeanProject(string folder)
    {
        Folder = folder;
    }

    /// <summary>The folder with the lakefile.</summary>
    public string Folder { get; }

    /// <summary>The folders with the compiled modules of the project itself.</summary>
    public required IReadOnlyList<string> OwnFolders { get; init; }

    /// <summary>The folders with source files that belong to the project, or to a package that lies beside it.</summary>
    public required IReadOnlyList<(string Source, string Compiled)> EditedFolders { get; init; }

    /// <summary>The folders with the compiled modules of the packages it uses and of Lean.</summary>
    public required IReadOnlyList<string> OtherFolders { get; init; }

    /// <summary>The folder of Lean itself, or null when it was not found.</summary>
    public required string? LeanFolder { get; init; }

    /// <summary>What the project's <c>lean-toolchain</c> asks for.</summary>
    public required string? Toolchain { get; init; }

    public IEnumerable<string> AllFolders => OwnFolders.Concat(OtherFolders);

    /// <summary>The project a folder lies in, or null when neither it nor any folder above has a lakefile.</summary>
    /// <param name="setting">The value of an environment variable, or null.</param>
    public static LeanProject? Find(string folder, Func<string, string?> setting)
    {
        for (DirectoryInfo? at = new(Path.GetFullPath(folder)); at is not null; at = at.Parent)
            if (IsPackage(at.FullName)) return Read(at.FullName, setting);
        return null;
    }

    public static bool IsPackage(string folder)
        => File.Exists(Path.Combine(folder, "lakefile.toml")) || File.Exists(Path.Combine(folder, "lakefile.lean"));

    private static LeanProject Read(string folder, Func<string, string?> setting)
    {
        string? toolchain = null;
        for (DirectoryInfo? at = new(folder); at is not null && toolchain is null; at = at.Parent)
        {
            string file = Path.Combine(at.FullName, "lean-toolchain");
            if (File.Exists(file)) toolchain = File.ReadAllText(file).Trim();
        }

        string? lean = LeanFolderOf(toolchain, setting);
        (string packages, List<(string Folder, bool Beside)> used) = Packages(folder);
        string[] fromLake = (setting("LEAN_PATH") ?? "").Split(Path.PathSeparator, StringSplitOptions.RemoveEmptyEntries | StringSplitOptions.TrimEntries);
        var own = new List<string>();
        var other = new List<string>();
        var edited = new List<(string, string)>();
        // `lake env` knows every folder, also one that a lakefile.lean computes.
        foreach (string path in fromLake)
        {
            string full = Path.GetFullPath(path, folder);
            if (!Directory.Exists(full)) continue;
            if (IsBelow(full, folder) && !IsBelow(full, packages) && !used.Any(p => IsBelow(full, p.Folder))) Add(own, full);
            else Add(other, full);
        }
        Add(own, CompiledFolderOf(folder));
        foreach ((string package, bool beside) in used)
        {
            string compiled = CompiledFolderOf(package);
            if (!Directory.Exists(compiled)) continue;
            Add(other, compiled);
            if (beside) edited.Add((package, compiled));
        }
        if (lean is not null) Add(other, Path.Combine(lean, CompiledIn));
        own.RemoveAll(path => !Directory.Exists(path));
        foreach (string path in own) edited.Add((folder, path));
        return new LeanProject(folder) { OwnFolders = own, OtherFolders = other, EditedFolders = edited, LeanFolder = lean, Toolchain = toolchain };

        static void Add(List<string> folders, string path)
        {
            if (!folders.Contains(path)) folders.Add(path);
        }
    }

    public static bool IsBelow(string path, string folder)
    {
        string relative = Path.GetRelativePath(folder, path);
        return !Path.IsPathRooted(relative) && relative != ".." && !relative.StartsWith("../", StringComparison.Ordinal) && !relative.StartsWith(@"..\", StringComparison.Ordinal);
    }

    // The packages from Lake's manifest: those it fetched, and those that lie beside the project and are edited like it.
    private static (string PackagesFolder, List<(string Folder, bool Beside)> Used) Packages(string folder)
    {
        string packages = Path.Combine(folder, ".lake", "packages");
        var used = new List<(string, bool)>();
        string manifest = Path.Combine(folder, "lake-manifest.json");
        if (!File.Exists(manifest)) return (packages, used);
        try
        {
            using JsonDocument document = JsonDocument.Parse(File.ReadAllBytes(manifest));
            JsonElement root = document.RootElement;
            if (root.TryGetProperty("packagesDir", out JsonElement named) && named.GetString() is { Length: > 0 } path) packages = Path.GetFullPath(path, folder);
            if (!root.TryGetProperty("packages", out JsonElement list)) return (packages, used);
            foreach (JsonElement package in list.EnumerateArray())
            {
                bool beside = package.TryGetProperty("type", out JsonElement type) && type.GetString() == "path";
                string? where = beside
                    ? package.TryGetProperty("dir", out JsonElement dir) ? Path.GetFullPath(dir.GetString() ?? "", folder) : null
                    : package.TryGetProperty("name", out JsonElement name) ? Path.Combine(packages, (name.GetString() ?? "").Trim('«', '»')) : null;
                if (where is null) continue;
                if (package.TryGetProperty("subDir", out JsonElement sub) && sub.ValueKind == JsonValueKind.String) where = Path.Combine(where, sub.GetString()!);
                used.Add((where, beside));
            }
        }
        catch (Exception ex) when (ex is JsonException or InvalidOperationException)
        {
            throw new InvalidDataException($"{manifest} cannot be read: {ex.Message}");
        }
        return (packages, used);
    }

    private static string CompiledFolderOf(string package)
    {
        string build = UsualBuild;
        foreach ((string file, Regex pattern) in new[] { ("lakefile.lean", BuildFolderInLean()), ("lakefile.toml", BuildFolderInToml()) })
        {
            string path = Path.Combine(package, file);
            if (File.Exists(path) && pattern.Match(File.ReadAllText(path)) is { Success: true } match) build = match.Groups[1].Value;
        }
        return Path.GetFullPath(Path.Combine(build, CompiledIn), package);
    }

    // What elan calls the folder of a toolchain: "/" becomes "--" and ":" becomes "---".
    private static string? LeanFolderOf(string? toolchain, Func<string, string?> setting)
    {
        if (setting("LEAN_SYSROOT") is { Length: > 0 } given && HasLean(given)) return given;
        if (string.IsNullOrEmpty(toolchain)) return null;
        string elan = setting("ELAN_HOME") is { Length: > 0 } home ? home : Path.Combine(Environment.GetFolderPath(Environment.SpecialFolder.UserProfile), ".elan");
        string name = toolchain.Contains(':', StringComparison.Ordinal) || !char.IsAsciiDigit(toolchain.TrimStart('v')[0])
            ? toolchain
            : "leanprover/lean4:v" + toolchain.TrimStart('v');
        string folder = Path.Combine(elan, "toolchains", name.Replace("/", "--", StringComparison.Ordinal).Replace(":", "---", StringComparison.Ordinal));
        return HasLean(folder) ? folder : null;

        static bool HasLean(string path) => File.Exists(Path.Combine(path, CompiledIn, "Init.olean"));
    }

    [GeneratedRegex("\\bbuildDir\\s*:=\\s*\"([^\"\\n]+)\"")]
    private static partial Regex BuildFolderInLean();

    [GeneratedRegex("""^\s*buildDir\s*=\s*["']([^"'\n]+)["']""", RegexOptions.Multiline)]
    private static partial Regex BuildFolderInToml();
}

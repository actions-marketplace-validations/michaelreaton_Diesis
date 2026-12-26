// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.IO.Compression;
using System.Linq;
using Diesis.Cli.Project;
using Diesis.Load.Compiled;

namespace Diesis.Tests;

/// <summary>
/// A copy of the built Lake project under <c>tests/fixtures/project</c>, as one version of Lean
/// compiled it, in a folder of its own that a test can change. No Lean is needed.
/// </summary>
internal sealed class CompiledFixture : IDisposable
{
    /// <summary>The modules with nothing wrong in them.</summary>
    public static readonly string[] Good = ["Small", "Parts"];

    private readonly string _folder = Directory.CreateTempSubdirectory("diesis-project-").FullName;

    /// <param name="version">The Lean version, or null for the one this build is for.</param>
    public CompiledFixture(string? version = null)
    {
        Unpack(version ?? LeanProfile.Version, Project);
        // Of Lean itself only the header of one file is read here: the modules bring their own library.
        Directory.CreateDirectory(Path.Combine(Lean, "lib", "lean"));
        File.Copy(Olean("Small.Logic"), Path.Combine(Lean, "lib", "lean", "Init.olean"));
    }

    public static IEnumerable<string> Versions
        => Directory.EnumerateFiles(Path.Combine(AppContext.BaseDirectory, "fixtures", "project"), "lean-*.zip")
            .Select(path => Path.GetFileNameWithoutExtension(path)["lean-".Length..]).Order(StringComparer.Ordinal);

    public string Project => Path.Combine(_folder, "project");

    public string Lean => Path.Combine(_folder, "lean");

    public string Compiled => Path.Combine(Project, ".lake", "build", "lib", "lean");

    public static void Unpack(string version, string folder)
        => ZipFile.ExtractToDirectory(Path.Combine(AppContext.BaseDirectory, "fixtures", "project", $"lean-{version}.zip"), folder);

    public string Source(string module) => Path.Combine(Project, module.Replace('.', Path.DirectorySeparatorChar) + ".lean");

    public string Olean(string module) => Path.Combine(Compiled, module.Replace('.', Path.DirectorySeparatorChar) + ".olean");

    public string Trace(string module) => Path.ChangeExtension(Olean(module), ".trace");

    public string Folder(string name) => Directory.CreateDirectory(Path.Combine(_folder, name)).FullName;

    /// <summary>What <c>diesis</c> answers in the project folder for these modules, or for all of them.</summary>
    /// <param name="setting">Environment variables besides the one that says where Lean is.</param>
    /// <param name="secondLimit">What the second kernel may take. Without a limit, so that no answer depends on the time.</param>
    public Answer Ask(IReadOnlyList<string> modules, Func<string, string?>? setting = null, double secondLimit = double.PositiveInfinity)
        => ProjectCheck.Run(
            LeanProject.Find(Project, name => setting?.Invoke(name) ?? (name == "LEAN_SYSROOT" ? Lean : null))!,
            new ProjectRequest(modules, 1, null, TextWriter.Null) { SecondLimit = secondLimit });

    /// <summary>The compiled modules of the package that <see cref="MakePackage"/> makes.</summary>
    public string PackageCompiled => Path.Combine(Project, ".lake", "packages", "small", ".lake", "build", "lib", "lean");

    /// <summary>Makes the library Small a package that Lake fetched, so that it is outside of the project.</summary>
    public void MakePackage()
    {
        string package = Path.Combine(Project, ".lake", "packages", "small");
        Directory.CreateDirectory(PackageCompiled);
        Directory.Move(Path.Combine(Compiled, "Small"), Path.Combine(PackageCompiled, "Small"));
        foreach (string file in Directory.GetFiles(Compiled, "Small.*")) File.Move(file, Path.Combine(PackageCompiled, Path.GetFileName(file)));
        Directory.Move(Path.Combine(Project, "Small"), Path.Combine(package, "Small"));
        File.Move(Path.Combine(Project, "Small.lean"), Path.Combine(package, "Small.lean"));
        File.WriteAllText(Path.Combine(package, "lakefile.toml"), "name = \"small\"\n");
        File.WriteAllText(Path.Combine(Project, "lake-manifest.json"), """{"packages":[{"type":"git","name":"small"}]}""");
    }

    /// <summary>Changes a source file and has Lake's record say that this is the text that was compiled.</summary>
    public void RewriteAsCompiled(string module, Func<string, string> change)
    {
        string path = Source(module), before = Hash(LeanHash.OfTextFile(File.ReadAllBytes(path)));
        File.WriteAllText(path, change(File.ReadAllText(path)));
        Replace(Trace(module), before, Hash(LeanHash.OfTextFile(File.ReadAllBytes(path))));
    }

    /// <summary>Changes a compiled file and has Lake's record say that this is what was built.</summary>
    public void RewriteAsBuilt(string module, Action<byte[]> change, string part = "")
    {
        string path = Olean(module) + part, before = Hash(LeanHash.OfFile(File.ReadAllBytes(path)));
        Damage(path, change);
        Replace(Trace(module), before, Hash(LeanHash.OfFile(File.ReadAllBytes(path))));
    }

    /// <summary>
    /// Has the later one of two theorems of a module point to the proof of the other, as a tactic could do
    /// it that puts a declaration into the module without Lean's kernel.
    /// </summary>
    public void GiveOneProofToAnother(string module, string first, string second)
    {
        RewriteAsBuilt(module, bytes =>
        {
            using var library = new CompiledLibrary(Directory.Exists(PackageCompiled) ? [Compiled, PackageCompiled] : [Compiled]);
            CompiledModule compiled = library.Load(module);
            int one = PlaceOfProof(compiled, library.Names, first), other = PlaceOfProof(compiled, library.Names, second);
            (int later, int earlier) = one > other ? (one, other) : (other, one);
            bytes.AsSpan(earlier, 8).CopyTo(bytes.AsSpan(later));
        });
    }

    /// <summary>Has a theorem of the package give its own statement as its proof.</summary>
    public void BreakInPackage(string module, string theorem)
        => Damage(Path.Combine(PackageCompiled, module.Replace('.', Path.DirectorySeparatorChar) + ".olean"), bytes =>
        {
            using var library = new CompiledLibrary([PackageCompiled]);
            CompiledModule compiled = library.Load(module);
            // What all constants have is the first pointer of the record: name, universe parameters, statement.
            int statement = (int)Record(compiled, library.Names, theorem).Pointer(0).Place.At + 24;
            bytes.AsSpan(statement, 8).CopyTo(bytes.AsSpan(PlaceOfProof(compiled, library.Names, theorem)));
        });

    // A constant is one pointer to its record, and the second pointer of a theorem's record leads to the proof.
    private static CompiledValue Record(CompiledModule module, CompiledNames names, string name)
        => Enumerable.Range(0, module.ConstantCount).Select(module.Constant).Single(constant => names.Joined(names.Of(new CompiledConstant(constant).Name), '.') == name).Pointer(0);

    private static int PlaceOfProof(CompiledModule module, CompiledNames names, string theorem) => (int)Record(module, names, theorem).Place.At + 16;

    public static void Damage(string path, Action<byte[]> change)
    {
        byte[] bytes = File.ReadAllBytes(path);
        change(bytes);
        File.WriteAllBytes(path, bytes);
    }

    public static void Append(string path, string text) => File.AppendAllText(path, text);

    public void Remove(string module)
    {
        File.Delete(Olean(module));
        File.Delete(Trace(module));
    }

    private static void Replace(string path, string before, string after)
    {
        string text = File.ReadAllText(path);
        if (!text.Contains(before, StringComparison.Ordinal)) throw new InvalidOperationException($"{path} does not speak of {before}.");
        File.WriteAllText(path, text.Replace(before, after, StringComparison.Ordinal));
    }

    private static string Hash(ulong hash) => hash.ToString("x16", System.Globalization.CultureInfo.InvariantCulture);

    public void Dispose() => Directory.Delete(_folder, recursive: true);
}

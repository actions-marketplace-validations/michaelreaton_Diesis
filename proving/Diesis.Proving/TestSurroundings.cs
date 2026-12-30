// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Numerics;
using System.Runtime.InteropServices;
using System.Runtime.Intrinsics;
using System.Runtime.Intrinsics.X86;
using System.Security.Cryptography;
using System.Text;
using System.Text.Json;
using Arm = System.Runtime.Intrinsics.Arm;

namespace Diesis.Proving;

/// <summary>What belongs to a run of tests besides the code of the project: the other files beside the tests, and what the machine is like. A change there is a change for every test.</summary>
internal sealed class TestSurroundings
{
    /// <summary>What the tests are built for, such as <c>.NETCoreApp,Version=v10.0</c>.</summary>
    public string Target { get; }

    /// <summary>The other files with code of the project.</summary>
    public IReadOnlyList<string> Code { get; }

    /// <summary>All files that are not code of the project, by their names from the folder of the tests, with a hash of each.</summary>
    public IReadOnlyDictionary<string, string> Files { get; }

    /// <param name="tests">The file with the tests, in the folder where the build has put it.</param>
    /// <exception cref="InvalidDataException">The build has not written which files are the project's own.</exception>
    public TestSurroundings(string tests)
    {
        string folder = Path.GetDirectoryName(Path.GetFullPath(tests))!;
        string list = Path.ChangeExtension(Path.GetFullPath(tests), ".deps.json");
        if (!File.Exists(list)) throw new InvalidDataException($"{list} is missing. The build of a test project for .NET writes it, and without it nobody can say which files are the project's own. Tests for .NET Framework do not have it.");
        var files = new SortedDictionary<string, string>(StringComparer.Ordinal);
        var code = new HashSet<string>(StringComparer.Ordinal) { Path.GetFileName(tests) };
        try
        {
            using JsonDocument json = JsonDocument.Parse(File.ReadAllBytes(list));
            JsonElement root = json.RootElement, kinds = root.GetProperty("libraries");
            Target = root.GetProperty("runtimeTarget").GetProperty("name").GetString() ?? "";
            foreach (JsonProperty library in root.GetProperty("targets").GetProperty(Target).EnumerateObject())
            {
                if (kinds.GetProperty(library.Name).GetProperty("type").GetString() is not ("project" or "reference"))
                    files[$"{Path.GetFileName(list)}: {library.Name}"] = Hash(Encoding.UTF8.GetBytes(Target + library.Value.GetRawText() + kinds.GetProperty(library.Name).GetRawText()));
                else if (library.Value.TryGetProperty("runtime", out JsonElement own))
                    code.UnionWith(own.EnumerateObject().Select(static f => Path.GetFileName(f.Name)).Where(f => File.Exists(Path.Combine(folder, f))));
            }
        }
        catch (Exception problem) when (problem is JsonException or KeyNotFoundException or InvalidOperationException)
        {
            throw new InvalidDataException($"{list} could not be read: {problem.Message}", problem);
        }

        foreach (string file in Directory.EnumerateFiles(folder, "*", SearchOption.AllDirectories))
        {
            string name = Path.GetRelativePath(folder, file).Replace('\\', '/');
            if (name == Path.GetFileName(list) || IsSilent(file, name, code)) continue;
            using FileStream open = File.OpenRead(file);
            files[name] = Convert.ToHexString(SHA256.HashData(open));
        }
        Files = files;
        Code = [.. code.Where(c => c != Path.GetFileName(tests)).Order(StringComparer.Ordinal).Select(c => Path.Combine(folder, c))];
    }

    /// <summary>Whether a file is the project's code, which is followed method by method, or says nothing to a test: the program that only starts it, what a debugger reads, and comments.</summary>
    private static bool IsSilent(string file, string name, HashSet<string> code)
    {
        if (code.Contains(name)) return true;
        string extension = Path.GetExtension(name);
        if (extension is ".exe" or "" && code.Contains(Path.GetFileNameWithoutExtension(name) + ".dll")) return true;
        return extension is ".pdb" or ".xml" && (File.Exists(Path.ChangeExtension(file, ".dll")) || File.Exists(Path.ChangeExtension(file, ".exe")));
    }

    /// <summary>A hash of all that a test may see of the machine without asking for it.</summary>
    /// <param name="runtimes">Which versions of .NET there are.</param>
    /// <param name="arguments">What the tests are started with. For a file, what is in it, and for a folder, the parts of the test platform in it.</param>
    public static string Machine(string runtimes, IReadOnlyList<string> arguments)
    {
        var text = new StringBuilder();
        // Another build of this program may follow the code in another way.
        Add(typeof(TestSurroundings).Module.ModuleVersionId.ToString());
        Add(runtimes);
        Add(RuntimeInformation.OSDescription);
        Add(RuntimeInformation.OSArchitecture.ToString());
        Add(string.Join(" ", Processor().Select(static p => p ? "1" : "0")));
        Add(Vector<byte>.Count.ToString(CultureInfo.InvariantCulture));
        Add(CultureInfo.CurrentCulture.Name);
        Add(TimeZoneInfo.Local.Id);
        foreach (DictionaryEntry variable in Environment.GetEnvironmentVariables().Cast<DictionaryEntry>().OrderBy(static v => (string)v.Key, StringComparer.Ordinal))
        {
            string name = (string)variable.Key;
            // The last two are how GitHub names the image of its machines.
            if (((name.StartsWith("DOTNET_", StringComparison.OrdinalIgnoreCase) || name.StartsWith("COMPlus_", StringComparison.OrdinalIgnoreCase)) && !OnlyForTheTools(name)) || name.StartsWith("LC_", StringComparison.Ordinal)
                || name is "LANG" or "LANGUAGE" or "TZ" or "ImageOS" or "ImageVersion") Add($"{name}={variable.Value}");
        }
        foreach (string argument in arguments)
        {
            Add(argument);
            foreach (string path in PathsIn(argument))
            {
                if (File.Exists(path)) Add(Hash(File.ReadAllBytes(path)));
                else if (Directory.Exists(path))
                    foreach (string file in Directory.EnumerateFiles(path, "*.dll", new EnumerationOptions { RecurseSubdirectories = true, AttributesToSkip = 0 }).Where(IsPartOfThePlatform).Order(StringComparer.Ordinal))
                        Add(Path.GetRelativePath(path, file) + Hash(File.ReadAllBytes(file)));
            }
        }
        return Hash(Encoding.UTF8.GetBytes(text.ToString()));

        void Add(string part) => text.Append(part.Length).Append(':').Append(part);
    }

    /// <summary>What may be a path in an argument: all of it, or what comes after the name of an option, as in <c>--settings=a</c>, <c>--settings:a</c> and <c>-sa</c>.</summary>
    private static IEnumerable<string> PathsIn(string argument)
    {
        yield return argument;
        foreach (char mark in "=:")
            if (argument.IndexOf(mark, StringComparison.Ordinal) is >= 0 and int at) yield return argument[(at + 1)..];
        if (argument.Length > 2 && argument[0] == '-' && argument[1] != '-') yield return argument[2..];
    }

    /// <summary>Whether <c>dotnet test</c> loads a file from a folder that it is given, which it decides by the name.</summary>
    private static bool IsPartOfThePlatform(string file)
        => ((string[])["testadapter.dll", "testlogger.dll", "collector.dll", "runtimeprovider.dll"]).Any(end => file.EndsWith(end, StringComparison.OrdinalIgnoreCase));

    private static bool OnlyForTheTools(string variable)
        => variable.StartsWith("DOTNET_CLI_", StringComparison.OrdinalIgnoreCase) || variable.StartsWith("DOTNET_ROOT", StringComparison.OrdinalIgnoreCase) || variable.ToUpperInvariant() is "DOTNET_NOLOGO" or "DOTNET_HOST_PATH" or "DOTNET_INSTALL_DIR";

    /// <summary>What the processor can do. .NET compiles the same code to other instructions for it.</summary>
    private static IEnumerable<bool> Processor() =>
    [
        Sse42.IsSupported, Avx.IsSupported, Avx2.IsSupported, Avx512F.IsSupported, Avx512BW.IsSupported, Avx512CD.IsSupported, Avx512DQ.IsSupported, Avx512Vbmi.IsSupported, Bmi1.IsSupported, Bmi2.IsSupported, Fma.IsSupported,
        Lzcnt.IsSupported, Popcnt.IsSupported, Pclmulqdq.IsSupported, System.Runtime.Intrinsics.X86.Aes.IsSupported, Vector128.IsHardwareAccelerated, Vector256.IsHardwareAccelerated, Vector512.IsHardwareAccelerated,
        Arm.AdvSimd.IsSupported, Arm.Aes.IsSupported, Arm.Crc32.IsSupported, Arm.Dp.IsSupported, Arm.Rdm.IsSupported, Arm.Sha1.IsSupported, Arm.Sha256.IsSupported,
    ];

    private static string Hash(byte[] bytes) => Convert.ToHexString(SHA256.HashData(bytes));
}

// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Diagnostics.CodeAnalysis;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Runtime.InteropServices;
using System.Text.Json;

namespace Diesis.Proving;

/// <summary>
/// Which assemblies are the project's own, as opposed to .NET and packages. The build writes this beside a test project, in its <c>.deps.json</c>. Without that file
/// everything counts that does not come with .NET.
/// </summary>
internal sealed class ProjectAssemblies
{
    private readonly HashSet<string> _always;
    private readonly HashSet<string>? _listed;
    private readonly string _tests;
    private readonly string _dotnet;

    /// <param name="tests">The assembly of the old test. It is not what is tested.</param>
    /// <param name="always">Assemblies that a claim is about.</param>
    /// <param name="named">The names of those with a method that the claim names by a text. Here .NET stays .NET: no test calls such a method of it in C#.</param>
    /// <exception cref="CodeNotReadException">There is a list and it cannot be read.</exception>
    [RequiresAssemblyFiles("The list is a file beside the assembly.")]
    public ProjectAssemblies(Assembly tests, IEnumerable<Assembly> always, IEnumerable<string> named)
    {
        _tests = NameOf(tests);
        _dotnet = Path.GetDirectoryName(typeof(object).Assembly.Location) ?? "";
        _always = [.. always.Select(NameOf).Concat(named.Where(n => !IsOfDotnet(n))).Where(n => n != _tests)];
        _listed = ReadList(tests.Location);
    }

    private ProjectAssemblies(string tests)
    {
        _tests = Path.GetFileNameWithoutExtension(tests);
        _dotnet = RuntimeEnvironment.GetRuntimeDirectory();
        _always = [];
        _listed = ReadList(tests);
    }

    /// <summary>For tests that are read and not loaded.</summary>
    /// <param name="tests">The file with the tests.</param>
    /// <exception cref="CodeNotReadException">There is a list and it cannot be read.</exception>
    public static ProjectAssemblies Beside(string tests) => new(tests);

    /// <returns>What the list beside a file names, or null when there is none.</returns>
    private static HashSet<string>? ReadList(string tests)
    {
        string path = Path.ChangeExtension(tests, ".deps.json");
        if (tests.Length == 0 || !File.Exists(path)) return null;
        try
        {
            using JsonDocument list = JsonDocument.Parse(File.ReadAllBytes(path));
            return [.. ReadList(list.RootElement)];
        }
        catch (Exception problem) when (problem is IOException or UnauthorizedAccessException or JsonException or KeyNotFoundException or InvalidOperationException)
        {
            throw new CodeNotReadException($"{path} could not be read: {problem.Message}", problem);
        }
    }

    [RequiresAssemblyFiles("The list is a file beside the assembly.")]
    public bool Contains(Assembly assembly) => Contains(NameOf(assembly));

    public bool Contains(string assembly)
    {
        if (assembly == _tests) return false;
        if (_always.Contains(assembly)) return true;
        return _listed?.Contains(assembly) ?? !IsOfDotnet(assembly);
    }

    /// <summary>The files of everything in the list that is not a package. What comes with .NET is not in the list.</summary>
    private static IEnumerable<string> ReadList(JsonElement list)
    {
        JsonElement kinds = list.GetProperty("libraries");
        string target = list.GetProperty("runtimeTarget").GetProperty("name").GetString() ?? "";
        foreach (JsonProperty library in list.GetProperty("targets").GetProperty(target).EnumerateObject())
        {
            if (kinds.GetProperty(library.Name).GetProperty("type").GetString() == "package" || !library.Value.TryGetProperty("runtime", out JsonElement files)) continue;
            string[] names = [.. files.EnumerateObject().Select(static f => Path.GetFileNameWithoutExtension(f.Name))];
            // The checker is not what a project tests with it, also when it is built beside it.
            if (!names.Intersect(Checker).Any())
                foreach (string name in names) yield return name;
        }
    }

    private static readonly string[] Checker = ["Diesis.Proving", "Diesis.Kernel", "diesis"];

    private bool IsOfDotnet(string assembly) => _dotnet.Length > 0 && File.Exists(Path.Combine(_dotnet, assembly + ".dll"));

    private static string NameOf(Assembly assembly) => assembly.GetName().Name ?? "";
}

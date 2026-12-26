// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Concurrent;
using System.IO;
using System.Linq;
using System.Reflection.Metadata;
using System.Reflection.PortableExecutable;

namespace Diesis.Proving;

/// <summary>Finds the assemblies of the running program in which a method can be, without loading the others.</summary>
internal static class AssemblyNames
{
    private static readonly ConcurrentDictionary<(string Type, string Method), string[]> s_known = new();

    /// <summary>The names of all assemblies among .NET, the packages and the project that have a type with a method of this name.</summary>
    /// <exception cref="IOException">One could not be read. It might have the method, so there is no answer.</exception>
    public static string[] With(string type, string method) => s_known.GetOrAdd((type, method), static asked =>
        [.. (AppContext.GetData("TRUSTED_PLATFORM_ASSEMBLIES") as string ?? "").Split(Path.PathSeparator, StringSplitOptions.RemoveEmptyEntries)
            .Where(path => Has(path, asked.Type, asked.Method)).Select(static path => Path.GetFileNameWithoutExtension(path))]);

    private static bool Has(string path, string type, string method)
    {
        using var file = new PEReader(File.OpenRead(path));
        if (!file.HasMetadata) return false;
        MetadataReader metadata = file.GetMetadataReader();
        return metadata.TypeDefinitions.Any(t => IsNamed(metadata, t, type)
            && metadata.GetTypeDefinition(t).GetMethods().Any(m => metadata.StringComparer.Equals(metadata.GetMethodDefinition(m).Name, method)));
    }

    /// <summary>Whether a type has this name, with a dot before each type that is inside another.</summary>
    public static bool IsNamed(MetadataReader metadata, TypeDefinitionHandle handle, string name)
    {
        TypeDefinition type = metadata.GetTypeDefinition(handle);
        int dot = name.LastIndexOf('.');
        if (!metadata.StringComparer.Equals(type.Name, name[(dot + 1)..])) return false;
        string before = dot < 0 ? "" : name[..dot];
        return type.GetDeclaringType() is { IsNil: false } outer ? before.Length > 0 && IsNamed(metadata, outer, before) : metadata.StringComparer.Equals(type.Namespace, before);
    }
}

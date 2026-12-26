// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Runtime.Loader;

namespace Diesis.Tool;

/// <summary>
/// One kernel's own assemblies. Every kernel has assemblies of the same names, so each is loaded from its
/// folder and never from another place.
/// </summary>
internal sealed class KernelContext(string folder) : AssemblyLoadContext("kernel")
{
    /// <summary>The program in the folder of each kernel. A package with more commands is made with a program of its own, by the property KernelProgram.</summary>
    private static readonly string ProgramFile = typeof(KernelContext).Assembly.GetCustomAttributes<AssemblyMetadataAttribute>().Single(static m => m.Key == "KernelProgram").Value + ".dll";

    /// <summary>Runs the kernel's program in this process, as if it had been started itself.</summary>
    public static int Run(string folder, string[] args)
    {
        // The kernel names its build by the files beside it, and looks for them here.
        AppContext.SetData("APP_CONTEXT_BASE_DIRECTORY", folder + Path.DirectorySeparatorChar);
        Assembly program = new KernelContext(folder).LoadFromAssemblyPath(Path.Combine(folder, ProgramFile));
        MethodInfo main = program.EntryPoint ?? throw new InvalidOperationException($"{program.Location} is no program.");
        return (int)main.Invoke(null, BindingFlags.DoNotWrapExceptions, null, [args], null)!;
    }

    protected override Assembly? Load(AssemblyName assemblyName)
    {
        string path = Path.Combine(folder, assemblyName.Name + ".dll");
        if (File.Exists(path)) return LoadFromAssemblyPath(path);
        if (assemblyName.Name!.StartsWith("Diesis", StringComparison.OrdinalIgnoreCase)) throw new FileNotFoundException($"{path} is missing.", path);
        return null; // the runtime's own
    }
}

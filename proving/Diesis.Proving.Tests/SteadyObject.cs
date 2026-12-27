// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Reflection;
using System.Runtime.Loader;

namespace Diesis.Proving.Tests;

/// <summary>An object behind any interface whose properties give what a test wants, the same each time. .NET makes the class for it.</summary>
public class SteadyObject : DispatchProxy
{
    private Dictionary<int, object?> _given = [];

    /// <param name="type">The interface.</param>
    /// <param name="given">What each property gives, by the metadata token of its getter.</param>
    public static object For(Type type, Dictionary<int, object?> given)
    {
        // The class that .NET makes finds the interface by its name, so it has to be made where the interface was loaded: another build of the same code may be there as well.
        Type here = AssemblyLoadContext.GetLoadContext(type.Assembly)!.LoadFromAssemblyPath(typeof(SteadyObject).Assembly.Location).GetType(typeof(SteadyObject).FullName!, throwOnError: true)!;
        object made = Create(type, here);
        here.GetField(nameof(_given), BindingFlags.Instance | BindingFlags.NonPublic)!.SetValue(made, given);
        return made;
    }

    protected override object? Invoke(MethodInfo? targetMethod, object?[]? args)
        => _given.TryGetValue(targetMethod!.MetadataToken, out object? value) ? value : throw new NotSupportedException($"A model is silent about {targetMethod.Name}.");
}

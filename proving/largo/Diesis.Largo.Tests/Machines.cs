// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Reflection;

namespace Diesis.Largo.Tests;

/// <summary>Machines with programs of their own. The assembly gives nobody a way to one, so this goes past it by reflection. The proof does not hold for such a machine.</summary>
internal static class Machines
{
    private const BindingFlags Hidden = BindingFlags.NonPublic | BindingFlags.Public | BindingFlags.Instance | BindingFlags.Static | BindingFlags.DoNotWrapExceptions;

    public static Machine With(int[] words) => (Machine)Activator.CreateInstance(typeof(Machine), Hidden, null, [words], null)!;

    /// <summary>The program in the assembly.</summary>
    public static int[] Numbers() =>
        (int[])typeof(Machine).Assembly.GetType("Diesis.Largo.CheckedProgram", throwOnError: true)!.GetMethod("Numbers", Hidden)!.Invoke(null, Hidden, null, null, null)!;
}

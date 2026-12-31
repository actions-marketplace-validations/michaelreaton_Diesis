// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Numerics;
using System.Reflection;

namespace Diesis.Largo.Tests;

/// <summary>Programs of other numbers than those in the assembly. The assembly gives nobody a way to them, so this goes past it by reflection. The proof does not hold for them.</summary>
internal static class Machines
{
    private const BindingFlags Any = BindingFlags.NonPublic | BindingFlags.Public | BindingFlags.Instance | BindingFlags.Static | BindingFlags.DoNotWrapExceptions;

    private static readonly Type s_runner = Internal("Runner");

    /// <summary>The numbers of the program in the assembly: of the instructions, of the places where functions begin, and so on.</summary>
    public static int[] Numbers(string name) => (int[])Internal("CheckedProgram").GetMethod(name, Any)!.Invoke(null, Any, null, null, null)!;

    /// <summary>Rules whose machine has other instructions.</summary>
    public static Diesis.Rules.Rules With(int[] code)
    {
        var rules = new Diesis.Rules.Rules();
        Machine machine = Machine.Checked();
        // Both make the same values in the same order.
        object runner = Runner(code, Numbers("Starts"), Numbers("Counts"), Numbers("Remembered"), Numbers("Constants"));
        int none = (int)s_runner.GetMethod("Tree")!.Invoke(runner, [0, Array.Empty<int>()])!;
        s_runner.GetMethod("Tree2")!.Invoke(runner, [0, none, none]);
        typeof(Machine).GetField("_runner", Any)!.SetValue(machine, runner);
        typeof(Diesis.Rules.Rules).GetField("_largo", Any)!.SetValue(rules, machine);
        return rules;
    }

    public static object Runner(int[] code, int[] starts, int[] counts, int[] remembered, int[] constants) =>
        Activator.CreateInstance(s_runner, Any, null, [code, starts, counts, remembered, constants], null)!;

    /// <summary>What the first function of a program gives for some numbers.</summary>
    public static BigInteger Run(object runner, params IReadOnlyList<BigInteger> numbers)
    {
        int[] values = new int[numbers.Count];
        for (int i = 0; i < values.Length; i++) values[i] = Call(runner, "Number", numbers[i]);
        return (BigInteger)s_runner.GetMethod("GetNumber")!.Invoke(runner, Any, null, [Call(runner, "Run", 0, values)], null)!;
    }

    public static int Call(object runner, string method, params object[] arguments) => (int)s_runner.GetMethod(method, Any)!.Invoke(runner, Any, null, arguments, null)!;

    private static Type Internal(string name) => typeof(Machine).Assembly.GetType("Diesis.Largo." + name, throwOnError: true)!;
}

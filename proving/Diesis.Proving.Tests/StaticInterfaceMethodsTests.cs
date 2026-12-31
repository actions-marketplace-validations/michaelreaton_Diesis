// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Linq;
using System.Reflection;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>What stands for a type parameter. Each of its methods does something else than the one that the interface has for all types.</summary>
internal interface IStep
{
    static virtual int Next(int x) => x + x;

    static virtual int Take(int[] row) => row[0];

    static abstract int Back(int x);
}

internal readonly struct TripleStep : IStep
{
    public static int Next(int x) => x * 3;

    public static int Take(int[] row) => row[0]++;

    public static int Back(int x) => x - 1;
}

internal static class Steps
{
    private static readonly int[] Handed = [3, 1, 2];
    private static readonly int[] Kept = [3, 1, 2];
    private static readonly int[] Computed = Three<TripleStep>();

    public static int Called(int x) => Next<TripleStep>(x);
    private static int Next<T>(int x) where T : IStep => T.Next(x);

    public static int ByADelegate(int x) => Late<TripleStep>(x);
    private static int Late<T>(int x) where T : IStep
    {
        var next = new Func<int, int>(T.Next);
        int back = T.Back(x);
        return next(back);
    }

    public static int ByADelegateAtOnce(int x) => AtOnce<TripleStep>(x);
    private static int AtOnce<T>(int x) where T : IStep => new Func<int, int>(T.Next)(x);

    public static int OfAll(int[] all) => Sum<TripleStep>(all);
    private static int Sum<T>(int[] all) where T : IStep
    {
        var next = new Func<int, int>(T.Next);
        int sum = T.Back(all.Length);
        foreach (int one in all) sum += next(one);
        return sum;
    }

    public static int OfComputed(int i) => Computed[i];
    private static int[] Three<T>() where T : IStep
    {
        var next = new Func<int, int>(T.Next);
        var all = new int[3];
        for (int i = 0; i < all.Length; i++) all[i] = next(i + 1);
        return all;
    }

    public static int OfHanded(int i) => Handed[i];
    public static int Hand() => Take<TripleStep>(Handed);
    private static int Take<T>(int[] row) where T : IStep => T.Take(row);

    public static int OfKept(int i) => Kept[i];
}

/// <summary>A static method of an interface that is called for a type parameter runs that of the type which stands for it.</summary>
public sealed class StaticInterfaceMethodsTests
{
    [Theory]
    [InlineData(nameof(Steps.Called))]
    [InlineData(nameof(Steps.ByADelegate))]
    [InlineData(nameof(Steps.ByADelegateAtOnce))]
    [InlineData(nameof(Steps.OfAll))]
    [InlineData(nameof(Steps.OfComputed))]
    public void The_model_has_the_method_of_the_type(string name)
    {
        CodeModels models = ModelsOf(name);
        MethodModel model = models.Methods.Select(static m => m.Model).Single(m => m.Method.Name == name);
        MethodInfo compiled = typeof(Steps).GetMethod(name)!;
        var runner = new ModelRunner(models);
        foreach (object?[] input in CompiledCodeSupport.Inputs(CompiledCodeSupport.LeavesOf(model, compiled), new Random(4), 100))
        {
            string? changed = null;
            (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, input, place => changed = place);
            Assert.True(runner.Agrees(model, given, result, exception, out string ends), $"{name}({string.Join(", ", input)}): the model {ends}, the method {exception ?? result?.ToString()}");
            Assert.Null(changed);
        }
    }

    [Fact]
    public void An_array_that_the_method_of_the_type_changes_has_no_fixed_values()
    {
        Assert.Equal("a static field for an array that other code can change", Assert.Throws<NotModeledException>(() => ModelsOf(nameof(Steps.OfHanded))).Construct);
        int before = Steps.OfHanded(0);
        Steps.Hand();
        Assert.NotEqual(before, Steps.OfHanded(0));
        // Nobody is handed this one.
        Assert.Single(ModelsOf(nameof(Steps.OfKept)).Methods);
    }

    private static CodeModels ModelsOf(string method, string type = nameof(Steps)) => CompiledCodeTests.ModelsOf(typeof(Steps).Assembly.Location, $"{typeof(Steps).Namespace}.{type}.{method}");
}

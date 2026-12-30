// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Linq;
using System.Reflection;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>Methods that carry a number in an object through loops. They are read in their compiled form.</summary>
internal static class BoxedNumbers
{
    public static int AfterALoop(int x, int n) { object box = x; int sum = 0; for (int i = 0; i < (n & 7); i++) sum += i; return sum + (int)box; }
    public static int InALoop(int x, int n) { object box = x + 1; int sum = 0; for (int i = 0; i < (n & 7); i++) sum += (int)box * i; return sum; }
    public static int InTwoLoops(int x, int n) { object box = x; int sum = 0; for (int i = 0; i < (n & 3); i++) { for (int k = 0; k < i; k++) sum += (int)box + k; sum ^= (int)box; } return sum - (int)box; }
    public static int OfAConstant(int x, int n) { object box = 7; int sum = x; for (int i = 0; i < (n & 7); i++) sum += (int)box; return sum; }
    public static long OfAStruct(int x, int n) { object box = new DateTime(x & 0xffff); long sum = 0; for (int i = 0; i < (n & 7); i++) sum += ((DateTime)box).Ticks; return sum + ((DateTime)box).Ticks; }
    public static int LeftFromTheInside(int x, int n) { object box = x; for (int i = 0; i < 4; i++) for (int k = 0; k < 4; k++) if (i * k == (n & 15)) goto Found; return -(int)box; Found: return (int)box; }
    public static int OfAMadeOne(int x, int n) { object box = x; for (int i = 0; i < (n & 7); i++) box = i; return (int)box; }
}

/// <summary>A number in an object that a loop carries along.</summary>
public class BoxedNumberTests
{
    private static readonly string Here = typeof(BoxedNumbers).Assembly.Location;

    [Theory]
    [InlineData(nameof(BoxedNumbers.AfterALoop))]
    [InlineData(nameof(BoxedNumbers.InALoop))]
    [InlineData(nameof(BoxedNumbers.InTwoLoops))]
    [InlineData(nameof(BoxedNumbers.OfAConstant))]
    [InlineData(nameof(BoxedNumbers.OfAStruct))]
    [InlineData(nameof(BoxedNumbers.LeftFromTheInside))]
    public void Each_round_has_the_number_in_the_object(string method)
    {
        CodeModels models = CompiledCodeTests.ModelsOf(Here, $"{typeof(BoxedNumbers).FullName}.{method}");
        // The text is written, too: it is there that a number from outside of a round would have no name.
        Assert.NotEmpty(models.Write());
        var runner = new ModelRunner(models);
        MethodModel model = models.Methods.Single(m => m.Model.Method.Name == method).Model;
        MethodBase compiled = typeof(BoxedNumbers).GetMethod(method)!;
        foreach (object?[] input in CompiledCodeSupport.Inputs(CompiledCodeSupport.LeavesOf(model, compiled), new Random(3), 200))
        {
            (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, input, static place => Assert.Fail(place));
            Assert.True(runner.Agrees(model, given, result, exception, out string ends), $"({string.Join(", ", input)}): the model {ends}, the method {exception ?? "returns"}");
        }
    }

    [Fact]
    public void An_object_that_a_loop_replaces_is_refused()
        => Assert.Equal("the instruction unbox.any", Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsOf(Here, $"{typeof(BoxedNumbers).FullName}.{nameof(BoxedNumbers.OfAMadeOne)}")).Construct);
}

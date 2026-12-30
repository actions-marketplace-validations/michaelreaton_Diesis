// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Linq;
using Diesis.Rules;
using Xunit;
using Core = Diesis.Rules.Rules;

namespace Diesis.Largo.Tests;

/// <summary>The search for equations of levels says yes exactly if both levels have the same number for every choice of the parameters.</summary>
public sealed class LevelTests
{
    private const int Parameters = 3;
    /// <summary>More than any number that the levels here add.</summary>
    private const int Choices = 7;

    private static readonly int[][] s_values = [.. Enumerable.Range(0, Choices * Choices * Choices).Select(i => (int[])[i % Choices, i / Choices % Choices, i / Choices / Choices])];

    /// <summary>A level, and its numbers for all the choices.</summary>
    private static (int Level, int[] Numbers) Make(Steps steps, Random random, int depth)
    {
        int kind = depth == 0 ? 4 * random.Next(2) : (int[])[0, 4, 4, 1, 1, 2, 2, 3, 3, 3] is var kinds ? kinds[random.Next(kinds.Length)] : 0;
        if (kind == 0) return (steps.Zero, new int[s_values.Length]);
        if (kind == 4)
        {
            int parameter = random.Next(Parameters);
            return (steps.Parameter(parameter + 1), [.. s_values.Select(v => v[parameter])]);
        }
        (int first, int[] ones) = Make(steps, random, depth - 1);
        if (kind == 1) return (steps.Successor(first), [.. ones.Select(n => n + 1)]);
        (int second, int[] others) = Make(steps, random, depth - 1);
        return (steps.Maximum(kind == 3 ? Kinds.ImpredicativeMaximum : Kinds.Maximum, first, second), [.. ones.Zip(others, (n, m) => kind == 3 && m == 0 ? 0 : Math.Max(n, m))]);
    }

    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    [InlineData(3)]
    [InlineData(4)]
    public void TheSearchAgreesWithTheNumbers(int seed)
    {
        var random = new Random(seed);
        var steps = new Steps(new Core());
        int equal = 0;
        for (int i = 0; i < 3000; i++)
        {
            (int one, int[] ones) = Make(steps, random, random.Next(1, 4));
            (int other, int[] others) = Make(steps, random, random.Next(1, 4));
            bool same = ones.SequenceEqual(others);
            Assert.Equal(same, steps.AreSameLevels(one, other));
            if (same && one != other) equal++;
        }
        Assert.True(equal > 50, $"only {equal} equations");
    }

    /// <summary>Forty parameters, each below its own maximum. Trying two cases for every parameter would never end.</summary>
    [Fact]
    public void ManyParametersTakeNoTime()
    {
        var steps = new Steps(new Core());
        int left = steps.Zero, right = steps.Zero;
        for (int i = 1; i <= 40; i++)
        {
            int parameter = steps.Parameter(i);
            left = steps.Maximum(Kinds.Maximum, steps.Maximum(Kinds.ImpredicativeMaximum, steps.Successor(parameter), parameter), left);
            right = steps.Maximum(Kinds.Maximum, right, steps.Maximum(Kinds.ImpredicativeMaximum, steps.Successor(parameter), parameter));
        }
        Assert.True(steps.AreSameLevels(left, right));
        Assert.False(steps.AreSameLevels(left, steps.Successor(right)));
    }

    /// <summary>Two hundred maxima, each with the one before it on both sides. Going to every place where one stands would never end.</summary>
    [Fact]
    public void ALevelInManyPlacesIsLookedAtOnce()
    {
        var steps = new Steps(new Core());
        int one = steps.Parameter(1), other = steps.Parameter(2), many = other, least = steps.Zero;
        for (int i = 0; i < 200; i++) (many, least) = (steps.Maximum(Kinds.Maximum, many, many), steps.Maximum(Kinds.Maximum, least, least));
        int all = steps.Maximum(Kinds.ImpredicativeMaximum, one, many);
        Assert.True(steps.AreSameLevels(all, steps.Maximum(Kinds.ImpredicativeMaximum, one, other)));
        Assert.False(steps.AreSameLevels(all, steps.Successor(steps.Maximum(Kinds.ImpredicativeMaximum, one, other))));
        Assert.True(steps.AreSameLevels(steps.Maximum(Kinds.ImpredicativeMaximum, one, least), steps.Zero));
    }

    /// <summary>A search that would go too deep stops with an exception, which leaves the question to the numbers. A stack that overflows ends the process.</summary>
    [Fact]
    public void ManySuccessorsDoNotOverflowTheStack()
    {
        Exception? end = null;
        var small = new System.Threading.Thread(() =>
        {
            var steps = new Steps(new Core());
            int left = steps.Zero, right = steps.Maximum(Kinds.ImpredicativeMaximum, steps.Zero, steps.Zero);
            for (int i = 0; i < 100_000; i++) (left, right) = (steps.Successor(left), steps.Successor(right));
            end = Record.Exception(() => steps.AreSameLevels(steps.Successor(left), right));
        }, 1 << 20);
        small.Start();
        small.Join();
        Assert.IsType<InsufficientExecutionStackException>(end);
    }
}

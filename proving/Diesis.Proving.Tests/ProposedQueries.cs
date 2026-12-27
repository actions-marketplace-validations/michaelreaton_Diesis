// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;

namespace Diesis.Proving.Tests;

/// <summary>Calculations with LINQ. <see cref="ProposedQueriesAgain"/> has the same ones as loops or in other words, and <see cref="ProposedQueriesAlmost"/> has a mistake in each.</summary>
internal static class ProposedQueries
{
    public static int Added(int[] values) => values.Sum(x => x);
    public static int AddedPositive(int[] values) => values.Where(x => x > 0).Sum();
    public static bool HasNegative(int[] values) => values.Any(x => x < 0);
    public static bool AllBelow(int[] values, int limit) => values.All(x => x < limit);
    public static int CountAbove(List<int> values, int limit) => values.Count(x => x > limit);
    public static int Largest(int[] values) => values.Max();
    public static double Mean(int[] values) => values.Average();
}

internal static class ProposedQueriesAgain
{
    public static int Added(int[] values)
    {
        int sum = 0;
        foreach (int value in values) sum = checked(sum + value);
        return sum;
    }

    public static int AddedPositive(int[] values)
    {
        int sum = 0;
        for (int i = 0; i < values.Length; i++)
        {
            if (values[i] > 0) sum = checked(sum + values[i]);
        }
        return sum;
    }

    public static bool HasNegative(int[] values) => !values.All(x => x >= 0);
    public static bool AllBelow(int[] values, int limit) => !values.Any(x => x >= limit);
    public static int CountAbove(List<int> values, int limit) => values.Where(x => x > limit).Count();
    public static int Largest(int[] values) => values.Select(x => x).Max();

    public static double Mean(int[] values)
    {
        if (values.Length == 0) throw new InvalidOperationException();
        long sum = 0;
        foreach (int value in values) sum += value;
        return (double)sum / values.Length;
    }
}

internal static class ProposedQueriesAlmost
{
    /// <summary>It goes on where the sum is too large, and LINQ throws.</summary>
    public static int Added(int[] values)
    {
        int sum = 0;
        foreach (int value in values) sum += value;
        return sum;
    }

    public static int AddedPositive(int[] values) => values.Where(x => x > 1).Sum();
    public static bool HasNegative(int[] values) => values.All(x => x < 0);
    public static bool AllBelow(int[] values, int limit) => !values.Any(x => x > limit);
    public static int CountAbove(List<int> values, int limit) => values.Count(x => x >= limit);

    /// <summary>It has an answer for no numbers, and LINQ throws.</summary>
    public static int Largest(int[] values) => values.Length == 0 ? 0 : values.Max();

    /// <summary>It divides whole numbers.</summary>
    public static double Mean(int[] values) => values.Length == 0 ? throw new InvalidOperationException() : values.Sum(x => (long)x) / values.Length;
}

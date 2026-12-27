// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;

namespace Diesis.Proving.Tests;

/// <summary>Calculations that go through an array. For the first part of the input each gives the first part of its result, so none of them looks ahead.</summary>
internal static class ProposedLoops
{
    private static readonly int[] Weights = [1, 3, 5, 7, 3, 1];

    /// <summary>With a table that never changes and a small function in it.</summary>
    public static int[] Weighted(int[] values)
    {
        Func<int, int> twice = static v => 2 * v;
        int[] sums = new int[values.Length];
        int sum = 0;
        for (int i = 0; i < values.Length; i++)
        {
            sum += twice(values[i]) * Weights[i % 6];
            sums[i] = sum;
        }
        return sums;
    }

    public static long[] RunningTotal(int[] values)
    {
        long[] totals = new long[values.Length];
        long total = 0;
        for (int i = 0; i < values.Length; i++) totals[i] = total += values[i];
        return totals;
    }

    /// <summary>The sum of the last <paramref name="width"/> values, added up anew each time.</summary>
    public static int[] Windows(int[] values, int width)
    {
        int[] sums = new int[values.Length];
        for (int end = width - 1; end < values.Length; end++)
        {
            int sum = 0;
            for (int i = end - width + 1; i <= end; i++) sum += values[i];
            sums[end] = sum;
        }
        return sums;
    }

    /// <summary>The same, with one value added and one taken away.</summary>
    public static int[] MovingSum(int[] values, int width)
    {
        ArgumentOutOfRangeException.ThrowIfNegativeOrZero(width);
        int[] sums = new int[values.Length];
        int sum = 0;
        for (int i = 0; i < values.Length; i++)
        {
            sum += values[i];
            if (i >= width) sum -= values[i - width];
            sums[i] = sum;
        }
        return sums;
    }

    /// <summary>The result is one shorter than the input.</summary>
    public static int[] Differences(int[] values)
    {
        if (values.Length == 0) return [];
        int[] differences = new int[values.Length - 1];
        for (int i = 1; i < values.Length; i++) differences[i - 1] = values[i] - values[i - 1];
        return differences;
    }

    /// <summary>The result is one longer than the input.</summary>
    public static long[] SumsBefore(int[] values)
    {
        long[] sums = new long[values.Length + 1];
        for (int i = 0; i < values.Length; i++) sums[i + 1] = sums[i] + values[i];
        return sums;
    }

    public static List<int> Records(List<int> values)
    {
        var records = new List<int>();
        int most = int.MinValue;
        foreach (int value in values)
        {
            if (value <= most) continue;
            most = value;
            records.Add(value);
        }
        return records;
    }

    private static double[] Filled(int length, double value)
    {
        double[] all = new double[length];
        for (int i = 0; i < all.Length; i++) all[i] = value;
        return all;
    }

    private static double Mean(double[] values, int start, int count)
    {
        double sum = 0;
        for (int i = start; i < start + count; i++) sum += values[i];
        return sum / count;
    }

    private static double[] Means(double[] values, int width)
    {
        double[] means = Filled(values.Length, double.NaN);
        for (int end = width - 1; end < values.Length; end++) means[end] = Mean(values, end - width + 1, width);
        return means;
    }

    /// <summary>One calculation after the other, with methods of their own.</summary>
    public static double[] MeansOfMeans(double[] values, int width, int then) => Means(Means(values, width), then);

    private static double Spread(double[] values, int start, int count)
    {
        double mean = Mean(values, start, count), squares = 0;
        for (int i = start; i < start + count; i++)
        {
            double off = values[i] - mean;
            squares += off * off;
        }
        return Math.Sqrt(squares / count);
    }

    /// <summary>A calculation as long as those of real programs: which share of the last values lay far above the mean, smoothed and in percent.</summary>
    public static double[] ShareOfHighValues(double[] values, int width, int then, int last)
    {
        double[] means = Means(values, width);
        double[] spreads = Filled(values.Length, double.NaN);
        for (int end = width - 1; end < values.Length; end++) spreads[end] = Spread(values, end - width + 1, width);
        double[] high = Filled(values.Length, double.NaN);
        for (int i = 0; i < values.Length; i++)
            if (double.IsFinite(means[i])) high[i] = values[i] > means[i] + 2 * spreads[i] ? 1 : 0;
        double[] shares = Means(high, then);
        for (int i = 0; i < shares.Length; i++) shares[i] = 100 * shares[i];
        double[] smooth = Means(shares, last);
        for (int i = 0; i < smooth.Length; i++) smooth[i] = Math.Min(Math.Max(smooth[i], 0), 100);
        return smooth;
    }

    /// <summary>One loop after the other in the same method.</summary>
    public static int[] Gains(int[] values)
    {
        int[] steps = new int[values.Length];
        for (int i = 1; i < values.Length; i++) steps[i] = values[i] - values[i - 1];
        int total = 0;
        for (int i = 0; i < steps.Length; i++)
        {
            if (steps[i] > 0) total += steps[i];
            steps[i] = total;
        }
        return steps;
    }
}

/// <summary>Calculations with one mistake of the usual kind: what they give at the beginning depends on what comes later.</summary>
internal static class ProposedLoopsThatLookAhead
{
    public static double[] Shares(double[] values)
    {
        double all = 0;
        foreach (double value in values) all += value;
        double[] shares = new double[values.Length];
        for (int i = 0; i < values.Length; i++) shares[i] = values[i] / all;
        return shares;
    }

    public static int[] WithTheNext(int[] values)
    {
        int[] means = new int[values.Length];
        for (int i = 0; i < values.Length; i++) means[i] = i + 1 < values.Length ? (values[i] + values[i + 1]) / 2 : values[i];
        return means;
    }

    /// <summary>The first steps are left out, and how many depends on the length.</summary>
    public static int[] LaidFromTheEnd(int[] values)
    {
        int[] totals = new int[values.Length];
        int total = 0;
        for (int i = values.Length % 4; i < values.Length; i++) totals[i] = total += values[i];
        return totals;
    }

    /// <summary>Wrong for one length alone.</summary>
    public static int[] OtherForOneLength(int[] values)
    {
        int[] copy = new int[values.Length];
        for (int i = 0; i < values.Length; i++) copy[i] = values.Length == 7 ? values[i] + 1 : values[i];
        return copy;
    }

    public static List<int> OneMore(List<int> values)
    {
        var copy = new List<int>();
        foreach (int value in values) copy.Add(value);
        copy.Add(-1);
        return copy;
    }

    public static int[] LastCorrected(int[] values)
    {
        int[] copy = new int[values.Length];
        for (int i = 0; i < values.Length; i++) copy[i] = values[i];
        if (copy.Length > 0) copy[^1] = 0;
        return copy;
    }
}

/// <summary>Calculations of <see cref="ProposedLoops"/> written in another way. They give the same, and throw the same.</summary>
internal static class ProposedLoopsAgain
{
    private static int Sum(int[] values, int first, int last)
    {
        int sum = 0;
        for (int k = first; k <= last; k++) sum = values[k] + sum;
        return sum;
    }

    /// <summary>With another kind of loop, and a method of its own for the inner one.</summary>
    public static int[] Windows(int[] values, int width)
    {
        int[] sums = new int[values.Length];
        int end = width - 1;
        while (end < values.Length)
        {
            sums[end] = Sum(values, end + 1 - width, end);
            end = 1 + end;
        }
        return sums;
    }

    public static int[] MovingSum(int[] values, int width)
    {
        ArgumentOutOfRangeException.ThrowIfNegativeOrZero(width);
        int sum = 0;
        int[] sums = new int[values.Length];
        for (int i = 0; i < values.Length; i++)
        {
            if (i < width) sum += values[i];
            else sum += values[i] - values[i - width];
            sums[i] = sum;
        }
        return sums;
    }

    public static List<int> Records(List<int> values)
    {
        int most = int.MinValue;
        var records = new List<int>();
        for (int i = 0; i < values.Count; i++)
        {
            if (values[i] > most)
            {
                records.Add(values[i]);
                most = values[i];
            }
        }
        return records;
    }

    /// <summary>The number of halvings and steps upwards until a number is 1 or less. Nobody knows whether that always ends. The two ways to write it still do the same.</summary>
    public static int HalvingSteps(int number)
    {
        int steps = 0;
        while (number > 1)
        {
            number = number % 2 == 0 ? number / 2 : 3 * number + 1;
            steps++;
        }
        return steps;
    }

    public static int HalvingStepsWithBits(int number)
    {
        int steps = 0;
        for (; number > 1; steps++)
        {
            if ((number & 1) == 0) number >>= 1;
            else number = number * 3 + 1;
        }
        return steps;
    }
}

/// <summary>Calculations of <see cref="ProposedLoops"/> written in another way, each with a mistake.</summary>
internal static class ProposedLoopsAlmost
{
    /// <summary>One value too few.</summary>
    public static int[] Windows(int[] values, int width)
    {
        int[] sums = new int[values.Length];
        for (int end = width - 1; end < values.Length; end++)
        {
            int sum = 0;
            for (int i = end - width + 2; i <= end; i++) sum += values[i];
            sums[end] = sum;
        }
        return sums;
    }

    /// <summary>Another exception.</summary>
    public static int[] MovingSum(int[] values, int width)
    {
        if (width < 1) throw new ArgumentException("The width is too small.", nameof(width));
        int[] sums = new int[values.Length];
        int sum = 0;
        for (int i = 0; i < values.Length; i++)
        {
            sum += values[i];
            if (i >= width) sum -= values[i - width];
            sums[i] = sum;
        }
        return sums;
    }

    /// <summary>Takes a record that is only reached once more.</summary>
    public static List<int> Records(List<int> values)
    {
        var records = new List<int>();
        int most = int.MinValue;
        foreach (int value in values)
        {
            if (value < most) continue;
            most = value;
            records.Add(value);
        }
        return records;
    }
}

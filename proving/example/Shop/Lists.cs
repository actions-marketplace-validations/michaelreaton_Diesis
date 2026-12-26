// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;

namespace Shop;

public static class Lists
{
    /// <summary>The sum, modulo 2^64.</summary>
    public static long Sum(int[] numbers)
    {
        ArgumentNullException.ThrowIfNull(numbers);
        long sum = 0;
        foreach (int number in numbers) sum += number;
        return sum;
    }

    /// <summary>Whether a sorted list has a number, in a few steps.</summary>
    public static bool Has(int[] sorted, int number)
    {
        ArgumentNullException.ThrowIfNull(sorted);
        int low = 0, high = sorted.Length;
        while (low < high)
        {
            int middle = low + (high - low) / 2;
            if (sorted[middle] == number) return true;
            if (sorted[middle] < number) low = middle + 1;
            else high = middle;
        }
        return false;
    }
}

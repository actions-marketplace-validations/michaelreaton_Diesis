// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;

namespace Shop;

/// <summary>Prices are in cents.</summary>
public static class Pricing
{
    public static int Clamp(int price, int lowest, int highest)
    {
        if (lowest > highest) throw new ArgumentException("The lowest price is above the highest.", nameof(lowest));
        if (price < lowest) return lowest;
        return price > highest ? highest : price;
    }

    /// <summary>The price less a discount in percent, never below zero.</summary>
    public static int Discounted(int price, int percent)
    {
        ArgumentOutOfRangeException.ThrowIfNegative(price);
        if (percent < 0 || percent > 100) throw new ArgumentOutOfRangeException(nameof(percent));
        return (int)(price - (long)price * percent / 100);
    }

    /// <summary>Whether a year has a 29th of February, with one division.</summary>
    public static bool IsLeapYear(int year) => (year & (year % 25 == 0 ? 15 : 3)) == 0;

    /// <summary>The same as the calendar says it.</summary>
    public static bool IsLeapYearSimple(int year) => year % 4 == 0 && (year % 100 != 0 || year % 400 == 0);
}

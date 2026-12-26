// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;

namespace Shop;

/// <summary>How much there is of one article, in a shelf with a limit. An object with a rule that has to hold after every call.</summary>
public sealed class Stock
{
    public Stock(int capacity)
    {
        ArgumentOutOfRangeException.ThrowIfNegative(capacity);
        Capacity = capacity;
    }

    public int Capacity { get; }

    public int Count { get; private set; }

    /// <summary>Puts so many into the shelf, or none if they do not all fit.</summary>
    public bool Put(int amount)
    {
        if (amount < 0 || amount > Capacity - Count) return false;
        Count += amount;
        return true;
    }

    /// <summary>Takes up to so many out, and says how many.</summary>
    public int Take(int amount)
    {
        ArgumentOutOfRangeException.ThrowIfNegative(amount);
        int taken = Math.Min(amount, Count);
        Count -= taken;
        return taken;
    }
}

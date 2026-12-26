// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Collections.Generic;

namespace Shop;

/// <summary>So many of one thing, and what one of them costs. Nothing can change it once it is made.</summary>
public sealed record Line(int Count, decimal Price);

/// <summary>What a customer pays, kept up to date with each line.</summary>
public sealed class Till
{
    private readonly List<Line> _lines = [];
    private decimal _total;

    public decimal Total => _total;

    public void Add(Line line)
    {
        _lines.Add(line);
        _total += line.Count * line.Price;
    }

    /// <summary>The total as it is defined.</summary>
    public decimal TotalAfresh()
    {
        decimal total = 0;
        foreach (Line line in _lines) total += line.Count * line.Price;
        return total;
    }
}

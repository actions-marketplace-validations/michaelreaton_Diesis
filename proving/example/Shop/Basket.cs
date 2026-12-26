// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

namespace Shop;

/// <summary>Prices, and their total, which is kept up to date with each price. The array grows when it is full.</summary>
public sealed class Basket
{
    private int[] _prices = new int[4];
    private int _count;
    private long _total;

    public int Count => _count;

    public long Total => _total;

    public void Add(int price)
    {
        if (_count == _prices.Length)
        {
            var more = new int[_count * 2];
            for (int i = 0; i < _count; i++) more[i] = _prices[i];
            _prices = more;
        }
        _prices[_count++] = price;
        _total += price;
    }

    /// <summary>The total as it is defined.</summary>
    public long TotalAfresh()
    {
        long total = 0;
        for (int i = 0; i < _count; i++) total += _prices[i];
        return total;
    }
}

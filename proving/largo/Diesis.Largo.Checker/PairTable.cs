// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using Core = Diesis.Rules.Rules;

namespace Diesis.Largo;

/// <summary>Finds the pair of a value. It only keeps the numbers of the pairs, because the rules know the values: four bytes for an entry, where a dictionary takes twenty.</summary>
internal sealed class PairTable(Core core)
{
    // Zero is no pair.
    private int[] _slots = new int[1 << 12];
    private int _count;

    /// <summary>The pair of this value, or zero.</summary>
    public int Find(int value)
    {
        for (int at = Place(value); ; at = (at + 1) & (_slots.Length - 1))
        {
            int pair = _slots[at];
            if (pair == 0 || core.PairAt(pair).Value == value) return pair;
        }
    }

    /// <summary>Adds a pair for a value that has none.</summary>
    public void Add(int pair)
    {
        if (++_count > _slots.Length - (_slots.Length >> 2))
        {
            int[] old = _slots;
            _slots = new int[old.Length * 2];
            foreach (int other in old)
            {
                if (other != 0) Put(other);
            }
        }
        Put(pair);
    }

    /// <summary>Takes out a pair that is there. The rules still have to know its value, and those of all others.</summary>
    public void Remove(int pair)
    {
        int last = _slots.Length - 1;
        int hole = Place(core.PairAt(pair).Value);
        while (_slots[hole] != pair) hole = (hole + 1) & last;
        _count--;
        // What stands behind it moves up, unless its own place is behind the hole.
        for (int at = (hole + 1) & last; _slots[at] != 0; at = (at + 1) & last)
        {
            int home = Place(core.PairAt(_slots[at]).Value);
            if (((at - home) & last) < ((at - hole) & last)) continue;
            _slots[hole] = _slots[at];
            hole = at;
        }
        _slots[hole] = 0;
    }

    private void Put(int pair)
    {
        int at = Place(core.PairAt(pair).Value);
        while (_slots[at] != 0) at = (at + 1) & (_slots.Length - 1);
        _slots[at] = pair;
    }

    private int Place(int value) => (int)((ulong)(uint)value * 0x9E3779B97F4A7C15UL >> 32) & (_slots.Length - 1);
}

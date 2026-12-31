// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;

namespace Diesis.Largo;

/// <summary>The items of one list by the marks of their keys, so that a search in the list need not walk through it. The list only gets longer at its beginning.</summary>
internal sealed class ListIndex
{
    private const int Chains = 1 << 20;

    /// <summary>For each chain: its newest entry, or zero.</summary>
    private readonly int[] _newest = new int[Chains];
    /// <summary>Four cells for each entry: the mark of its key, its key, its item, and the entry before it in the same chain. The first four are not used.</summary>
    private int[] _entries = new int[1 << 12];
    private int _end = 4;

    /// <summary>The newest entry in the chain for this mark, or zero.</summary>
    public int First(uint mark) => Seek(_newest[mark & Chains - 1], mark);
    /// <summary>The next one with this mark.</summary>
    public int Next(int entry, uint mark) => Seek(_entries[entry + 3], mark);
    public int Key(int entry) => _entries[entry + 1];
    public int Item(int entry) => _entries[entry + 2];

    /// <summary>The first entry with this mark, from this one on.</summary>
    private int Seek(int from, uint mark)
    {
        int entry = from;
        while (entry != 0 && _entries[entry] != (int)mark) entry = _entries[entry + 3];
        return entry;
    }

    public void Add(uint mark, int key, int item)
    {
        if (_end + 4 > _entries.Length)
        {
            int[] entries = new int[_entries.Length * 2];
            Array.Copy(_entries, entries, _entries.Length);
            _entries = entries;
        }
        uint chain = mark & Chains - 1;
        _entries[_end] = (int)mark;
        _entries[_end + 1] = key;
        _entries[_end + 2] = item;
        _entries[_end + 3] = _newest[chain];
        _newest[chain] = _end;
        _end += 4;
    }
}

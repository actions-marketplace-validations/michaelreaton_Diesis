// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;

namespace Diesis.Largo;

/// <summary>A set of trees, by their numbers: one bit for each number.</summary>
internal sealed class ValueSet
{
    private uint[] _words = new uint[1 << 15];

    internal void Add(int value)
    {
        int word = value >> 5;
        if (word >= _words.Length)
        {
            uint[] words = new uint[2 * word + 1];
            Array.Copy(_words, words, _words.Length);
            _words = words;
        }
        _words[word] |= 1u << (value & 31);
    }

    internal bool Has(int value)
    {
        int word = value >> 5;
        return word < _words.Length && (_words[word] >> (value & 31) & 1) != 0;
    }
}

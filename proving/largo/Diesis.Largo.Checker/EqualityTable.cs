// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

namespace Diesis.Largo;

/// <summary>What the search has found out about pairs of terms: the fact that they are equal, or that it did not find them equal.</summary>
internal sealed class EqualityTable
{
    // An entry counts if it has the number of now. So nothing needs to be cleared.
    private long[] _keys = new long[1 << 12];
    private int[] _answers = new int[1 << 12];
    private int[] _since = new int[1 << 12];
    private int _count;
    private int _now = 1;

    public void Clear()
    {
        _now++;
        _count = 0;
    }

    /// <summary>The answer, or zero.</summary>
    public int Find(int left, int right)
    {
        long key = Key(left, right);
        int last = _keys.Length - 1;
        for (int at = Place(key, last); _since[at] == _now; at = (at + 1) & last)
        {
            if (_keys[at] == key) return _answers[at];
        }
        return 0;
    }

    public void Set(int left, int right, int answer)
    {
        if (++_count * 2 > _keys.Length)
        {
            (long[] keys, int[] answers, int[] since) = (_keys, _answers, _since);
            (_keys, _answers, _since) = (new long[keys.Length * 2], new int[keys.Length * 2], new int[keys.Length * 2]);
            for (int i = 0; i < keys.Length; i++)
            {
                if (since[i] == _now) Put(keys[i], answers[i]);
            }
        }
        Put(Key(left, right), answer);
    }

    private void Put(long key, int answer)
    {
        int last = _keys.Length - 1;
        int at = Place(key, last);
        while (_since[at] == _now && _keys[at] != key) at = (at + 1) & last;
        (_keys[at], _answers[at], _since[at]) = (key, answer, _now);
    }

    private static long Key(int left, int right) => ((long)left << 32) | (uint)right;

    private static int Place(long key, int last) => (int)((ulong)(key * unchecked((long)0x9E3779B97F4A7C15UL)) >> 40) & last;
}

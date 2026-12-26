// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Collections.Generic;

namespace Diesis.Load.Compiled;

/// <summary>A number for each object of a library's files that was given one.</summary>
internal sealed class ObjectNumbers
{
    // An object begins at a multiple of eight. The tables grow by what is touched, as the pages of a file do.
    private const int BlockBits = 9, BlockMask = (1 << BlockBits) - 1;

    private readonly List<int[]?[]?> _files = [];

    /// <summary>The number of an object, or 0 when it has none.</summary>
    public int Of(CompiledValue value)
    {
        (CompiledFile file, long at) = value.Place;
        if (file.Number >= _files.Count || _files[file.Number] is not { } blocks) return 0;
        return blocks[at >> (BlockBits + 3)] is { } block ? block[(int)(at >> 3) & BlockMask] : 0;
    }

    public void Set(CompiledValue value, int number)
    {
        (CompiledFile file, long at) = value.Place;
        while (file.Number >= _files.Count) _files.Add(null);
        int[]?[] blocks = _files[file.Number] ??= new int[]?[checked((int)(file.Length >> (BlockBits + 3)) + 1)];
        int[] block = blocks[at >> (BlockBits + 3)] ??= new int[1 << BlockBits];
        block[(int)(at >> 3) & BlockMask] = number;
    }
}

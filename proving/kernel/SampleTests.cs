// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Numerics;
using Xunit;
using static Diesis.Kernel.Tests.KernelMethods;

namespace Diesis.Kernel.Tests;

/// <summary>
/// The same claims as in <see cref="ProofTests"/>, asked of samples. They run beside the proofs. When a method has changed, its proof does not fit any more, and these say within milliseconds
/// whether the change is wrong for one of the samples.
/// </summary>
public class SampleTests
{
    private static readonly uint[] s_edges = [0, 1, 2, 3, 255, 256, 257, 0x7FFF_FFFF, 0x8000_0000, 0x8000_0001, 0xFFFF_FFFE, 0xFFFF_FFFF];

    [Fact]
    public void Equality_keys_by_samples()
    {
        var unordered = new Dictionary<ulong, (uint, uint)>();
        var ordered = new Dictionary<ulong, (uint, uint)>();
        foreach (uint a in s_edges)
            foreach (uint b in s_edges)
            {
                Assert.Equal(ConversionKey(a, b), ConversionKey(b, a));
                (uint, uint) pair = a < b ? (a, b) : (b, a);
                if (!unordered.TryAdd(ConversionKey(a, b), pair)) Assert.Equal(unordered[ConversionKey(a, b)], pair);
                Assert.True(ordered.TryAdd(EqualityKey(new ExprId(a), new ExprId(b)), (a, b)), $"({a}, {b}) has the key of another pair.");
            }
    }

    [Fact]
    public void Plan_keys_by_samples()
    {
        var known = new Dictionary<ulong, (uint, int)>();
        foreach (uint term in s_edges)
            for (int level = 0; level < 33 * 256; level++)
            {
                ulong key = PlanKey(term, level);
                Assert.NotEqual(ulong.MaxValue, key);
                if (!known.TryAdd(key, (term, level % 256))) Assert.Equal(known[key], (term, level % 256));
            }
    }

    [Fact]
    public void Term_numbers_by_samples()
    {
        var random = new Random(1);
        for (int i = 0; i < 100_000; i++)
        {
            uint index = i < 1000 ? (uint)i : (uint)random.NextInt64(uint.MaxValue / 3 + 1L);
            ExprId term = Nth(index);
            Assert.Equal(3L * index, term.Value);
            Assert.Equal(index, Before(term.Value));
            int place = i < 1000 ? 2147483646 - i : random.Next(2147483647), from = From(place);
            Assert.InRange(from, place, place + 2L);
            Assert.Equal(0, from % 3);
        }
        Assert.Throws<OverflowException>(static () => From(2147483647));
        Assert.Throws<OverflowException>(static () => From(long.MaxValue));
    }

    [Fact]
    public void Ranks_by_samples()
    {
        var random = new Random(30);
        for (int i = 0; i < 20_000; i++)
        {
            ulong support = 0;
            for (int n = random.Next(33); n > 0; n--) support |= 1UL << random.Next(64);
            ulong subset = (ulong)random.NextInt64(long.MinValue, long.MaxValue);
            uint expected = 0;
            for (int bit = 0; bit < 64; bit++)
                if ((support >> bit & subset >> bit & 1) != 0) expected |= 1u << BitOperations.PopCount(support & ((1UL << bit) - 1));
            Assert.Equal(expected, RanksPortable(subset, support));
        }
    }
}

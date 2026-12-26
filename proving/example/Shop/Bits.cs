// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

namespace Shop;

/// <summary>Small integer methods of the kind that every project has, and tests with many inputs.</summary>
public static class Bits
{
    /// <summary>The number in the middle, without the overflow of <c>(a + b) / 2</c>.</summary>
    public static int Midpoint(int a, int b) => (int)(((long)a + b) >> 1);

    /// <summary>The next multiple of 8, by the low bits.</summary>
    public static uint AlignUp(uint size) => (size + 7) & ~7u;

    /// <summary>The next multiple of 8, by division.</summary>
    public static uint AlignUpSimple(uint size) => (size + 7) / 8 * 8;

    public static uint RotateLeft(uint x, int by) => (x << by) | (x >> (32 - by));

    public static uint RotateRight(uint x, int by) => (x >> by) | (x << (32 - by));

    public static uint Pack(ushort high, ushort low) => ((uint)high << 16) | low;

    public static ushort High(uint packed) => (ushort)(packed >> 16);

    public static ushort Low(uint packed) => (ushort)packed;
}

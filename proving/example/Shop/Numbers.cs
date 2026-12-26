// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

namespace Shop;

/// <summary>Methods with a loop, each of which has a simple description that is too slow to use.</summary>
public static class Numbers
{
    /// <summary>The greatest number that divides both.</summary>
    public static uint Gcd(uint a, uint b)
    {
        while (b != 0) (a, b) = (b, a % b);
        return a;
    }

    /// <summary>The power, modulo 2^32, with one round for each bit of the exponent.</summary>
    public static uint Power(uint x, uint exponent)
    {
        uint result = 1;
        while (exponent != 0)
        {
            if ((exponent & 1) != 0) result *= x;
            x *= x;
            exponent >>= 1;
        }
        return result;
    }

    /// <summary>The same with one round for each multiplication.</summary>
    public static uint PowerSimple(uint x, uint exponent)
    {
        uint result = 1;
        for (uint i = 0; i < exponent; i++) result *= x;
        return result;
    }

    /// <summary>The square root, rounded down, in sixteen rounds.</summary>
    public static uint SquareRoot(uint n)
    {
        uint low = 0, high = 65536;
        while (high - low > 1)
        {
            uint middle = (low + high) / 2;
            if ((ulong)middle * middle <= n) low = middle;
            else high = middle;
        }
        return low;
    }
}

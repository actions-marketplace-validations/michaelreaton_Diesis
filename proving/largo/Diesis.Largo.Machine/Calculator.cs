// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Numerics;

namespace Diesis.Largo;

internal static class Calculator
{
    private const int LengthLimit = 1 << 29;
    private const int PowerLimit = 1 << 25;

    public static BigInteger Calculate(int operation, BigInteger one, BigInteger other)
    {
        if (one.GetBitLength() > LengthLimit || other.GetBitLength() > LengthLimit) throw new InvalidOperationException("The number is too large.");
        if (operation == 1) return one + other;
        if (operation == 2) return one < other ? 0 : one - other;
        if (operation == 3) return one * other;
        if (operation == 4) return other.IsZero ? 0 : one / other;
        if (operation == 5) return other.IsZero ? one : one % other;
        if (operation == 8) return one < other ? other : one;
        if (operation == 9) return one < other ? one : other;
        if (operation == 10)
        {
            // For these the answer is known, however large the exponent is.
            if (one < 2) return other.IsZero ? 1 : one;
            if (other > PowerLimit || (one.GetBitLength() / 32 + 1) * (int)other > PowerLimit) throw new InvalidOperationException("The power is too large.");
            return BigInteger.Pow(one, (int)other);
        }
        if (operation == 11) return BigInteger.GreatestCommonDivisor(one, other);
        if (operation == 12) return one & other;
        if (operation == 13) return one | other;
        if (operation == 14) return one ^ other;
        if (other > LengthLimit)
        {
            // Nothing is left of a number that is shorter than this.
            if (operation == 16 || (operation == 15 && one.IsZero)) return 0;
            throw new InvalidOperationException("The number is too large.");
        }
        if (operation == 15) return one << (int)other;
        if (operation == 16) return one >> (int)other;
        throw new ArgumentOutOfRangeException(nameof(operation));
    }
}

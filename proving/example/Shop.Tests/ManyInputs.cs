// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Linq;
using System.Numerics;
using Xunit;

namespace Shop.Tests;

/// <summary>
/// The tests as they were before there were proofs: many inputs, and still not all. Each runs only when the code has changed since its proof was made. Then it
/// says whether the change is right, until there is a new proof.
/// </summary>
internal static class ManyInputs
{
    private const int Runs = 5_000_000;

    private static void Repeat(Action<Random> test)
    {
        var random = new Random(1);
        for (int i = 0; i < Runs; i++) test(random);
    }

    /// <summary>Small numbers as often as large ones.</summary>
    private static int Any(Random random) => (int)(random.NextInt64() >> (32 + random.Next(32)));

    private static void Equal<T>(T expected, T actual) where T : IEquatable<T>
    {
        // Assert.Equal alone takes most of the time.
        if (!expected.Equals(actual)) Assert.Equal(expected, actual);
    }

    public static void Midpoint() => Repeat(static random =>
    {
        int a = Any(random), b = Any(random);
        Equal((int)Math.Floor((a + (decimal)b) / 2), Bits.Midpoint(a, b));
    });

    public static void AlignUp() => Repeat(static random =>
    {
        uint size = (uint)Any(random);
        Equal(Bits.AlignUpSimple(size), Bits.AlignUp(size));
    });

    public static void Rotation() => Repeat(static random =>
    {
        uint x = (uint)Any(random);
        int bits = Any(random);
        Equal(x, Bits.RotateRight(Bits.RotateLeft(x, bits), bits));
    });

    public static void Pack() => Repeat(static random =>
    {
        ushort high = (ushort)Any(random), low = (ushort)Any(random);
        Equal(high, Bits.High(Bits.Pack(high, low)));
        Equal(low, Bits.Low(Bits.Pack(high, low)));
    });

    public static void Clamp() => Repeat(static random =>
    {
        int price = Any(random), a = Any(random), b = Any(random);
        int lowest = Math.Min(a, b), highest = Math.Max(a, b);
        Equal(Math.Max(lowest, Math.Min(price, highest)), Pricing.Clamp(price, lowest, highest));
    });

    public static void Discounted() => Repeat(static random =>
    {
        int price = Any(random) & int.MaxValue;
        int result = Pricing.Discounted(price, random.Next(101));
        if (result < 0 || result > price) Assert.Fail($"{price} became {result}.");
    });

    public static void LeapYear()
    {
        for (int year = -10_000_000; year <= 10_000_000; year++) Equal(Pricing.IsLeapYearSimple(year), Pricing.IsLeapYear(year));
    }

    public static void Gcd() => Repeat(static random =>
    {
        uint a = (uint)Any(random), b = (uint)Any(random);
        Equal((uint)BigInteger.GreatestCommonDivisor(a, b), Numbers.Gcd(a, b));
    });

    public static void Power()
    {
        var random = new Random(1);
        for (int i = 0; i < 50_000; i++)
        {
            uint x = (uint)Any(random), exponent = (uint)random.Next(20_000);
            Equal(Numbers.PowerSimple(x, exponent), Numbers.Power(x, exponent));
        }
    }

    public static void SquareRoot() => Repeat(static random =>
    {
        ulong n = (uint)Any(random), root = Numbers.SquareRoot((uint)n);
        if (root * root > n || (root + 1) * (root + 1) <= n) Assert.Fail($"The square root of {n} is not {root}.");
    });

    public static void Stock() => Repeat(static random =>
    {
        var stock = new Stock(Any(random) & int.MaxValue);
        for (int step = 0; step < 8; step++)
        {
            int before = stock.Count, amount = Any(random);
            if (random.Next(2) == 0) Equal(before + (stock.Put(amount) ? amount : 0), stock.Count);
            else if (amount >= 0) Equal(before - stock.Take(amount), stock.Count);
            if (stock.Count < 0 || stock.Count > stock.Capacity) Assert.Fail($"{stock.Count} of {stock.Capacity}.");
        }
    });

    public static void Sum()
    {
        var random = new Random(1);
        for (int round = 0; round < 20_000; round++)
        {
            int[] numbers = [.. Enumerable.Range(0, random.Next(200)).Select(_ => Any(random))];
            long sum = Lists.Sum(numbers);
            Equal(numbers.Aggregate(0L, static (total, x) => total + x), sum);
            random.Shuffle(numbers);
            Equal(sum, Lists.Sum(numbers));
        }
    }

    public static void Has()
    {
        var random = new Random(1);
        for (int round = 0; round < 20_000; round++)
        {
            int[] sorted = [.. Enumerable.Range(0, random.Next(200)).Select(_ => random.Next(300)).Order()];
            for (int x = -1; x <= 300; x++) Equal(sorted.Contains(x), Lists.Has(sorted, x));
        }
    }

    /// <summary>After each price, the total has to be the one that is calculated afresh. That takes time with the square of the number of prices.</summary>
    public static void Basket()
    {
        var random = new Random(1);
        for (int round = 0; round < 20; round++)
        {
            var basket = new Basket();
            for (int i = 0; i < 10_000; i++)
            {
                basket.Add(Any(random));
                Equal(basket.TotalAfresh(), basket.Total);
            }
        }
    }

    public static void Till()
    {
        var random = new Random(1);
        for (int round = 0; round < 20; round++)
        {
            var till = new Till();
            for (int i = 0; i < 3_000; i++)
            {
                till.Add(new Line(random.Next(-5, 100), random.Next(1, 1_000_000) / 100m));
                Equal(till.TotalAfresh(), till.Total);
            }
        }
    }
}

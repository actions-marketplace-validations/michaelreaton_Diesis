// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;

namespace Diesis.Samples;

/// <summary>Methods with loops, in all the shapes that a compiler gives them. Every loop ends within a hundred rounds.</summary>
internal static class Loops
{
    /// <summary>Thirty-three questions, each inside the one before it.</summary>
    public static int Questions(int x, int y)
    {
        int depth = 0;
        if (y > 0) { depth++; if (x > 1) { depth += x; if (y > 2) { depth ^= y; if (x > 3) { depth++;
        if (y > 4) { depth += x; if (x > 5) { depth ^= y; if (y > 6) { depth++; if (x > 7) { depth += x;
        if (y > 8) { depth ^= y; if (x > 9) { depth++; if (y > 10) { depth += x; if (x > 11) { depth ^= y;
        if (y > 12) { depth++; if (x > 13) { depth += x; if (y > 14) { depth ^= y; if (x > 15) { depth++;
        if (y > 16) { depth += x; if (x > 17) { depth ^= y; if (y > 18) { depth++; if (x > 19) { depth += x;
        if (y > 20) { depth ^= y; if (x > 21) { depth++; if (y > 22) { depth += x; if (x > 23) { depth ^= y;
        if (y > 24) { depth++; if (x > 25) { depth += x; if (y > 26) { depth ^= y; if (x > 27) { depth++;
        if (y > 28) { depth += x; if (x > 29) { depth ^= y; if (y > 30) { depth++; if (x > 31) { depth += x;
        if (y > 32) depth ^= y;
        } } } } } } } } } } } } } } } } } } } } } } } } } } } } } } } }
        return depth;
    }

    /// <summary>More variables than there are digits.</summary>
    public static int Twelve(int n)
    {
        int a = 1, b = 2, c = 3, d = 4, e = 5, f = 6, g = 7, h = 8, i = 9, j = 10, k = 11;
        for (int round = 0; round < (n & 15); round++)
            (a, b, c, d, e, f, g, h, i, j, k) = (b ^ round, c, d, e, f, g, h, i, j, k + b, a - c);
        return a ^ (b << 1) ^ (c << 2) ^ (d << 3) ^ (e << 4) ^ (f << 5) ^ (g << 6) ^ (h << 7) ^ (i << 8) ^ (j << 9) ^ (k << 10);
    }

    public static int Sum(int n)
    {
        int s = 0;
        for (int i = 0; i < n && i < 100; i++) s += i;
        return s;
    }

    public static int WhileDown(uint n)
    {
        int c = 0;
        while (n != 0)
        {
            n >>= 1;
            c++;
        }
        return c;
    }

    public static int DoWhile(uint n)
    {
        int c = 0;
        do
        {
            c++;
            n /= 10;
        }
        while (n > 0);
        return c;
    }

    public static uint Gcd(uint a, uint b)
    {
        while (b != 0)
        {
            uint t = a % b;
            a = b;
            b = t;
        }
        return a;
    }

    public static int Break(int n, int k)
    {
        int i = 0;
        for (; i < 50; i++)
        {
            if (i * k > n) break;
        }
        return i;
    }

    public static int Continue(int n, bool odd)
    {
        int s = 0;
        for (int i = 0; i < 30; i++)
        {
            if ((i & 1) == 0 == odd) continue;
            if (i > n) continue;
            s += i;
        }
        return s;
    }

    public static int ReturnInside(int n)
    {
        for (int i = 1; i < 40; i++)
        {
            if (i * i >= n) return i;
        }
        return -1;
    }

    public static int Nested(int n)
    {
        int s = 0;
        for (int i = 0; i < 6; i++)
        {
            for (int j = i; j < 6; j++)
            {
                if (j == n) s += 10;
                s += i ^ j;
            }
        }
        return s;
    }

    public static int NestedOut(int n)
    {
        int s = 0;
        for (int i = 0; i < 6; i++)
        {
            for (int j = 0; j < 6; j++)
            {
                if (i * j == n) return s;
                if (j > i) break;
                s++;
            }
            s += 2;
        }
        return s;
    }

    public static int Two(int n)
    {
        int s = 0;
        for (int i = 0; i < 5; i++) s += n;
        for (int i = 0; i < 7; i++) s ^= i;
        return s;
    }

    public static int Before(int n)
    {
        int s;
        if (n > 5)
        {
            s = 1;
        }
        else
        {
            if (n == 3) throw new FormatException();
            s = n < -60 ? 0 : n;
        }
        for (int i = 0; s < 40 && i < 90; i++) s = (s * 2) + 1;
        return s;
    }

    public static int After(int n)
    {
        int s = n;
        while (s > 9 && s < 600) s -= 7;
        if (s == 5) throw new InvalidOperationException();
        return checked(s + 1);
    }

    public static int Throws(int n)
    {
        int s = 1;
        for (int i = 0; i < 40; i++) s = checked(s * n);
        return s;
    }

    public static bool IsPrime(int n)
    {
        if (n < 2) return false;
        for (int d = 2; d * d <= n && d < 60; d++)
        {
            if (n % d == 0) return false;
        }
        return true;
    }

    public static int BitCount(ulong x)
    {
        int c = 0;
        while (x != 0)
        {
            x &= x - 1;
            c++;
        }
        return c;
    }

    public static int Calls(int n)
    {
        int s = 0;
        for (int i = 0; i < 9; i++) s = Math.Max(s, i * n);
        return s;
    }

    public static int Either(int a, int b)
    {
        int x = 0;
        while (x < 20)
        {
            if (a > 0) x += 1;
            else if (b > 3) x += 2;
            else x += 5;
        }
        return x;
    }

    public static int Dead(int n)
    {
        int unused = 0, s = 0;
        for (int i = 0; i < 4; i++)
        {
            unused += n;
            s += i;
        }
        return s;
    }

    public static uint Hash(uint seed, int rounds)
    {
        uint h = seed;
        for (int i = 0; i < (rounds & 31); i++)
        {
            h ^= h << 13;
            h ^= h >> 17;
            h ^= h << 5;
        }
        return h;
    }
}

/// <summary>Loops that no test runs.</summary>
internal static class Endless
{
    public static int Forever(int n)
    {
        while (true) n++;
    }
}

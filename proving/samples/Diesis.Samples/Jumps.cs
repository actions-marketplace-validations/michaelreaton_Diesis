// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;

namespace Diesis.Samples;

/// <summary>Loops that a <c>goto</c> enters in the middle.</summary>
internal static class Jumps
{
    public static int IntoTheMiddle(int n, bool isLate)
    {
        int sum = 0, i = 0;
        n &= 15;
        if (isLate) goto middle;
    top:
        sum += i;
    middle:
        i++;
        sum = sum * 3 + 1;
        if (i < n) goto top;
        return sum;
    }

    public static int OnThreeWays(int n, int way)
    {
        int sum = way;
        n &= 7;
        if (way == 1) goto second;
        if (way == 2) goto third;
    first:
        sum += 2;
    second:
        sum *= 3;
        if (sum > 1000) return sum;
    third:
        sum -= n;
        if (n-- > 0) goto first;
        return sum;
    }

    /// <summary>Each part makes the message of an exception, so the one that is there twice does.</summary>
    public static int ThrownInTheMiddle(int n, bool isLate)
    {
        int sum = n & 63, i = 0;
        if (isLate) goto middle;
    top:
        if (sum > 40) throw new InvalidOperationException($"{sum} before round {i}");
        sum += i;
    middle:
        i++;
        if (sum > 50) throw new ArgumentException($"{sum} in round {i}");
        sum = sum * 2 + 1;
        if (i < 5) goto top;
        return sum;
    }

    /// <summary>Each part puts a text together from five others, for which the compiler makes an array.</summary>
    public static int JoinedInTheMiddle(string a, string b, bool isLate)
    {
        int sum = 0, i = 0;
        if (isLate) goto middle;
    top:
        string other = b + "/" + a + "*" + b;
        sum += other.Length > 2 * i ? other[2 * i] * 3 : 1;
    middle:
        i++;
        string all = a + "-" + b + "+" + a;
        sum += all.Length + (all.Length > i ? all[i] : 0);
        if (i < 3) goto top;
        return sum;
    }

    /// <summary>The part that is entered has a loop itself.</summary>
    public static int WithALoopInside(int[] values, bool isLate)
    {
        int rounds = 0, all = 0;
        if (isLate) goto count;
    again:
        all -= rounds;
    count:
        for (int i = 0; i < values.Length; i++) all += values[i] ^ rounds;
        rounds++;
        if (rounds < 3) goto again;
        return all;
    }

    /// <summary>Each round of a usual loop has one that is entered in the middle.</summary>
    public static int InsideALoop(int[] values)
    {
        int all = 0;
        foreach (int value in values)
        {
            int left = value & 7;
            if (left > 4) goto lower;
        more:
            all += left;
        lower:
            left -= 2;
            all ^= value;
            if (left > 0) goto more;
        }
        return all;
    }

    public static int MakesArrays(int n, bool isLate)
    {
        int all = 0;
        int[] row = [n, 1];
        n &= 3;
        if (isLate) goto fill;
    next:
        all += row[1];
    fill:
        row = new int[2];
        row[1] = n + all;
        if (n-- > 0) goto next;
        return row[1];
    }

    public static void ChangesAnArray(int[] values, int from)
    {
        int at = from & 3;
        if (from < 0) goto write;
    step:
        at++;
    write:
        values[at] += from;
        if (at + 1 < values.Length) goto step;
    }

    public static int WalksAList(List<int> values, bool isLate)
    {
        int rounds = 0, all = 0;
        if (isLate) goto walk;
    again:
        all *= 2;
    walk:
        foreach (int value in values) all += value;
        if (++rounds < 3) goto again;
        return all;
    }

    /// <summary>Two loops share a part, and each is entered from outside.</summary>
    public static int Crossed(int n, int way)
    {
        int all = 0;
        n &= 7;
        if ((way & 1) == 0) goto two;
    one:
        all += 1;
        if ((way & 2) != 0 && n > 5) goto three;
    two:
        all += 10;
        if (n-- <= 0) return all;
        if ((all & 3) == 0) goto one;
    three:
        all += 100;
        if (n-- > 0) goto two;
        return all;
    }

    public static int BySwitch(int n, int way)
    {
        int all = 0;
        n &= 15;
        switch (way)
        {
            case 0: goto one;
            case 1: goto two;
            case 2: goto three;
            default: return -1;
        }
    one:
        all += n;
    two:
        all *= 2;
    three:
        all -= 3;
        n--;
        if (n > 8) goto two;
        if (n > 0) goto one;
        return all;
    }

    public static int FailsInside(int n, int by, bool isLate)
    {
        int all = 0;
        n &= 7;
        if (isLate) goto divide;
    top:
        all++;
    divide:
        all += 100 / (by + n);
        if (n-- > 0) goto top;
        return all;
    }

    /// <summary>What is written once more has no try block.</summary>
    public static int CaughtInside(int n, int by, bool isLate)
    {
        int all = 0;
        n &= 7;
        if (isLate) goto divide;
    top:
        all++;
    divide:
        try
        {
            all += 100 / (by + n);
        }
        catch (DivideByZeroException)
        {
            all--;
        }
        if (n-- > 0) goto top;
        return all;
    }
}

/// <summary>From each place where the loop is entered, a try block stands on the way to the other one.</summary>
internal static class RefusedJumps
{
    public static int CaughtOnBothWays(int n, int by, bool isLate)
    {
        int all = 0;
        n &= 7;
        if (isLate) goto second;
    first:
        try
        {
            all += 100 / (by + n);
        }
        catch (DivideByZeroException)
        {
            all--;
        }
    second:
        all *= 3;
        try
        {
            all += 100 / (by - n);
        }
        catch (DivideByZeroException)
        {
            all -= 2;
        }
        if (n-- > 0) goto first;
        return all;
    }
}

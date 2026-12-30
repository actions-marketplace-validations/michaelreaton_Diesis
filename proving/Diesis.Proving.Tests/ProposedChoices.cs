// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

namespace Diesis.Proving.Tests;

/// <summary>Claims about methods that choose an array, a place or a delegate, or go into the middle of a loop. <c>scripts/propose.sh</c> asks for their proofs.</summary>
internal static class ProposedChoices
{
    private static readonly int[] Usual = [0, 31, 59, 90], Leap = [0, 31, 60, 91];

    public static int DaysBefore(int month, bool isLeap)
    {
        int[] days = isLeap ? Leap : Usual;
        return days[month & 3];
    }

    public static int DaysBeforeOnTwoWays(int month, bool isLeap)
    {
        if (isLeap) return Leap[3 & month];
        return Usual[month & 3];
    }

    /// <summary>Forgets the day that a leap year has more after February.</summary>
    public static int DaysBeforeWrong(int month, bool isLeap) => (month & 3) switch { 0 => 0, 1 => 31, 2 => isLeap ? 60 : 59, _ => 90 };

    public static int RaiseOne(bool first, int a, int b)
    {
        ref int one = ref first ? ref a : ref b;
        one += 5;
        return (a * 3) ^ b;
    }

    public static int RaiseOneByIf(bool first, int a, int b) => first ? ((a + 5) * 3) ^ b : (a * 3) ^ (5 + b);

    public static int RaiseOneWrong(bool first, int a, int b) => first ? ((a + 5) * 3) ^ b : (a * 3) ^ b;

    public static void WriteToOne(int[] values, int[] others, bool isOther, int value)
    {
        int[] one = isOther ? others : values;
        one[0] = value * 2;
    }

    public static void WriteToOneTurned(int[] values, int[] others, bool isOther, int value)
    {
        if (isOther) others[0] = value + value;
        else values[0] = value + value;
    }

    /// <summary>The first round begins in the middle.</summary>
    public static int FromTheMiddle(int n, bool isLate)
    {
        int sum = 0, left = n & 7;
        if (isLate) goto middle;
    top:
        sum += left;
    middle:
        sum ^= 5;
        if (left-- > 0) goto top;
        return sum;
    }

    public static int FromTheMiddleTurned(int n, bool isLate)
    {
        int left = 7 & n, sum = 0;
        if (!isLate) goto top;
        goto middle;
    top:
        sum = left + sum;
    middle:
        sum = 5 ^ sum;
        if (left-- > 0) goto top;
        return sum;
    }

    /// <summary>Always begins at the top.</summary>
    public static int FromTheMiddleWrong(int n, bool _)
    {
        int sum = 0, left = n & 7;
        sum = (sum + left) ^ 5;
        while (left > 0)
        {
            left--;
            sum = (sum + left) ^ 5;
        }
        return sum;
    }
}

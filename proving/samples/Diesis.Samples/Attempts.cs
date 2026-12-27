// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;

namespace Diesis.Samples;

/// <summary>An object that a method changes before it fails.</summary>
public class Tank
{
    public int Level { get; set; }
    public int Fills { get; set; }

    public bool TryFill(int amount)
    {
        try
        {
            Fills++;
            Level = checked(Level + amount);
            return true;
        }
        catch (OverflowException)
        {
            return false;
        }
    }

    public int Drain(int by)
    {
        int before = Level;
        try
        {
            Level = 0;
            Level = before / by;
        }
        catch (DivideByZeroException)
        {
            before = Level - 1;
        }
        finally
        {
            Fills--;
        }
        return before;
    }
}

/// <summary>An exception of our own, which nothing here throws.</summary>
public class SpillException : Exception;

/// <summary>Methods that go on after an exception.</summary>
public static class Attempts
{
    public static int Divide(int a, int b) { try { return a / b; } catch (DivideByZeroException) { return 0; } }
    public static int DivideOrZero(int a, int b) { try { return a / b; } catch (ArithmeticException) { return 0; } }
    public static int DivideAnyhow(int a, int b) { try { return a / b; } catch (Exception) { return -1; } }
    public static int DivideSilently(int a, int b) { try { return a / b; } catch { return -2; } }
    public static int Saturate(int a, int b) { try { return checked(a + b); } catch (OverflowException) { return a < 0 ? int.MinValue : int.MaxValue; } }
    public static byte Shorten(int a) { try { return checked((byte)a); } catch (OverflowException) { return 255; } }
    public static int NotThis(int a, int b) { try { return a / b; } catch (IndexOutOfRangeException) { return 0; } }
    public static int NotOurs(int a, int b) { try { return a / b; } catch (SpillException) { return 0; } }

    public static int WhichOne(int a, int b)
    {
        try { return checked(a * a) / b; }
        catch (DivideByZeroException) { return 1; }
        catch (OverflowException) { return 2; }
    }

    public static int FirstThatFits(int a, int b)
    {
        try { return checked(a * a) / b; }
        catch (OverflowException) { return 1; }
        catch (ArithmeticException) { return 2; }
        catch (Exception) { return 3; }
    }

    /// <summary>What was written before the exception is there, and what comes after it is not.</summary>
    public static int Steps(int a, int b, int c)
    {
        int step = 0;
        try
        {
            step = 1;
            a /= b;
            step = 2;
            a = checked(a * c);
            step = 3;
        }
        catch (ArithmeticException)
        {
            step += 10;
        }
        return step + (a & 1);
    }

    /// <summary>The variable that the failing line would write keeps what it had.</summary>
    public static int Keeps(int a, int b)
    {
        int last = 7;
        try { last = a / b; } catch (DivideByZeroException) { }
        return last;
    }

    public static int Element(int[] values, int i) { try { return values[i]; } catch (IndexOutOfRangeException) { return -1; } }

    public static int FillsUpTo(int[] values, int count)
    {
        int i = 0;
        try
        {
            for (; i < count; i++) values[i] = i;
        }
        catch (IndexOutOfRangeException)
        {
            return -i;
        }
        return i;
    }

    public static int Nested(int a, int b, int c)
    {
        try
        {
            try { a /= b; }
            catch (OverflowException) { a = 5; }
            return a % c;
        }
        catch (DivideByZeroException)
        {
            return a - 1;
        }
    }

    /// <summary>An exception out of a block that catches goes on outside of it.</summary>
    public static int FailsAgain(int a, int b)
    {
        try
        {
            try { return a / b; }
            catch (DivideByZeroException) { return checked(a + 1); }
        }
        catch (OverflowException)
        {
            return -3;
        }
    }

    public static int Guard(int a)
    {
        try
        {
            if (a < -5) throw new ArgumentOutOfRangeException(nameof(a), "too low");
            if (a == 7) throw new InvalidOperationException("seven");
            return a;
        }
        catch (ArgumentException)
        {
            return 0;
        }
    }

    public static int Translated(int a, int b)
    {
        try { return a / b; }
        catch (DivideByZeroException problem) { throw new ArgumentException("no quotient", nameof(b), problem); }
    }

    /// <summary>One bad element does not end the loop.</summary>
    public static int SumOfQuotients(int[] values, int of)
    {
        int sum = 0;
        foreach (int value in values)
        {
            try { sum += of / value; }
            catch (DivideByZeroException) { continue; }
            sum++;
        }
        return sum;
    }

    public static int UntilItFails(List<int> values, int of)
    {
        int sum = 0;
        try
        {
            foreach (int value in values) sum += of / value;
        }
        catch (DivideByZeroException)
        {
            sum = ~sum;
        }
        return sum;
    }

    public static int Counts(int a, int b, ref int calls) { try { return a / b; } finally { calls++; } }
    public static int LastElement(int[] values) { try { return values[0]; } finally { values[0] = 1; } }

    public static int Both(int a, int b, ref int state)
    {
        try
        {
            state = 1;
            return a / b;
        }
        catch (DivideByZeroException)
        {
            state += 2;
            return 0;
        }
        finally
        {
            state *= 10;
        }
    }

    public static int FinallyThenCaught(int a, int b)
    {
        int seen = 0;
        try
        {
            try { a = checked(a - 1) / b; }
            finally { seen = seen * 2 + 1; }
            seen += 100;
        }
        catch (ArithmeticException)
        {
            seen += 50;
        }
        return seen + (a & 1);
    }

    /// <summary>What fails in the last block takes the place of what failed before.</summary>
    public static int FailsAtTheEnd(int a, int b, int c)
    {
        try
        {
            try { a /= b; }
            finally { a = checked(a + c); }
        }
        catch (OverflowException) { return 1; }
        catch (DivideByZeroException) { return 2; }
        return a;
    }

    public static int LeavesInManyWays(int[] values, int stop)
    {
        int seen = 0;
        for (int i = 0; i < values.Length; i++)
        {
            try
            {
                if (values[i] == stop) break;
                if (values[i] < 0) continue;
                if (values[i] == 100) return seen;
                seen += 100 / values[i];
            }
            finally
            {
                seen++;
            }
        }
        return -seen;
    }

    private static int Half(int a) => a >> 1;
    public static int CallsWhatCannotFail(int a, int b) { try { return Half(a) / b; } catch (DivideByZeroException) { return Half(b + 9); } }
    public static int NewArray(int a, int i) { try { int[] made = new int[4]; made[i] = a; return made[3]; } catch (Exception) { return -1; } }
    public static int NegativeLength(int count) { try { return new int[count % 8].Length; } catch (OverflowException) { return -1; } }
}

/// <summary>What a model cannot say about an exception that is caught, each because of one thing.</summary>
internal static class RefusedAttempts
{
    private static int Quotient(int a, int b) => a / b;
    private static void Sets(int[] into, int b) { into[0] = 1; into[1] = 1 / b; }
    public static int WithACondition(int a, int b) { try { return a / b; } catch (DivideByZeroException) when (a > 0) { return 0; } }
    public static int Again(int a, int b, ref int calls) { try { return a / b; } catch (DivideByZeroException) { calls++; throw; } }
    public static int CallsWhatFails(int a, int b) { try { return Quotient(a, b); } catch (DivideByZeroException) { return 0; } }
    public static int CallsWhatChanges(int[] into, int b) { try { Sets(into, b); } catch (DivideByZeroException) { return into[0]; } return 0; }
    public static int CallsThenFinally(int a, int b, ref int calls) { try { return Quotient(a, b); } finally { calls++; } }
    public static decimal OfDecimal(decimal a, decimal b) { try { return a / b; } catch (DivideByZeroException) { return 0; } }
    public static int AnyLength(int count) { try { return new int[count].Length; } catch (Exception) { return -1; } }
    public static int AnyCapacity(int count) { try { return new List<int>(count).Count; } catch (SystemException) { return -1; } }
    public static int Number(int a, int b) { try { return a / b; } catch (DivideByZeroException problem) { return problem.HResult; } }
    public static int InTheLast(int a, int b) { try { a++; } finally { try { a /= b; } catch (DivideByZeroException) { a = 0; } } return a; }
    public static int Locked(object gate, int a) { lock (gate) { return a + 1; } }
}

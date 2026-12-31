// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;

namespace Diesis.Samples;

/// <summary>An exception that is derived from another one of our own.</summary>
public class LeakException : SpillException;

/// <summary>An object that is asked, and counts how often.</summary>
public class Valve
{
    public int Level { get; set; }
    public int Asked { get; set; }

    public bool Opens(bool answer)
    {
        Asked++;
        return answer;
    }

    public bool TryPour(int by, bool really)
    {
        try
        {
            Level = checked(Level * by);
            return true;
        }
        catch (OverflowException) when (Opens(really))
        {
            Level = 0;
            return false;
        }
        catch (ArithmeticException)
        {
            Level = -Asked;
            return false;
        }
    }
}

/// <summary>Methods with a condition behind <c>catch</c>, and methods that throw a caught exception again.</summary>
public static class Conditions
{
    public static int TenBy(int x) { try { return 10 / x; } catch (DivideByZeroException) when (x == 0) { return 0; } }

    private static bool Note(ref int seen, int what, bool answer)
    {
        seen = (seen * 10) + what;
        return answer;
    }

    public static int WhenPositive(int a, int b) { try { return a / b; } catch (DivideByZeroException) when (a > 0) { return 0; } }
    public static int WithoutAType(int a, int b) { try { return a / b; } catch when (a > 0) { return 0; } }
    public static int NeverYes(int a, int b, ref int seen) { try { return a / b; } catch (Exception) when (Note(ref seen, 1, false)) { return 0; } }
    public static bool OneOfTwo(int a, int b, bool first) { try { return a / b > 1; } catch (DivideByZeroException) when (first ? a > 1 : a < -1) { return true; } }

    /// <summary>The conditions are asked one after the other until one says yes, and only those with the right type.</summary>
    public static int InOrder(int a, int b, bool first, bool second, ref int seen)
    {
        try { return checked(a * a) / b; }
        catch (DivideByZeroException) when (Note(ref seen, 1, first)) { return 1; }
        catch (ArithmeticException) when (Note(ref seen, 2, second)) { return 2; }
        catch (OverflowException) { return 3; }
        catch when (Note(ref seen, 4, first | second)) { return 4; }
    }

    public static int FromInsideOut(int a, int b, bool first, bool second, ref int seen)
    {
        try
        {
            try { return checked(a * a) / b; }
            catch (DivideByZeroException) when (Note(ref seen, 1, first)) { return 1; }
            catch (OverflowException) when (Note(ref seen, 2, first)) { return 2; }
        }
        catch (ArithmeticException) when (Note(ref seen, 3, second)) { return 3; }
        catch (DivideByZeroException) { return 5; }
    }

    public static int EitherType(int a, int b) { try { return checked(a * a) / b; } catch (Exception problem) when (problem is DivideByZeroException or IndexOutOfRangeException) { return 0; } }
    public static int NotThatType(int a, int b) { try { return checked(a * a) / b; } catch (Exception problem) when (problem is not OverflowException) { return 0; } }

    public static int OurOwn(int a)
    {
        try
        {
            if (a == 1) throw new LeakException();
            if (a == 2) throw new SpillException();
            if (a == 3) throw new ArgumentNullException(nameof(a));
            return a;
        }
        catch (Exception problem) when (problem is SpillException) { return problem is LeakException ? 10 : 20; }
        catch (ArgumentException problem) when (problem is not ArgumentNullException) { return 30; }
    }

    public static int ByType(int a, int b, int[] values)
    {
        try { return (checked(a * a) / b) + values[0]; }
        catch (Exception problem)
        {
            if (problem is DivideByZeroException) return 1;
            return problem is ArithmeticException ? 2 : 3;
        }
    }

    public static int CastToAnother(int a, int b)
    {
        try { return checked(a * a) / b; }
        catch (Exception problem)
        {
            try { return ((OverflowException)problem) is null ? 1 : 2; }
            catch (InvalidCastException) { return 3; }
        }
    }

    /// <summary>An exception in a condition is dropped, and the condition says no. What it wrote before stays.</summary>
    public static int FailsInTheCondition(int a, int b, int c)
    {
        int seen = 1;
        try
        {
            try { a /= b; }
            catch (DivideByZeroException) when ((seen = 5) > a / c) { return seen + 100; }
        }
        catch (ArithmeticException) { return seen; }
        return a;
    }

    public static int WritesInTheCondition(int[] values, int i, int b)
    {
        try { return values[i] / b; }
        catch (DivideByZeroException) when ((values[i] = 3) == 4) { return 1; }
        catch (DivideByZeroException) { return values[i]; }
    }

    public static int VariablesAsTheyWere(int a, int b)
    {
        int step = 1;
        try
        {
            step = 2;
            step = a / b;
            step = 3;
        }
        catch (DivideByZeroException) when (step++ == 2 && a > 0) { return step; }
        catch (DivideByZeroException) { return step * 100; }
        return step;
    }

    /// <summary>The condition is asked first, then the inner <c>finally</c> runs, and then the outer block.</summary>
    public static int SaysNoBeforeAFinally(int a, int b, ref int seen)
    {
        try
        {
            try { return a / b; }
            catch (DivideByZeroException) when (Note(ref seen, 1, a > 0)) { return 1; }
            finally { seen = (seen * 10) + 2; }
        }
        catch (ArithmeticException)
        {
            seen = (seen * 10) + 3;
            return 4;
        }
    }

    public static int BesideAFinally(int a, int b, ref int calls)
    {
        try
        {
            try { return a / b; }
            finally { calls += 2; }
        }
        catch (IndexOutOfRangeException) when (calls > 5) { return calls; }
        catch (ArithmeticException) { return calls + 1; }
    }

    public static int TriesTheNext(int[] values, int of, int most)
    {
        int i = 0;
        while (true)
        {
            try { return of / values[i]; }
            catch (DivideByZeroException) when (++i < most) { }
        }
    }

    public static int UpToASum(List<int> values, int of)
    {
        int sum = 0;
        foreach (int value in values)
        {
            try { sum += checked(of * value) / value; }
            catch (DivideByZeroException) when (sum < 100) { sum += 7; }
            catch (OverflowException)
            {
                sum++;
                if (sum > 50) throw;
            }
        }
        return sum;
    }

    public static int CountsAndThrows(int a, int b, ref int calls)
    {
        try { return a / b; }
        catch (DivideByZeroException)
        {
            calls++;
            throw;
        }
    }

    public static int ThrowsWhateverItWas(int a, int b, ref int calls)
    {
        try { return checked(a * a) / b; }
        catch
        {
            calls++;
            if (a > 0) throw;
            return 3;
        }
    }

    public static int ThrowsToTheOuterBlock(int a, int b)
    {
        int seen = 0;
        try
        {
            try { a = checked(a * a) / b; }
            catch (ArithmeticException)
            {
                seen = 1;
                throw;
            }
        }
        catch (DivideByZeroException) { seen += 2; }
        catch (OverflowException) { seen += 4; }
        return seen + (a & 8);
    }

    /// <summary>Each <c>throw;</c> throws what the block around it has caught, and not what was caught last.</summary>
    public static int ThrowsTheOneAround(int a, int b, int c)
    {
        try
        {
            try { return checked(a * a) / b; }
            catch (Exception)
            {
                try { a = 1 / c; }
                catch (DivideByZeroException)
                {
                    if (a > 0) throw;
                }
                throw;
            }
        }
        catch (OverflowException) { return 1; }
        catch (DivideByZeroException) { return a; }
    }

    public static int ThrowsInAnotherTry(int a, int b, int c)
    {
        int seen = 0;
        try { return checked(a * a) / b; }
        catch (Exception)
        {
            try
            {
                seen = 1 / c;
                throw;
            }
            catch (DivideByZeroException) { return seen + 20; }
            finally { seen++; }
        }
    }

    public static int WhenAndThrow(int a, int b, ref int calls)
    {
        try { return a / b; }
        catch (DivideByZeroException) when (a > 0)
        {
            calls++;
            throw;
        }
    }

    public static int ThrowsThroughAFinally(int a, int b, ref int calls)
    {
        try
        {
            try { return a / b; }
            catch (DivideByZeroException)
            {
                calls += 2;
                throw;
            }
        }
        finally
        {
            calls *= 3;
        }
    }

    public static int GivesUpLater(int[] values, int of)
    {
        for (int i = 0; ; i++)
        {
            try { return of / values[i]; }
            catch (DivideByZeroException)
            {
                if (i >= 2) throw;
            }
        }
    }
}

/// <summary>What a model cannot say about a condition behind <c>catch</c>.</summary>
internal static class RefusedConditions
{
    /// <summary>.NET asks the condition first and runs the <c>finally</c> then.</summary>
    public static int AskedBeforeAFinally(int a, int b, ref int calls)
    {
        try
        {
            try { return a / b; }
            finally { calls += 2; }
        }
        catch (DivideByZeroException) when (calls > 5) { return calls; }
    }

    public static int AskedAgainBeforeAFinally(int a, int b, ref int calls)
    {
        try
        {
            try { return a / b; }
            catch (DivideByZeroException) when (a > 0) { return 1; }
            finally { calls += 2; }
        }
        catch (ArithmeticException) when (calls > 5) { return calls; }
    }

    public static int AnyLength(int count, int by) { try { return new int[count].Length / by; } catch (Exception) when (count > 3) { return 0; } }
    public static int AnyLengthInTheCondition(int count, int by) { try { return 5 / by; } catch (DivideByZeroException) when (new int[count].Length > 3) { return 0; } }
    public static int Message(int a, int b) { try { return a / b; } catch (DivideByZeroException problem) when (problem.HResult == 5) { return 0; } }
    public static bool OtherType(int a, int b) { try { return a / b > 0; } catch (Exception problem) when (problem is IComparable) { return true; } }
}

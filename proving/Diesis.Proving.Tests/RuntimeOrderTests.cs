// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Numerics;
using System.Reflection;
using System.Reflection.Emit;
using System.Runtime.CompilerServices;
using System.Runtime.Intrinsics;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>
/// Expressions where .NET 10 and 11 drop or reorder an operand's effect (an exception, a write, or a loop/recursion)
/// around <c>Math.Min</c>/<c>Math.Max</c> with a constant <c>double.NaN</c>, <c>string.Equals</c> with a constant text, or a count of zeros,
/// alongside ordinary uses where .NET keeps the documented order.
/// </summary>
internal sealed class DoubleBox(double value)
{
    public double Value = value;
}

internal sealed class CounterBox(int count)
{
    public int Count = count;
}

internal sealed class NamedBox(string? name, int count)
{
    public string? Name = name;
    public int Count = count;
}

internal static class RuntimeOrderSamples
{
    private static readonly double HeldNaN = double.NaN;

    [MethodImpl(MethodImplOptions.NoInlining)]
    private static double ReadElement(double[] a, int i) => a[i];

    [MethodImpl(MethodImplOptions.NoInlining)]
    private static int ReadInt(int[] a, int i) => a[i];

    [MethodImpl(MethodImplOptions.NoInlining)]
    private static int PlusOne(int x) => unchecked(x + 1);

    [MethodImpl(MethodImplOptions.NoInlining)]
    private static int Combine(int x, bool flag) => flag ? unchecked(x + 1) : x;

    [MethodImpl(MethodImplOptions.NoInlining)]
    private static double Bump(CounterBox box)
    {
        box.Count = unchecked(box.Count + 1);
        return 1.0;
    }

    private static double BumpSmall(CounterBox box)
    {
        box.Count = unchecked(box.Count + 1);
        return 1.0;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private static double BumpRef(ref int count)
    {
        count = unchecked(count + 1);
        return 1.0;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private static int BumpInt(CounterBox box)
    {
        box.Count = unchecked(box.Count + 1);
        return 1;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private static int BumpIntRef(ref int count)
    {
        count = unchecked(count + 1);
        return 1;
    }

    private static double LoopCount(int n)
    {
        int i = n;
        while (i != 0) i = unchecked(i - 1);
        return 1.0;
    }

    private static double RecurseCount(int n) => n == 0 ? 1.0 : RecurseCount(unchecked(n - 1));

    // ---- Math.Min / Math.Max / double.Min / double.Max with constant NaN and an operand that has an effect (must be refused) ----

    public static double MinArrFirst(double[] a, int i) => Math.Min(a[i], double.NaN);
    public static double MinArrSecond(double[] a, int i) => Math.Min(double.NaN, a[i]);
    public static double MaxArrFirst(double[] a, int i) => Math.Max(a[i], double.NaN);
    public static double MaxArrSecond(double[] a, int i) => Math.Max(double.NaN, a[i]);
    public static double DoubleMinArrFirst(double[] a, int i) => double.Min(a[i], double.NaN);
    public static double DoubleMaxArrSecond(double[] a, int i) => double.Max(double.NaN, a[i]);
    public static float SingleMinArrFirst(float[] a, int i) => MathF.Min(a[i], float.NaN);
    public static float SingleMaxArrSecond(float[] a, int i) => Math.Max(float.NaN, a[i]);
    public static float SingleOfItsType(float[] a, int i) => float.Min(a[i], float.NaN);
    public static float SingleMinDivZero(int x, int y) => MathF.Min(x / y, float.NaN);
    public static float SingleNaNOfBits(float[] a, int i) => MathF.Max(BitConverter.Int32BitsToSingle(-1), a[i]);
    public static double MinDivZero(int x, int y) => Math.Min((double)(x / y), double.NaN);
    public static double MinCheckedOverflow(int x, int y) => Math.Min((double)checked(x + y), double.NaN);
    public static double MinThrowingHelper(double[] a, int i) => Math.Min(ReadElement(a, i), double.NaN);
    public static double MinExprWithArr(double[] a, int i) => Math.Min(a[i] + 1.0, double.NaN);
    public static double MinConditionalArr(bool flag, double[] a, int i) => Math.Min(flag ? a[i] : 1.0, double.NaN);
    public static double MinNullableBox(DoubleBox? box) => Math.Min(box!.Value, double.NaN);
    public static double MinNullableArrayLength(double[]? a) => Math.Max(a!.Length, double.NaN);
    public static double MinHeldNaN(double[] a, int i) => Math.Min(a[i], HeldNaN);
    public static double MinNaNOfBits(double[] a, int i) => Math.Min(a[i], BitConverter.Int64BitsToDouble(-1));
    public static double MaxNaNOfUnsignedBits(double[] a, int i) => Math.Max(BitConverter.UInt64BitsToDouble(0x7ff0000000000001), a[i]);
    public static double MinLocalArr(double[] a, int i)
    {
        double d = a[i];
        return Math.Min(d, double.NaN);
    }

    public static double MinUnusedResult(double[] a, int i)
    {
        _ = Math.Min(a[i], double.NaN);
        return 1.0;
    }

    public static double MinWriteFirst(CounterBox box) => Math.Min(Bump(box), double.NaN);
    public static double MinWriteSecond(CounterBox box) => Math.Min(double.NaN, Bump(box));
    public static double MaxWriteRef(ref int count) => Math.Max(BumpRef(ref count), double.NaN);
    public static double MinWriteSmall(CounterBox box) => Math.Min(BumpSmall(box), double.NaN);
    public static double MinWriteSum(CounterBox box) => Math.Min(Bump(box) + 1.0, double.NaN);
    public static double MinWriteHeldNaN(CounterBox box) => Math.Min(Bump(box), HeldNaN);
    public static double MinWriteLocal(CounterBox box)
    {
        double d = Bump(box);
        return Math.Min(d, double.NaN);
    }

    public static double MinLoopCallee(int n) => Math.Min(LoopCount(n), double.NaN);
    public static double MaxRecursiveCallee(int n) => Math.Max(double.NaN, RecurseCount(n));
    public static double MinSelfRecursive(int n) => n == 0 ? 1.0 : Math.Min(MinSelfRecursive(unchecked(n - 1)), double.NaN);

    // ---- The same beside a NaN that .NET finds out while it compiles (must be refused) ----

    public static float SingleNegated(float[] a) { float none = float.NaN; return MathF.Max(-none, a[0]); }
    public static float SingleOfADouble(float[] a) { double none = double.NaN; return MathF.Max((float)none, a[0]); }
    public static double SingleAsADouble(double[] a) { float none = float.NaN; return Math.Max(none, a[0]); }
    public static float SingleOfInfinities(float[] a) { float most = float.PositiveInfinity; return MathF.Min(most - most, a[0]); }
    public static float SingleOfTooLarge(float[] a) => SingleNothingOf(1e300, a);
    public static float SingleInACall(float[] a) => SingleWithFirst(float.NaN, a);
    public static float SingleOfALengthOfEither(bool first, int[] b, int[] c, float[] a) => SingleWithFirst(SingleWeightOfEither(float.NaN, first, b, c), a);
    private static float SingleWithFirst(float x, float[] a) => MathF.Max(x, a[0]);
    private static float SingleNothingOf(double x, float[] a) => MathF.Max((float)x - (float)x, a[0]);
    private static float SingleWeightOfEither(float weight, bool first, int[] b, int[] c) { int n = (first ? b : c).Length; return weight * n; }

    public static double MaxNegated(double[] a) { double none = double.NaN; return Math.Max(-none, a[0]); }
    public static double MaxPlusOne(double[] a) { double none = double.NaN; return Math.Max(a[0], none + 1); }
    public static double MinPlusGiven(double[] a, double x) { double none = double.NaN; return Math.Min(x + none, a[0]); }
    public static double MinOfInfinities(double[] a) { double all = double.PositiveInfinity; return Math.Min(all - all, a[0]); }
    public static double MaxOfZeros(double[] a) { double zero = 0; return Math.Max(zero / zero, a[0]); }
    public static double MaxOfWholeZeros(double[] a) { int zero = 0; return Math.Max((double)zero / zero, a[0]); }
    public static double MinRootBelowZero(double[] a) => Math.Min(Math.Sqrt(-1), a[0]);
    public static double MaxOfMax(double[] a) => Math.Max(Math.Max(double.NaN, 1), a[0]);
    public static double MaxOfBitsAndOne(double[] a, long bits) => Math.Max(BitConverter.Int64BitsToDouble(0x7ff8000000000000 | bits), a[0]) + MaxOfBits(a, 0);
    public static double MaxOfCall(double[] a) => Math.Max(NoNumber(), a[0]);
    public static double MaxOfChoice(double[] a, bool isBelow) => Math.Max(isBelow ? -double.NaN : double.NaN, a[0]);
    public static double MaxInACall(double[] a) => MaxWithFirst(double.NaN, a);
    public static double MaxInTwoCalls(double[] a) => MaxWithNegated(double.NaN, a);
    public static double MaxOfMeanInACall(double[] a) => MaxWithMean(0, 0, a);
    public static double MaxInALambda(double[] a) { Func<double, double> larger = x => Math.Max(x, a[0]); return larger(double.NaN); }
    public static double MaxOfPair(double[] a) => MaxWithSecond((1, double.NaN), a);

    // .NET need not know every part for it. It knows `n & 0` and `0 * n` for any n, the length of a text in the code, and a shifted zero.
    public static double MaxOfMaskedOut(int n, double[] a) => Math.Max(double.PositiveInfinity * (n & 0), a[0]);
    public static double MinOfTimesZero(int n, double[] a) => Math.Min(double.PositiveInfinity * (n * 0), a[0]);
    public static double MaxOfZeroTimes(long n, double[] a) => Math.Max(double.NegativeInfinity * (0 * n), a[0]);
    public static double MaxOfShiftedZero(int n, double[] a) { int zero = 0; return Math.Max(double.PositiveInfinity * (zero << n), a[0]); }
    public static double MinOfZeroShiftedBack(int n, double[] a) { int zero = 0; return Math.Min(a[0], double.PositiveInfinity * (zero >> n)); }
    public static double MaxOfAnEmptyText(double[] a) => Math.Max(double.PositiveInfinity * "".Length, a[0]);
    public static double MaxOfALengthLessTwo(double[] a) => Math.Max(double.PositiveInfinity * ("ab".Length - 2), a[0]);
    public static double MaxOfBitsWithoutOthers(long n, double[] a) => Math.Max(BitConverter.Int64BitsToDouble((n & 0) | 0x7ff8000000000000), a[0]);
    public static double MaxOfAWeightInACall(int count, double[] a) => MaxWithWeight(double.PositiveInfinity, count, 0, a);

    // There is one `ret` in each of these, and the model follows it once for each of the two arrays, or for each of the two methods. .NET has one calculation there.
    public static double MaxOfALengthOfEither(bool first, int[] b, int[] c, double[] a) => MaxWithFirst(WeightOfEither(double.NaN, first, b, c), a);
    public static double MaxWritesBesideEither(bool first, int[] b, int[] c, double[] a) { _ = MaxAndCount(WeightOfEither(double.NaN, first, b, c), a); return a[0]; }
    public static double MaxOfInfinitiesOfEither(bool first, int[] b, int[] c, double[] a) => MaxWithFirst(NothingOfEither(double.PositiveInfinity, first, b, c), a);
    public static double MaxOfEitherOrNull(bool first, int[] b, int[] c, double[] a) => MaxWithFirst(PerhapsOfEither(double.NaN, first, b, c)!.Value, a);
    public static double MaxOfEitherMethod(bool first, int n, double[] a) => MaxWithFirst(WeightByEither(double.NaN, first, n), a);

    public static double MaxOfEitherUnlessThrown(bool first, int[] b, int[] c, double[] a) => MaxWithFirst(WeightUnlessThrown(double.NaN, first, b, c), a);

    private static double WeightUnlessThrown(double weight, bool first, int[] b, int[] c) { int n = (first ? b : c).Length; return n > 9 ? throw new ArgumentException("too long") : weight * n; }
    private static double WeightOfEither(double weight, bool first, int[] b, int[] c) { int n = (first ? b : c).Length; return weight * n; }
    private static double NothingOfEither(double weight, bool first, int[] b, int[] c) { int n = (first ? b : c).Length; return weight - weight * 0 * n; }
    private static double? PerhapsOfEither(double weight, bool first, int[] b, int[] c) { int n = (first ? b : c).Length; return weight * n; }
    private static double WeightByEither(double weight, bool first, int n) { Func<int, int> next = first ? PlusOne : Same; return weight * next(n); }
    private static int Same(int n) => n;
    private static double MaxAndCount(double x, double[] a) => Math.Max(x, a[0] += 1);

    private static double MaxWithWeight(double weight, int count, int times, double[] a) => Math.Max(weight * (count * times), a[0]);
    private static double NoNumber() => -double.NaN;
    private static double MaxOfBits(double[] a, long bits) => Math.Max(BitConverter.Int64BitsToDouble(0x7ff8000000000000 | bits), a[0]);
    private static double MaxWithFirst(double x, double[] a) => Math.Max(x, a[0]);
    private static double MaxWithNegated(double x, double[] a) => MaxWithFirst(-x, a);
    private static double MaxWithMean(double sum, int count, double[] a) => Math.Max(sum / count, a[0]);
    private static double MaxWithSecond((int, double Value) pair, double[] a) => Math.Max(pair.Value, a[0]);

    // ---- Ordinary Math.Min / Math.Max uses (must stay modeled and agree with .NET) ----

    public static double MinParamWithNaN(double x) => Math.Min(x, double.NaN);
    public static double MaxNaNWithExpr(double x) => Math.Max(double.NaN, x + 1.0);
    public static float SingleParamWithNaN(float x) => MathF.Min(x, float.NaN);
    public static float SingleLargest(float[] a) { float best = float.NegativeInfinity; for (int i = 0; i < a.Length; i++) best = MathF.Max(best, a[i]); return best; }
    public static float SingleAtLeastARoot(float[] a) => MathF.Max(MathF.Sqrt(2), a[0]);
    public static float SingleAtLeastAnInfinity(float[] a) => SingleWithFirst((float)LargeNumber(), a);
    private static double LargeNumber() => 1e300;
    public static float SingleArrWithNumberOfBits(float[] a, int i) => MathF.Min(a[i], BitConverter.Int32BitsToSingle(1));
    public static double MinArrWithNumberOfBits(double[] a, int i) => Math.Min(a[i], BitConverter.Int64BitsToDouble(1));
    public static double MinArrWithVar(double[] a, int i, double y) => Math.Min(a[i], y);
    public static double MinWriteWithVar(CounterBox box, double y) => Math.Min(Bump(box), y);
    public static double MinAfterSeparateRead(double[] a, int i, double x)
    {
        _ = a[i];
        return Math.Min(x, double.NaN);
    }

    public static double MinAfterSeparateWrite(CounterBox box, double x)
    {
        _ = Bump(box);
        return Math.Min(x, double.NaN);
    }

    public static double MinAfterBranch(double[] a, int i, double x) => a[i] > 0 ? Math.Min(x, double.NaN) : 0.0;
    public static double MinNullableBoxChecked(DoubleBox? box) => box is null ? 0.0 : Math.Min(box.Value, double.NaN);

    public static double LargestFromTheLowest(double[] a)
    {
        double best = double.MinValue;
        foreach (double x in a) best = Math.Max(best, x);
        return best;
    }

    public static double LargestFromTheFirst(double[] a)
    {
        double best = a[0];
        for (int i = 1; i < a.Length; i++) best = Math.Max(best, a[i]);
        return best;
    }

    public static double LargestByCalls(int x, int last) => last is <= 0 or > 40 ? x : Math.Max(LargestByCalls(x, unchecked(last - 1)), checked(x + last));
    // What is calculated from a constant and from nothing that is no number is a number, however large or small it gets.
    public static double LargestThatFades(double[] a)
    {
        double best = 0;
        for (int i = 0; i < a.Length; i++) best = Math.Max(0.9 * best, a[i]);
        return best;
    }

    public static double LargestThatSinks(double[] a)
    {
        double best = 1;
        for (int i = 0; i < a.Length; i++) best = Math.Max(best - 0.1, a[i]);
        return best;
    }

    // .NET asks while it reads the code, and does not know what is in a variable then, also when each value of it could be known.
    [MethodImpl(MethodImplOptions.AggressiveOptimization)]
    public static double MaxInRounds(double[] a)
    {
        double best = double.NaN;
        for (int i = 0; i < 2; i++) best = Math.Max(best, a[i]);
        return best;
    }

    [MethodImpl(MethodImplOptions.AggressiveOptimization)]
    public static double AtLeastTheRootOfAnIndex(double[] a)
    {
        double all = 0;
        for (int i = 0; i < 4; i++) all += Math.Max(Math.Sqrt(i), a[i]);
        return all;
    }

    [MethodImpl(MethodImplOptions.AggressiveOptimization)]
    public static double AtLeastTheShare(double[] a)
    {
        double all = 0;
        for (int i = 0; i < 4; i++) all += Math.Max((double)i / (i + 1), a[i]);
        return all;
    }

    [MethodImpl(MethodImplOptions.AggressiveOptimization)]
    public static double AtLeastTheMean(double[] a)
    {
        double mean = 0;
        for (int n = 0; n < 4; n++) mean = Math.Max(mean / n, a[n]);
        return mean;
    }

    [MethodImpl(MethodImplOptions.AggressiveOptimization)]
    public static double AtLeastTheDifference(double[] a)
    {
        double x = 0, y = 0;
        for (int i = 0; i < 4; i++) (x, y) = (Math.Max(x - y, a[i]), x);
        return x;
    }

    [MethodImpl(MethodImplOptions.AggressiveOptimization)]
    public static double AtLeastAChoice(double[] a) => Math.Max(NoNumberFor(0), a[0]);

    private static double NoNumberFor(int n)
    {
        if (n == 0) return double.NaN;
        return n;
    }

    // The number goes through a variable of the method that is called, though there is one `ret`.
    public static double AtLeastASwitch(int n, double[] a) => MaxWithFirst(NumberBySwitch(n), a);
    public static double AtLeastAVariable(bool any, double[] a) => MaxWithFirst(PerhapsFive(any), a);
    private static double NumberBySwitch(int n) => n switch { 0 => 1, 1 => 2.5, _ => double.NaN };
    private static double PerhapsFive(bool any) { double number = double.NaN; if (any) number = 5; return number; }
    public static double AtLeastALengthOfEither(bool first, int[] b, int[] c, double[] a) => MaxWithFirst(WeightOfEither(0.5, first, b, c), a);
    public static double AtLeastARoot(double[] a) => Math.Max(Math.Sqrt(2), a[0]);
    public static double AtLeastANegated(double[] a) { double x = 5; return Math.Max(-x, a[0]); }
    public static double AtLeastAMasked(int n, double[] a) => Math.Max(2.5 * (n & 0), a[0]);
    public static double AtLeastAWeight(int count, double[] a) => MaxWithWeight(0.5, count, 2, a);
    public static double AtLeastZero(double[] a) => Math.Max(0, a[0]);
    public static double AtLeastACount(double[] a) => Math.Max(a.Length, a[0]);
    public static double MaxOfTwoReads(double[] a) => Math.Max(a[0], a[1]);
    public static double MaxOfAQuotient(double[] a, double x) => Math.Max(x / 3, a[0]);
    public static double MaxInACallWithANumber(double[] a) => MaxWithFirst(2.5, a);
    public static double LongestWay(double[] a, double[] b)
    {
        var best = new double[a.Length];
        for (int i = 1; i < a.Length; i++) best[i] = Math.Max(best[i - 1] + a[i], b[i]);
        return best.Length == 0 ? 0 : best[^1];
    }

    // What a method asked before can be known on each way through it. On the way where the operand always fails, the model does not come to the call at all.
    public static double MinOfANullableBoxAsked(DoubleBox? box) { bool isThere = box is not null; return Math.Min(box!.Value, double.NaN) + (isThere ? 1 : 0); }
    public static double MinOfANullableArrayAsked(double[]? a) { bool isThere = a is not null; return Math.Min(a!.Length, double.NaN) + (isThere ? 1 : 0); }
    public static double MinOfANullableListAsked(List<double>? list) { bool isThere = list is not null; return Math.Min(list!.Count, double.NaN) + (isThere ? 1 : 0); }
    public static double MinOfAnObjectAsked(object? given) { bool isBox = given is DoubleBox; return Math.Min(((DoubleBox)given!).Value, double.NaN) + (isBox ? 1 : 0); }
    public static (double, bool) MinOfANullableBoxAndAnswer(DoubleBox? box) { bool isThere = box is not null; return (Math.Min(box!.Value, double.NaN), isThere); }
    public static double MinWhereItIsOut(double[] a, int i, int n) { if ((uint)i < (uint)a.Length) n = unchecked(n + 1); return Math.Min(a[i], double.NaN) + n; }
    public static double MaxWhereItIsOutTurned(double[] a, int i, int n) { if ((uint)i < (uint)a.Length) n = unchecked(n + 1); return Math.Max(double.NaN, a[i]) + n; }

    // More than four texts go into an array before they are put together.
    public static double MinAfterFiveTexts(string a, string b, string c, string d, string e, double[] numbers, int i) { string all = a + b + c + d + e; return Math.Min(numbers[i] + all.Length, double.NaN); }
    public static double MaxAfterFiveTexts(string a, string b, string c, string d, string e, double[] numbers, int i) { string all = a + b + c + d + e; return Math.Max(numbers[i], double.NaN) + all.Length; }
    public static double MinBesideAnException(int[] a, int i) => Math.Min(MadeAfterARead(a, i) is not null ? 1 : 0, double.NaN);
    public static int EqualsBesideAnException(string? s, int[] a, int i) => WithAnswer(MadeAfterARead(a, i), s!.Equals("ab"));
    public static int EqualsOrdinalBesideAnException(string? s, int[] a, int i) => WithAnswer(MadeAfterARead(a, i), s!.Equals("ab", StringComparison.Ordinal));

    [MethodImpl(MethodImplOptions.NoInlining)]
    private static Exception MadeAfterARead(int[] a, int i)
    {
        if (a[i] < 0) return new ArgumentException("below zero");
        return new InvalidOperationException();
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private static int WithAnswer(Exception made, bool answer) => made is null ? -1 : answer ? 1 : 0;

    // ---- Instance string.Equals with constant text after an operand that has an effect (must be refused) ----

    public static int EqualsWhereItIsNull(string? s, int[] a, int k) { if (s == null) k = 99; return unchecked(a[k] + (s!.Equals("ab") ? 1 : 0)); }
    public static int EqualsOnlyOfNull(string? s, int n) { if (s == null) { n = 0; return unchecked(5 / n + (s!.Equals("ab") ? 1 : 0)); } return n; }
    public static bool EqualsWhereItIsNullInACall(string? s, int[] a, int k) { if (s == null) k = 99; return Combine(a[k], s!.Equals("ab")) > 1; }
    public static int EqualsAfterAnObjectAsked(object? given, string? s) { bool isBox = given is CounterBox; return unchecked(((CounterBox)given!).Count + (s!.Equals("ab") ? 1 : 0) + (isBox ? 1 : 0)); }
    public static int EqualsOrdinalAfterAnObjectAsked(object? given, string? s) { bool isBox = given is CounterBox; return unchecked(((CounterBox)given!).Count + (s!.Equals("ab", StringComparison.Ordinal) ? 1 : 0) + (isBox ? 1 : 0)); }

    // Where the two ways meet, the model no longer knows that only one of them has a text, and that the same one can divide.
    public static int EqualsWhereWaysMeet(bool flag, int[] a, int[] b)
    {
        int[] taken;
        string? s;
        int d;
        if (flag) { taken = a; s = null; d = 0; }
        else { taken = b; s = "xy"; d = 1; }
        try { return unchecked((taken.Length / d) + (s!.Equals("ab") ? 1 : 0)); }
        catch (DivideByZeroException) { return 10; }
        catch (NullReferenceException) { return 20; }
    }

    public static int EqualsOrdinalWhereWaysMeet(bool flag, int[] a, int[] b)
    {
        int[] taken;
        string? s;
        int n;
        if (flag) { taken = a; s = null; n = 1000; }
        else { taken = b; s = "xy"; n = 1; }
        try { return unchecked(checked((sbyte)n) + taken.Length + (s!.Equals("ab", StringComparison.Ordinal) ? 1 : 0)); }
        catch (OverflowException) { return 10; }
        catch (NullReferenceException) { return 20; }
    }

    public static int EqualsAfterArray(string? s, int[] a, int i) => unchecked(a[i] + (s!.Equals("ab") ? 1 : 0));
    public static int EqualsOrdinalAfterArray(string? s, int[] a, int i) => unchecked(a[i] + (s!.Equals("ab", StringComparison.Ordinal) ? 1 : 0));
    public static int EqualsEmptyAfterArray(string? s, int[] a, int i) => unchecked(a[i] + (s!.Equals("") ? 1 : 0));
    public static int EqualsAfterDivZero(string? s, int x, int y) => unchecked((x / y) + (s!.Equals("ab") ? 1 : 0));
    public static int EqualsAfterChecked(string? s, int x, int y) => unchecked(checked(x + y) + (s!.Equals("ab", StringComparison.Ordinal) ? 1 : 0));
    public static int EqualsAsSecondArg(string? s, int[] a, int i) => Combine(a[i], s!.Equals("ab"));
    public static int EqualsAfterPureCallOnArr(string? s, int[] a, int i) => unchecked(PlusOne(a[i]) + (s!.Equals("ab") ? 1 : 0));
    public static int EqualsAfterThrowingCall(string? s, int[] a, int i) => unchecked(ReadInt(a, i) + (s!.Equals("ab") ? 1 : 0));
    public static int EqualsAfterConditionalArr(bool flag, string? s, int[] a, int i) => unchecked((flag ? a[i] : 1) + (s!.Equals("ab") ? 1 : 0));
    public static int EqualsAfterWriteInTry(CounterBox box, string? s)
    {
        try { return unchecked(BumpInt(box) + (s!.Equals("ab") ? 1 : 0)); }
        catch (NullReferenceException) { return box.Count; }
    }

    public static int EqualsOrdinalAfterWriteInTry(CounterBox box, string? s)
    {
        try { return unchecked(BumpInt(box) + (s!.Equals("ab", StringComparison.Ordinal) ? 1 : 0)); }
        catch (NullReferenceException) { return box.Count; }
    }

    public static int EqualsAfterWrite(CounterBox box, string? s) => unchecked(BumpInt(box) + (s!.Equals("ab") ? 1 : 0));

    public static int EqualsAfterWriteRefInTry(ref int count, string? s)
    {
        try { return unchecked(BumpIntRef(ref count) + (s!.Equals("ab") ? 1 : 0)); }
        catch (NullReferenceException) { return count; }
    }

    public static int EqualsAfterWriteLocalInTry(CounterBox box, string? s)
    {
        try
        {
            int x = BumpInt(box);
            return unchecked(x + (s!.Equals("ab") ? 1 : 0));
        }
        catch (NullReferenceException)
        {
            return box.Count;
        }
    }

    // The whole comparison runs before what stands to its left, so this may not change the text either. The constant can come from the caller, when .NET puts the method in the place of the call.
    public static int EqualsVarAfterArray(string? s, string? other, int[] a, int i) => unchecked(a[i] + (s!.Equals(other) ? 1 : 0));
    public static int EqualsHandedAfterArray(string? s, int[] a, int i) => EqualsVarAfterArray(s, "ab", a, i);
    public static int StaticEqualsAfterItIsSet(NamedBox box) => unchecked(SetName(box) + (string.Equals(box.Name, "ab") ? 1 : 0));
    public static int StaticOrdinalAfterItIsSet(NamedBox box) => unchecked(SetName(box) + (string.Equals(box.Name, "ab", StringComparison.Ordinal) ? 1 : 0));
    public static int TurnedEqualsAfterItIsSet(NamedBox box) => unchecked(SetName(box) + ("ab".Equals(box.Name) ? 1 : 0));
    public static int TurnedOrdinalAfterItIsSet(NamedBox box) => unchecked(SetName(box) + (string.Equals("ab", box.Name, StringComparison.Ordinal) ? 1 : 0));
    public static int EqualsOfALocalThatIsSet(string? s)
    {
        string? text = s;
        return unchecked(SetText(ref text) + (string.Equals(text, "ab") ? 1 : 0));
    }

    public static int EqualsOfAParameterThatIsSet(string? s) => unchecked(SetText(ref s) + (string.Equals(s, "ab") ? 1 : 0));
    public static int EqualsOfAReferenceThatIsSet(ref string? s) => unchecked(SetText(ref s) + (string.Equals(s, "ab") ? 1 : 0));
    public static int EqualsOfAnElementAfterDivZero(string?[] a, int i, int n) => unchecked(n / i + (string.Equals(a[i], "ab") ? 1 : 0));
    public static int EqualsOfLettersThatAreSet(char[] a) => unchecked(SetFirst(a) + (new string(a).Equals("ab") ? 1 : 0));
    public static int EqualsOfANameAndAnAnswer(NamedBox box, string? s) => unchecked(SetName(box) + (string.Equals(box.Name, Same(s)) ? 1 : 0));
    public static int EqualsOfHandedText(NamedBox box) => IsNamed(box, "ab");
    public static int EqualsOfHandedTextTurned(NamedBox box) => IsNamedTurned(box, "ab");
    private static string? Same(string? s) => s is null || s.Length > 0 ? s : null;
    private static int IsNamed(NamedBox box, string? name) => unchecked(SetName(box) + (string.Equals(box.Name, name) ? 1 : 0));
    private static int IsNamedTurned(NamedBox box, string? name) => unchecked(SetName(box) + (string.Equals(name, box.Name) ? 1 : 0));

    [MethodImpl(MethodImplOptions.NoInlining)]
    private static int SetName(NamedBox box)
    {
        box.Name = "ab";
        return 1;
    }

    /// <summary>That the text is there is known only because an operand to the left has asked, and .NET compares before it asks.</summary>
    public static int EqualsAfterItsOwnQuestion(string? s, int[] a, int i) => unchecked((a[i] + s!.Length) + (s.Equals("ab") ? 1 : 0));

    public static int EqualsAfterAWriteAndItsOwnQuestion(CounterBox box, string? s)
    {
        try { return unchecked((BumpInt(box) + s!.Length) + (s.Equals("ab") ? 1 : 0)); }
        catch (NullReferenceException) { return box.Count; }
    }

    public static int EqualsOfNullAfterArray(int[] a, int i) => unchecked(a[i] + (((string?)null)!.Equals("ab") ? 1 : 0));

    /// <summary>In a block that catches, .NET calls the methods of its own library, and they can have an effect like any other.</summary>
    public static bool EqualsAfterADictionaryHasAnswered(string? first, int[] a, int i)
    {
        var known = new Dictionary<int, string?> { [1] = "ab" };
        string? s = first;
        try { return a[i] > 0; }
        catch (IndexOutOfRangeException) { return known.TryGetValue(1, out s) == string.Equals(s, "ab"); }
    }

    public static bool EqualsAfterLettersAreCopied(char c, int[] a, int i)
    {
        char[] letters = [c, 'y'];
        try { return a[i] > 0; }
        catch (IndexOutOfRangeException) { return "ab".AsSpan().TryCopyTo(letters) == new string(letters).Equals("ab"); }
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private static int SetText(ref string? text)
    {
        text = "ab";
        return 1;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private static int SetFirst(char[] letters)
    {
        letters[0] = 'a';
        return 1;
    }

    // ---- Ordinary string.Equals uses (must stay modeled and agree with .NET) ----

    // Nothing of what the block guards is left to do in a finally block.
    public static int EqualsInAFinallyBlock(string? s, int[] a, int i, CounterBox box)
    {
        try { return a[i]; }
        finally { if (s!.Equals("ab")) box.Count = 1; }
    }

    public static int EqualsInAFinallyBlockAfterAQuestion(string? s, int[] a, int i, CounterBox box)
    {
        try
        {
            return a[i];
        }
        finally
        {
            ArgumentNullException.ThrowIfNull(s);
            if (s.Equals("ab")) box.Count = 1;
        }
    }

    public static int ZerosInAFinallyBlock(int[] a, int i, int n, CounterBox box)
    {
        BumpIntRef(ref n);
        try { return a[i]; }
        finally { box.Count = BitOperations.LeadingZeroCount((uint)n); }
    }

    public static int ZerosOfOneMore(int[] a, int i, int n) => unchecked(a[i] + BitOperations.LeadingZeroCount((uint)++n) + n);
    public static int ZerosBeforeOneMore(int[] a, int i, int n) => unchecked(a[i] + BitOperations.LeadingZeroCount((uint)n++) + n);
    public static int EqualsAfterFiveTexts(string a, string b, string c, string d, string e, string? s, int[] numbers, int i) { string all = a + b + c + d + e; _ = numbers[i]; return s!.Equals("ab") ? all.Length : 0; }
    public static int LengthWhereItIsNull(string? s, int[] a, int k) { if (s == null) k = 99; return unchecked(a[k] + s!.Length); }

    // .NET leaves out the operand beside the constant NaN. Here only the one that stays has an effect.
    public static double MinOfAReadThatIsNaN(double[] a, int i, double x) => Math.Min(a[i] + double.NaN, x);
    public static double MinOfACallThatIsNaN(double[] a, int i) => Math.Min(ReadOrNaN(a, i), 1.0);
    public static double MaxOfAReadThatIsNaN(double[] a, int i, double x) => Math.Max(x, a[i] * double.NaN);

    [MethodImpl(MethodImplOptions.NoInlining)]
    private static double ReadOrNaN(double[] a, int i) => a[i] > 0 ? double.NaN : double.NaN;

    // What the block did before the exception is done when its catch or finally block begins.
    public static double MinInACatchBlock(double[] a, int i)
    {
        double x = 1.0;
        try { x = a[i]; _ = a[unchecked(i + 1)]; }
        catch (IndexOutOfRangeException) { return Math.Min(x, double.NaN); }
        return x;
    }

    public static int EqualsInACatchBlock(int[] a, int i, string? s)
    {
        int x = 0;
        try { x = a[i]; _ = a[unchecked(i + 1)]; }
        catch (IndexOutOfRangeException) { return unchecked(x + (s!.Equals("ab") ? 1 : 0)); }
        return x;
    }

    public static int EqualsOfAReadInAFinallyBlock(int[] a, int i, string? s, CounterBox box)
    {
        int x = 0;
        try { x = a[i]; return a[unchecked(i + 1)]; }
        finally { box.Count = unchecked(x + (s!.Equals("ab") ? 1 : 0)); }
    }

    // Behind a way that always fails nothing runs, and .NET has nothing there to run early.
    public static int LeastAfterADivision(int a, int b) { if (a == 0) return Math.Min(10 / a, b); return Math.Max(a, b); }
    public static int LeastAfterAnObjectThatIsMissing(CounterBox? box, int x, int y) { if (box is null) { _ = box!.Count; return Math.Min(x, y); } return box.Count; }
    public static decimal LeastDecimalAfterAnObjectThatIsMissing(CounterBox? box, decimal x, decimal y) { if (box is null) { _ = box!.Count; return Math.Min(x, y); } return x; }
    public static int LengthAfterADivision(string? s, int n) { if (n == 0) return unchecked(5 / n + s!.Length); return n; }
    public static int FirstLetterAfterADivision(string? s, int n) { if (n == 0) return unchecked(5 / n + (s!.StartsWith('a') ? 1 : 0)); return n; }
    public static int PartAfterADivision(string? s, int n) { if (n == 0) return unchecked(5 / n + s!.Substring(0).Length); return n; }

    public static int StaticEqualsAfterADivision(string? s, int n) { if (n == 0) return unchecked(5 / n + (string.Equals(s, "ab") ? 1 : 0)); return n; }
    public static double DistanceAfterADivision(int n, double x) => n == 0 ? 5 / n + Math.Abs(x) : x;
    public static double RootAfterADivision(int n, double x) => n == 0 ? 5 / n + Math.Sqrt(x) : x;

    // .NET compares first here, too, and reads the text for that, which can fail in another way.
    public static int StaticEqualsOfANameAfterADivision(NamedBox? box, int n) { if (n == 0) return unchecked(5 / n + (string.Equals(box!.Name, "ab") ? 1 : 0)); return n; }
    public static int StaticOrdinalOfANameAfterADivision(NamedBox? box, int n) { if (n == 0) return unchecked(5 / n + (string.Equals(box!.Name, "ab", StringComparison.Ordinal) ? 1 : 0)); return n; }
    public static int StaticEqualsTurnedAfterADivision(NamedBox? box, int n) { if (n == 0) return unchecked(5 / n + (string.Equals("ab", box!.Name) ? 1 : 0)); return n; }
    public static int StaticEqualsOfAnElementAfterADivision(string?[] a, int i, int n) { if (n == 0) return unchecked(5 / n + (string.Equals(a[i], "ab") ? 1 : 0)); return n; }
    public static int StaticEqualsOfAnElementAfterAnObjectThatIsMissing(NamedBox? box, string?[] a, int i) { if (box is null) return unchecked(box!.Count + (string.Equals(a[i], "ab") ? 1 : 0)); return box.Count; }
    public static int StaticEqualsWhereADivisionIsCaught(NamedBox? box, int n)
    {
        if (n != 0) return n;
        try { return unchecked(5 / n + (string.Equals(box!.Name, "ab") ? 1 : 0)); }
        catch (DivideByZeroException) { return 42; }
    }

    // What .NET puts in the place of more methods leaves an operand out as well.
    public static double MinMagnitudeAfterADivision(int n) => n == 0 ? Math.MinMagnitude(5 / n, double.NaN) : n;
    public static double MaxMagnitudeBeforeADivision(int n) => n == 0 ? double.MaxMagnitude(double.NaN, 5 / n) : n;
    public static int MinOfFloatsAfterADivision(int n) => n == 0 ? (int)MathF.Min(5 / n, float.NaN) : n;
    public static double MinOfNumbersAfterADivision(int n) => n == 0 ? double.MinNative(5 / n, double.NaN) : n;
    public static double MinOfVectorsAfterADivision(int n) => n == 0 ? Vector128.Min(Vector128.Create((double)(5 / n)), Vector128.Create(double.NaN)).ToScalar() : n;
    public static double MinMagnitudeWhereADivisionIsCaught(int n)
    {
        if (n != 0) return n;
        try { return Math.MinMagnitude(5 / n, double.NaN); }
        catch (DivideByZeroException) { return 42.0; }
    }

    // The method gives back what it got. So the same value lies on the stack before the call and after it.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static double Counted(double x, CounterBox box)
    {
        box.Count = unchecked(box.Count + 1);
        return x;
    }

    public static double MinOfACountedValue(CounterBox box, double x) => Math.Min(Counted(x, box), double.NaN);
    public static double MinOfTheSameValueAfterAWrite(CounterBox box, double x) => Math.Min(x, (double)(box.Count = 1) + double.NaN);
    public static double MinOfTheSameValueAfterAnElement(double[] a, int i, double x) => Math.Min(x, (a[i] = 1.0) + double.NaN);
    public static int EqualsWhereAnExceptionIsUsed(string? s, int[] a, int i)
    {
        try { return unchecked(a[i] + a[unchecked(i + 1)]); }
        catch (IndexOutOfRangeException e) { return unchecked((e is not null ? 1 : 0) + (s!.Equals("ab") ? 1 : 0)); }
    }
    public static int EqualsOfNullWithNullAfterArray(int[] a, int i) => unchecked(a[i] + (((string?)null)!.Equals((string?)null) ? 1 : 0));

    // What a static constructor calculates. .NET compiles it like any other method.
    public static int AfterEquals() => StartsWithEquals.Value;
    public static int AfterEqualsOfAnObject() => StartsWithEqualsOfAnObject.Value;
    public static int AfterACaughtDivision() => StartsWithACaughtDivision.Value;

    // .NET can run the static constructor of the class before it divides.
    public static int EqualsOfAFieldAfterADivision(int n) => n == 0 ? unchecked(5 / n + (string.Equals(NeverStarts.Text, "ab") ? 1 : 0)) : n;
    public static int EqualsOfAFieldWhereADivisionIsCaught(int n)
    {
        if (n != 0) return n;
        try { return unchecked(5 / n + (string.Equals(NeverStarts.Text, "ab") ? 1 : 0)); }
        catch (DivideByZeroException) { return 42; }
    }

    // .NET 11 can fail for a negative number before it divides, and with a constant .NET 10 and 11 give code that does not run.
    public static int Log2AfterADivision(int n, int x) => n == 0 ? unchecked(5 / n + int.Log2(x)) : n;
    public static long Log2OfALongAfterADivision(int n, long x) => n == 0 ? unchecked(5 / n + long.Log2(x)) : n;
    public static int Log2OfAConstantAfterADivision(int n)
    {
        if (n != 0) return n;
        try { return unchecked(5 / n + int.Log2(-1)); }
        catch (DivideByZeroException) { return 42; }
    }
    public static int Log2OfANativeNumberAfterADivision(int n, int x) => n == 0 ? unchecked(5 / n + (int)nint.Log2(x)) : n;
    public static int Log2OfANativeConstantAfterADivision(int n)
    {
        if (n != 0) return n;
        try { return unchecked(5 / n + (int)nint.Log2(-1)); }
        catch (DivideByZeroException) { return 42; }
    }
    public static int Log2ForATypeParameterAfterADivision(int x) => LogarithmOf(x);
    private static int LogarithmOf<T>(T x) where T : IBinaryInteger<T> { int zero = 0; return unchecked(5 / zero + (T.Log2(x) == T.Zero ? 1 : 0)); }
    public static int AfterZeros() => StartsWithZeros.Value;
    public static int AfterEqualsFirst() => StartsWithEqualsFirst.Value;
    public static int AfterAnOperator() => StartsWithAnOperator.Value;
    public static int AfterZerosOfAValue() => StartsWithZerosOfAValue.Value;

    // An exception that is only made does nothing that anyone sees.
    public static int EqualsBesideAMadeException(string? s) => unchecked((Made() is not null ? 1 : 0) + (s!.Equals("ab") ? 1 : 0));
    public static double MinBesideAMadeException() => Math.Min(Made() is not null ? 1.0 : 2.0, double.NaN);

    [MethodImpl(MethodImplOptions.NoInlining)]
    private static InvalidOperationException Made() => new InvalidOperationException();

    public static double MinOfReadsAsked(double[] a, int i, double x) { if ((uint)i < (uint)a.Length) x = 1; return Math.Min(a[i], x); }

    public static int TurnedEqualsAfterArray(string? s, int[] a, int i) => unchecked(a[i] + ("ab".Equals(s) ? 1 : 0));
    public static int StaticOrdinalAfterArray(string? s, int[] a, int i) => unchecked(a[i] + (string.Equals(s, "ab", StringComparison.Ordinal) ? 1 : 0));
    public static int EqualsOfTwoNamesAfterArray(NamedBox box, NamedBox other, int[] a, int i) => unchecked(a[i] + (string.Equals(box.Name, other.Name) ? 1 : 0));
    public static int EqualsOfANameBeforeItIsSet(NamedBox box) => unchecked((string.Equals(box.Name, "ab") ? 1 : 0) + SetName(box));
    public static bool OperatorEqualsAfterItIsSet(NamedBox box) => SetName(box) == 1 & box.Name == "ab";

    public static bool EqualsPlain(string? s) => s!.Equals("ab");
    public static int EqualsAfterSafeValue(string? s, int x) => unchecked(x + (s!.Equals("ab") ? 1 : 0));
    public static int StaticEqualsAfterArray(string? s, int[] a, int i) => unchecked(a[i] + (string.Equals(s, "ab") ? 1 : 0));
    public static int OperatorEqualsAfterArray(string? s, int[] a, int i) => unchecked(a[i] + (s == "ab" ? 1 : 0));
    public static int EqualsNullConstAfterArray(string? s, int[] a, int i) => unchecked(a[i] + (s!.Equals((string?)null) ? 1 : 0));
    public static int EqualsNonNullAfterArray(string? s, int[] a, int i) => s is null ? -1 : unchecked(a[i] + (s.Equals("ab") ? 1 : 0));
    public static int EqualsAfterShortCircuit(string? s, int[] a, int i) => a[i] >= 0 && s!.Equals("ab") ? 1 : 0;
    public static int EqualsBeforeArray(string? s, int[] a, int i) => unchecked((s!.Equals("ab") ? 1 : 0) + a[i]);
    public static int StartsWithCharAfterArray(string? s, int[] a, int i) => unchecked(a[i] + (s!.StartsWith('a') ? 1 : 0));
    public static int EqualsAfterBranchOnRead(string? s, int[] a, int i)
    {
        int x = a[i];
        if (x < 0) return -1;
        return unchecked(x + (s!.Equals("ab") ? 1 : 0));
    }

    public static int EqualsAfterDirectRefStoreInTry(ref int count, string? s)
    {
        try { return unchecked((count = 5) + (s!.Equals("ab") ? 1 : 0)); }
        catch (NullReferenceException) { return count; }
    }

    public static int EqualsOfTheEmptyTextAfterArray(string? s, int[] a, int i) => unchecked(a[i] + (string.Equals(s, string.Empty) ? 1 : 0));
    public static int ZerosBesideASpan(int[] a, int i, int n)
    {
        ReadOnlySpan<int> span = a;
        return unchecked(span[i] + BitOperations.LeadingZeroCount((uint)n));
    }

    public static int EqualsAfterNewObject(int x, string? s) => unchecked(new CounterBox(x).Count + (s!.Equals("ab") ? 1 : 0));

    // ---- Counts of zeros of a variable that an operand to the left changes (must be refused) ----

    public static int ZerosOfAParameterThatIsSet(int n) => unchecked(SetTo5(ref n) + BitOperations.LeadingZeroCount((uint)n));
    public static int ZerosOfAnIntThatIsSet(int n) => unchecked(SetTo5(ref n) + int.LeadingZeroCount(n));
    public static int ZerosBelowAnIntThatIsSet(int n) => unchecked(SetTo5(ref n) + int.TrailingZeroCount(n));
    public static int ZerosBelowALocalThatIsSet(int n)
    {
        int m = n;
        return unchecked(SetTo5(ref m) + BitOperations.TrailingZeroCount(m));
    }

    public static int ZerosAfterADictionaryHasAnswered(int first, int[] a, int i)
    {
        var known = new Dictionary<int, int> { [1] = 5 };
        int m = first;
        try { return a[i]; }
        catch (IndexOutOfRangeException) { return Both(known.TryGetValue(1, out m), BitOperations.LeadingZeroCount((uint)m)); }
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private static int Both(bool found, int count) => found ? 100 + count : count;

    // ---- Ordinary counts ----

    public static int ZerosAfterArray(int[] a, int i, int n) => unchecked(a[i] + BitOperations.LeadingZeroCount((uint)n));
    public static int ZerosBelowAFieldThatIsSet(CounterBox box) => unchecked(BumpInt(box) + BitOperations.TrailingZeroCount(box.Count));
    public static int ZerosOfAnElementAfterAReference(int[] a, int n)
    {
        int i = n;
        SetTo5(ref i);
        return BitOperations.LeadingZeroCount((uint)a[i]);
    }

    public static int OnesOfAParameterThatIsSet(int n) => unchecked(SetTo5(ref n) + BitOperations.PopCount((uint)n));
    public static int ZerosOfAParameterBeforeItIsSet(int n) => unchecked(BitOperations.LeadingZeroCount((uint)n) + SetTo5(ref n));

    [MethodImpl(MethodImplOptions.NoInlining)]
    private static int SetTo5(ref int count)
    {
        count = 5;
        return 1;
    }
}

/// <summary>What the static constructors below call.</summary>
internal static class Starts
{
    [MethodImpl(MethodImplOptions.NoInlining)]
    internal static int Rename(NamedBox box)
    {
        box.Name = "ab";
        return 1;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    internal static int SetOne(ref uint n)
    {
        n = 1;
        return 0;
    }
}

internal static class StartsWithEquals
{
    public static readonly int Value;

    static StartsWithEquals()
    {
        var box = new NamedBox("xy", 0);
        Value = unchecked(Starts.Rename(box) + (string.Equals(box.Name, "ab") ? 1 : 0));
    }
}

/// <summary>Its static constructor always fails.</summary>
internal static class NeverStarts
{
    public static readonly string Text = Fail();

    private static string Fail() => throw new InvalidOperationException();
}

internal static class StartsWithACaughtDivision
{
    public static readonly int Value = RuntimeOrderSamples.StaticEqualsWhereADivisionIsCaught(null, 0);
}

internal static class StartsWithEqualsOfAnObject
{
    public static readonly int Value;

    static StartsWithEqualsOfAnObject()
    {
        var box = new NamedBox("xy", 0);
        Value = unchecked(Starts.Rename(box) + (box.Name!.Equals("ab") ? 1 : 0));
    }
}

internal static class StartsWithZeros
{
    public static readonly int Value;

    static StartsWithZeros()
    {
        uint n = 0;
        Value = unchecked(Starts.SetOne(ref n) + BitOperations.LeadingZeroCount(n));
    }
}

internal static class StartsWithEqualsFirst
{
    public static readonly int Value;

    static StartsWithEqualsFirst()
    {
        var box = new NamedBox("xy", 0);
        Value = unchecked((string.Equals(box.Name, "ab") ? 10 : 20) + Starts.Rename(box));
    }
}

internal static class StartsWithAnOperator
{
    public static readonly int Value;

    static StartsWithAnOperator()
    {
        var box = new NamedBox("xy", 0);
        Value = unchecked(Starts.Rename(box) + (box.Name == "ab" ? 10 : 20));
    }
}

internal static class StartsWithZerosOfAValue
{
    public static readonly int Value;

    static StartsWithZerosOfAValue()
    {
        var box = new CounterBox(5);
        Value = unchecked(box.Count + BitOperations.LeadingZeroCount((uint)box.Count));
    }
}

public class RuntimeOrderTests
{
    private static readonly string Here = typeof(RuntimeOrderSamples).Assembly.Location;

    [Theory]
    [InlineData(nameof(RuntimeOrderSamples.MinArrFirst))]
    [InlineData(nameof(RuntimeOrderSamples.MinArrSecond))]
    [InlineData(nameof(RuntimeOrderSamples.MaxArrFirst))]
    [InlineData(nameof(RuntimeOrderSamples.MaxArrSecond))]
    [InlineData(nameof(RuntimeOrderSamples.DoubleMinArrFirst))]
    [InlineData(nameof(RuntimeOrderSamples.DoubleMaxArrSecond))]
    [InlineData(nameof(RuntimeOrderSamples.SingleMinArrFirst))]
    [InlineData(nameof(RuntimeOrderSamples.SingleMaxArrSecond))]
    [InlineData(nameof(RuntimeOrderSamples.SingleOfItsType))]
    [InlineData(nameof(RuntimeOrderSamples.SingleMinDivZero))]
    [InlineData(nameof(RuntimeOrderSamples.SingleNaNOfBits))]
    [InlineData(nameof(RuntimeOrderSamples.SingleNegated))]
    [InlineData(nameof(RuntimeOrderSamples.SingleOfADouble))]
    [InlineData(nameof(RuntimeOrderSamples.SingleAsADouble))]
    [InlineData(nameof(RuntimeOrderSamples.SingleOfInfinities))]
    [InlineData(nameof(RuntimeOrderSamples.SingleOfTooLarge))]
    [InlineData(nameof(RuntimeOrderSamples.SingleInACall))]
    [InlineData(nameof(RuntimeOrderSamples.SingleOfALengthOfEither))]
    [InlineData(nameof(RuntimeOrderSamples.MinDivZero))]
    [InlineData(nameof(RuntimeOrderSamples.MinCheckedOverflow))]
    [InlineData(nameof(RuntimeOrderSamples.MinThrowingHelper))]
    [InlineData(nameof(RuntimeOrderSamples.MinExprWithArr))]
    [InlineData(nameof(RuntimeOrderSamples.MinConditionalArr))]
    [InlineData(nameof(RuntimeOrderSamples.MinNullableBox))]
    [InlineData(nameof(RuntimeOrderSamples.MinNullableArrayLength))]
    [InlineData(nameof(RuntimeOrderSamples.MinHeldNaN))]
    [InlineData(nameof(RuntimeOrderSamples.MinNaNOfBits))]
    [InlineData(nameof(RuntimeOrderSamples.MaxNaNOfUnsignedBits))]
    [InlineData(nameof(RuntimeOrderSamples.MinLocalArr))]
    [InlineData(nameof(RuntimeOrderSamples.MinUnusedResult))]
    [InlineData(nameof(RuntimeOrderSamples.MinWriteFirst))]
    [InlineData(nameof(RuntimeOrderSamples.MinWriteSecond))]
    [InlineData(nameof(RuntimeOrderSamples.MaxWriteRef))]
    [InlineData(nameof(RuntimeOrderSamples.MinWriteSmall))]
    [InlineData(nameof(RuntimeOrderSamples.MinWriteSum))]
    [InlineData(nameof(RuntimeOrderSamples.MinWriteHeldNaN))]
    [InlineData(nameof(RuntimeOrderSamples.MinWriteLocal))]
    [InlineData(nameof(RuntimeOrderSamples.MinLoopCallee))]
    [InlineData(nameof(RuntimeOrderSamples.MaxRecursiveCallee))]
    [InlineData(nameof(RuntimeOrderSamples.MinSelfRecursive))]
    [InlineData(nameof(RuntimeOrderSamples.MaxNegated))]
    [InlineData(nameof(RuntimeOrderSamples.MaxPlusOne))]
    [InlineData(nameof(RuntimeOrderSamples.MinPlusGiven))]
    [InlineData(nameof(RuntimeOrderSamples.MinOfInfinities))]
    [InlineData(nameof(RuntimeOrderSamples.MaxOfZeros))]
    [InlineData(nameof(RuntimeOrderSamples.MaxOfWholeZeros))]
    [InlineData(nameof(RuntimeOrderSamples.MinRootBelowZero))]
    [InlineData(nameof(RuntimeOrderSamples.MaxOfMax))]
    [InlineData(nameof(RuntimeOrderSamples.MaxOfBitsAndOne))]
    [InlineData(nameof(RuntimeOrderSamples.MaxOfCall))]
    // The model has one number for both, and does not know that .NET has a variable there.
    [InlineData(nameof(RuntimeOrderSamples.MaxOfChoice))]
    [InlineData(nameof(RuntimeOrderSamples.MaxInACall))]
    [InlineData(nameof(RuntimeOrderSamples.MaxInTwoCalls))]
    [InlineData(nameof(RuntimeOrderSamples.MaxOfMeanInACall))]
    [InlineData(nameof(RuntimeOrderSamples.MaxInALambda))]
    [InlineData(nameof(RuntimeOrderSamples.MaxOfPair))]
    [InlineData(nameof(RuntimeOrderSamples.MaxOfMaskedOut))]
    [InlineData(nameof(RuntimeOrderSamples.MinOfTimesZero))]
    [InlineData(nameof(RuntimeOrderSamples.MaxOfZeroTimes))]
    [InlineData(nameof(RuntimeOrderSamples.MaxOfShiftedZero))]
    [InlineData(nameof(RuntimeOrderSamples.MinOfZeroShiftedBack))]
    [InlineData(nameof(RuntimeOrderSamples.MaxOfAnEmptyText))]
    [InlineData(nameof(RuntimeOrderSamples.MaxOfALengthLessTwo))]
    [InlineData(nameof(RuntimeOrderSamples.MaxOfBitsWithoutOthers))]
    [InlineData(nameof(RuntimeOrderSamples.MaxOfAWeightInACall))]
    [InlineData(nameof(RuntimeOrderSamples.MaxOfALengthOfEither))]
    [InlineData(nameof(RuntimeOrderSamples.MaxWritesBesideEither))]
    [InlineData(nameof(RuntimeOrderSamples.MaxOfInfinitiesOfEither))]
    [InlineData(nameof(RuntimeOrderSamples.MaxOfEitherOrNull))]
    [InlineData(nameof(RuntimeOrderSamples.MaxOfEitherMethod))]
    [InlineData(nameof(RuntimeOrderSamples.MaxOfEitherUnlessThrown))]
    [InlineData(nameof(RuntimeOrderSamples.MinOfANullableBoxAsked))]
    [InlineData(nameof(RuntimeOrderSamples.MinOfANullableArrayAsked))]
    [InlineData(nameof(RuntimeOrderSamples.MinOfANullableListAsked))]
    [InlineData(nameof(RuntimeOrderSamples.MinOfAnObjectAsked))]
    [InlineData(nameof(RuntimeOrderSamples.MinOfANullableBoxAndAnswer))]
    [InlineData(nameof(RuntimeOrderSamples.MinWhereItIsOut))]
    [InlineData(nameof(RuntimeOrderSamples.MaxWhereItIsOutTurned))]
    [InlineData(nameof(RuntimeOrderSamples.MinAfterFiveTexts))]
    [InlineData(nameof(RuntimeOrderSamples.MaxAfterFiveTexts))]
    [InlineData(nameof(RuntimeOrderSamples.MinBesideAnException))]
    [InlineData(nameof(RuntimeOrderSamples.MinOfACountedValue))]
    public void Min_or_Max_with_constant_NaN_and_an_operand_with_an_effect_is_refused(string method)
    {
        using CodeLibrary library = CodeLibrary.Beside(Here);
        CilMethod found = Assert.Single(CodeModels.Find(library.Open(Here), $"{typeof(RuntimeOrderSamples).FullName}.{method}"));
        Assert.Contains("NaN", Assert.Throws<NotModeledException>(() => new CodeModels().Add(found)).Construct, StringComparison.Ordinal);
    }

    /// <summary>Where a way comes to them, they have no model. So the refusal counts also where the operand before them always fails.</summary>
    [Theory]
    [InlineData(nameof(RuntimeOrderSamples.MinMagnitudeAfterADivision), "a method that the runtime replaces")]
    [InlineData(nameof(RuntimeOrderSamples.MaxMagnitudeBeforeADivision), "a method that the runtime replaces")]
    [InlineData(nameof(RuntimeOrderSamples.MinOfFloatsAfterADivision), "Math.Min or Math.Max with NaN and an operand that has an effect")]
    [InlineData(nameof(RuntimeOrderSamples.MinOfNumbersAfterADivision), "a method that the runtime replaces")]
    [InlineData(nameof(RuntimeOrderSamples.MinOfVectorsAfterADivision), "Math.Min or Math.Max with NaN and an operand that has an effect")]
    [InlineData(nameof(RuntimeOrderSamples.MinMagnitudeWhereADivisionIsCaught), "a method that the runtime replaces")]
    [InlineData(nameof(RuntimeOrderSamples.EqualsOfAFieldAfterADivision), "string.Equals with a constant text after an operand that has an effect")]
    [InlineData(nameof(RuntimeOrderSamples.EqualsOfAFieldWhereADivisionIsCaught), "string.Equals with a constant text after an operand that has an effect")]
    [InlineData(nameof(RuntimeOrderSamples.Log2AfterADivision), MethodTranslator.SignedLogarithm)]
    [InlineData(nameof(RuntimeOrderSamples.Log2OfALongAfterADivision), MethodTranslator.SignedLogarithm)]
    [InlineData(nameof(RuntimeOrderSamples.Log2OfAConstantAfterADivision), MethodTranslator.SignedLogarithm)]
    [InlineData(nameof(RuntimeOrderSamples.Log2OfANativeNumberAfterADivision), MethodTranslator.SignedLogarithm)]
    [InlineData(nameof(RuntimeOrderSamples.Log2OfANativeConstantAfterADivision), MethodTranslator.SignedLogarithm)]
    [InlineData(nameof(RuntimeOrderSamples.Log2ForATypeParameterAfterADivision), MethodTranslator.SignedLogarithm)]
    public void What_the_runtime_puts_in_the_place_of_a_method_may_leave_out_an_operand_that_always_fails(string method, string construct)
        => Assert.Equal(construct, RefusalOf(method));

    /// <summary>Where a static constructor has no model, it is followed instruction by instruction, one operand after the other. The answer names what stands in the way of the model.</summary>
    [Theory]
    [InlineData(nameof(RuntimeOrderSamples.AfterEquals), "string.Equals with a constant text after an operand that has an effect")]
    [InlineData(nameof(RuntimeOrderSamples.AfterEqualsOfAnObject), "string.Equals with a constant text after an operand that has an effect")]
    [InlineData(nameof(RuntimeOrderSamples.AfterACaughtDivision), "string.Equals with a constant text after an operand that has an effect")]
    [InlineData(nameof(RuntimeOrderSamples.AfterZeros), "LeadingZeroCount beside a variable that another operand may change")]
    public void A_static_constructor_with_a_call_that_NET_may_run_first_is_refused(string method, string construct)
        => Assert.Equal($"a static constructor with {construct}", RefusalOf(method));

    /// <summary>
    /// .NET knows the number that a method returns when the calculation runs straight into the only <c>ret</c>. A jump to the next instruction is none to it. After any other jump, and out of a variable, it does not know the
    /// number any more. Compilers write some of these forms and not others, so the code is written here instruction by instruction.
    /// </summary>
    [Theory]
    [InlineData("straight on", true)]
    [InlineData("over nothing", true)]
    [InlineData("by a jump to the next one", true)]
    [InlineData("by a jump back", false)]
    [InlineData("by two ways", false)]
    [InlineData("by a switch", false)]
    [InlineData("out of a variable", false)]
    [InlineData("out of a variable by a jump to the next one", false)]
    [InlineData("out of a variable over nothing", false)]
    public void Only_a_calculation_that_runs_straight_into_the_end_is_known_where_the_call_stands(string way, bool isKnown)
        => KeptDelegateTests.Check(isKnown ? "Math.Min or Math.Max with NaN and an operand that has an effect" : null, "Use", module =>
        {
            TypeBuilder user = KeptDelegateTests.Class(module, "User", false);
            MethodBuilder called = user.DefineMethod("Times", MethodAttributes.Public | MethodAttributes.Static, typeof(double), [typeof(double), typeof(int), typeof(int[]), typeof(int[])]);
            ILGenerator code = called.GetILGenerator();
            Label start = code.DefineLabel(), end = code.DefineLabel(), isSmall = code.DefineLabel(), isChosen = code.DefineLabel();
            LocalBuilder kept = code.DeclareLocal(typeof(double));
            if (way == "by a jump back")
            {
                code.Emit(OpCodes.Br_S, start);
                code.MarkLabel(end);
                code.Emit(OpCodes.Ret);
                code.MarkLabel(start);
            }
            code.Emit(OpCodes.Ldarg_0);
            code.Emit(OpCodes.Ldarg_1);
            code.Emit(OpCodes.Ldc_I4_1);
            code.Emit(OpCodes.Ble_S, isSmall);
            code.Emit(OpCodes.Ldarg_2);
            code.Emit(OpCodes.Br_S, isChosen);
            code.MarkLabel(isSmall);
            code.Emit(OpCodes.Ldarg_3);
            code.MarkLabel(isChosen);
            code.Emit(OpCodes.Ldlen);
            code.Emit(OpCodes.Conv_R8);
            code.Emit(OpCodes.Mul);
            if (way.StartsWith("out of a variable", StringComparison.Ordinal)) code.Emit(OpCodes.Stloc, kept);
            if (way.StartsWith("out of a variable", StringComparison.Ordinal)) code.Emit(OpCodes.Ldloc, kept);
            if (way.EndsWith("over nothing", StringComparison.Ordinal)) code.Emit(OpCodes.Nop);
            if (way is "by two ways" or "by a switch") code.Emit(OpCodes.Ldarg_1);
            if (way == "by two ways") code.Emit(OpCodes.Brtrue_S, end);
            if (way == "by a switch") code.Emit(OpCodes.Switch, [end]);
            if (way is "by two ways" or "by a switch") code.Emit(OpCodes.Nop);
            if (way.EndsWith("by a jump to the next one", StringComparison.Ordinal) || way == "by a jump back") code.Emit(OpCodes.Br_S, end);
            if (way != "by a jump back")
            {
                code.MarkLabel(end);
                code.Emit(OpCodes.Ret);
            }
            code = user.DefineMethod("Use", MethodAttributes.Public | MethodAttributes.Static, typeof(double), [typeof(int), typeof(int[]), typeof(int[])]).GetILGenerator();
            code.Emit(OpCodes.Ldc_R8, double.NaN);
            code.Emit(OpCodes.Ldarg_0);
            code.Emit(OpCodes.Ldarg_1);
            code.Emit(OpCodes.Ldarg_2);
            code.Emit(OpCodes.Call, called);
            code.Emit(OpCodes.Ldc_I4, 1000);
            code.Emit(OpCodes.Ldarg_0);
            code.Emit(OpCodes.Div);
            code.Emit(OpCodes.Conv_R8);
            code.Emit(OpCodes.Call, typeof(Math).GetMethod("Max", [typeof(double), typeof(double)])!);
            code.Emit(OpCodes.Ret);
            return [user];
        });

    /// <summary>
    /// A jump to the next instruction is none to .NET, so it still has the operand to do that stands before it. Where another way comes in, it has finished with that operand. C# writes no such jump there.
    /// </summary>
    [Theory]
    [InlineData("Equals", "straight on", "string.Equals with a constant text after an operand that has an effect")]
    [InlineData("Equals", "by a jump to the next one", "string.Equals with a constant text after an operand that has an effect")]
    [InlineData("LeadingZeroCount", "straight on", "LeadingZeroCount beside a variable that another operand may change")]
    [InlineData("LeadingZeroCount", "by a jump to the next one", "LeadingZeroCount beside a variable that another operand may change")]
    [InlineData("LeadingZeroCount", "by two ways", null)]
    public void Only_where_ways_come_together_has_NET_finished_with_an_operand(string method, string way, string? construct)
        => KeptDelegateTests.Check(construct, "Use", module =>
        {
            TypeBuilder user = KeptDelegateTests.Class(module, "User", false);
            MethodBuilder change = user.DefineMethod("Change", MethodAttributes.Private | MethodAttributes.Static, typeof(int), [typeof(int).MakeByRefType()]);
            ILGenerator code = change.GetILGenerator();
            code.Emit(OpCodes.Ldarg_0);
            code.Emit(OpCodes.Ldc_I4_5);
            code.Emit(OpCodes.Stind_I4);
            code.Emit(OpCodes.Ldc_I4_1);
            code.Emit(OpCodes.Ret);
            code = user.DefineMethod("Use", MethodAttributes.Public | MethodAttributes.Static, typeof(int), [typeof(string), typeof(int[]), typeof(int)]).GetILGenerator();
            Label next = code.DefineLabel();
            if (method == "Equals")
            {
                // The text is read for its length before, and so it is there on every way that comes here.
                code.Emit(OpCodes.Ldarg_1);
                code.Emit(OpCodes.Ldarg_2);
                code.Emit(OpCodes.Ldelem_I4);
                code.Emit(OpCodes.Ldarg_0);
                code.Emit(OpCodes.Callvirt, typeof(string).GetMethod("get_Length")!);
                code.Emit(OpCodes.Add);
            }
            else
            {
                code.Emit(OpCodes.Ldarga_S, (byte)2);
                code.Emit(OpCodes.Call, change);
                code.Emit(OpCodes.Ldarg_2);
            }
            if (way == "by two ways")
            {
                code.Emit(OpCodes.Ldarg_1);
                code.Emit(OpCodes.Brtrue_S, next);
                code.Emit(OpCodes.Nop);
            }
            if (way != "straight on") code.Emit(OpCodes.Br_S, next);
            code.MarkLabel(next);
            if (method == "Equals")
            {
                code.Emit(OpCodes.Ldarg_0);
                code.Emit(OpCodes.Ldstr, "ab");
                code.Emit(OpCodes.Callvirt, typeof(string).GetMethod("Equals", [typeof(string)])!);
            }
            else
            {
                code.Emit(OpCodes.Call, typeof(BitOperations).GetMethod(method, [typeof(uint)])!);
            }
            code.Emit(OpCodes.Add);
            code.Emit(OpCodes.Ret);
            return [user];
        });

    [Theory]
    [InlineData(nameof(RuntimeOrderSamples.EqualsAfterArray))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsOrdinalAfterArray))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsEmptyAfterArray))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsAfterDivZero))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsAfterChecked))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsAsSecondArg))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsAfterPureCallOnArr))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsAfterThrowingCall))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsAfterConditionalArr))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsAfterWriteInTry))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsOrdinalAfterWriteInTry))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsAfterWrite))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsAfterWriteRefInTry))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsAfterWriteLocalInTry))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsVarAfterArray))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsHandedAfterArray))]
    [InlineData(nameof(RuntimeOrderSamples.StaticEqualsAfterItIsSet))]
    [InlineData(nameof(RuntimeOrderSamples.StaticOrdinalAfterItIsSet))]
    [InlineData(nameof(RuntimeOrderSamples.TurnedEqualsAfterItIsSet))]
    [InlineData(nameof(RuntimeOrderSamples.TurnedOrdinalAfterItIsSet))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsOfALocalThatIsSet))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsOfAParameterThatIsSet))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsOfAReferenceThatIsSet))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsOfAnElementAfterDivZero))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsOfLettersThatAreSet))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsOfANameAndAnAnswer))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsAfterItsOwnQuestion))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsAfterAWriteAndItsOwnQuestion))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsOfNullAfterArray))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsAfterADictionaryHasAnswered))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsAfterLettersAreCopied))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsOfHandedText))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsOfHandedTextTurned))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsBesideAnException))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsOrdinalBesideAnException))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsWhereItIsNull))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsOnlyOfNull))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsWhereWaysMeet))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsOrdinalWhereWaysMeet))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsWhereItIsNullInACall))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsAfterAnObjectAsked))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsOrdinalAfterAnObjectAsked))]
    [InlineData(nameof(RuntimeOrderSamples.StaticEqualsOfANameAfterADivision))]
    [InlineData(nameof(RuntimeOrderSamples.StaticOrdinalOfANameAfterADivision))]
    [InlineData(nameof(RuntimeOrderSamples.StaticEqualsTurnedAfterADivision))]
    [InlineData(nameof(RuntimeOrderSamples.StaticEqualsOfAnElementAfterADivision))]
    [InlineData(nameof(RuntimeOrderSamples.StaticEqualsOfAnElementAfterAnObjectThatIsMissing))]
    [InlineData(nameof(RuntimeOrderSamples.StaticEqualsWhereADivisionIsCaught))]
    public void String_Equals_with_constant_text_after_an_operand_with_an_effect_is_refused(string method)
        => Assert.Contains("string.Equals", RefusalOf(method), StringComparison.Ordinal);

    [Theory]
    [InlineData(nameof(RuntimeOrderSamples.ZerosOfAParameterThatIsSet))]
    [InlineData(nameof(RuntimeOrderSamples.ZerosOfAnIntThatIsSet))]
    [InlineData(nameof(RuntimeOrderSamples.ZerosBelowAnIntThatIsSet))]
    [InlineData(nameof(RuntimeOrderSamples.ZerosBelowALocalThatIsSet))]
    [InlineData(nameof(RuntimeOrderSamples.ZerosAfterADictionaryHasAnswered))]
    public void A_count_of_zeros_of_a_variable_that_another_operand_may_change_is_refused(string method)
        => Assert.EndsWith("ZeroCount beside a variable that another operand may change", RefusalOf(method), StringComparison.Ordinal);

    private static string RefusalOf(string method)
    {
        using CodeLibrary library = CodeLibrary.Beside(Here);
        CilMethod found = Assert.Single(CodeModels.Find(library.Open(Here), $"{typeof(RuntimeOrderSamples).FullName}.{method}"));
        return Assert.Throws<NotModeledException>(() => new CodeModels().Add(found)).Construct;
    }

    /// <summary>C# calls a method of a text with <c>callvirt</c>, which asks for null first. With <c>call</c>, each method does with null what its own code does, or what .NET puts in its place.</summary>
    [Theory]
    [InlineData("callvirt", false)]
    [InlineData("call", false)]
    [InlineData("call", true)]
    public void A_method_of_string_that_is_called_without_asking_for_null_is_refused_unless_the_text_is_there(string call, bool isThere)
        => KeptDelegateTests.Check(call == "call" && !isThere ? "a method of string that is called without asking for null" : null, call == "callvirt" ? ".throws .nullReference" : "Use", module =>
        {
            TypeBuilder user = KeptDelegateTests.Class(module, "User", false);
            ILGenerator code = user.DefineMethod("Use", MethodAttributes.Public | MethodAttributes.Static, typeof(int), [typeof(string)]).GetILGenerator();
            Label known = code.DefineLabel();
            if (isThere)
            {
                code.Emit(OpCodes.Ldarg_0);
                code.Emit(OpCodes.Brtrue_S, known);
                code.Emit(OpCodes.Ldc_I4_0);
                code.Emit(OpCodes.Ret);
                code.MarkLabel(known);
            }
            code.Emit(OpCodes.Ldarg_0);
            code.Emit(call == "call" ? OpCodes.Call : OpCodes.Callvirt, typeof(string).GetMethod("get_Length")!);
            code.Emit(OpCodes.Ret);
            return [user];
        });

    [Theory]
    [InlineData(nameof(RuntimeOrderSamples.MinParamWithNaN))]
    [InlineData(nameof(RuntimeOrderSamples.MaxNaNWithExpr))]
    [InlineData(nameof(RuntimeOrderSamples.MinArrWithNumberOfBits))]
    [InlineData(nameof(RuntimeOrderSamples.SingleParamWithNaN))]
    [InlineData(nameof(RuntimeOrderSamples.SingleLargest))]
    [InlineData(nameof(RuntimeOrderSamples.SingleAtLeastARoot))]
    [InlineData(nameof(RuntimeOrderSamples.SingleAtLeastAnInfinity))]
    [InlineData(nameof(RuntimeOrderSamples.SingleArrWithNumberOfBits))]
    [InlineData(nameof(RuntimeOrderSamples.MinArrWithVar))]
    [InlineData(nameof(RuntimeOrderSamples.MinWriteWithVar))]
    [InlineData(nameof(RuntimeOrderSamples.MinAfterSeparateRead))]
    [InlineData(nameof(RuntimeOrderSamples.MinAfterSeparateWrite))]
    [InlineData(nameof(RuntimeOrderSamples.MinAfterBranch))]
    [InlineData(nameof(RuntimeOrderSamples.MinNullableBoxChecked))]
    [InlineData(nameof(RuntimeOrderSamples.LargestFromTheLowest))]
    [InlineData(nameof(RuntimeOrderSamples.LargestFromTheFirst))]
    [InlineData(nameof(RuntimeOrderSamples.LargestByCalls))]
    [InlineData(nameof(RuntimeOrderSamples.LargestThatFades))]
    [InlineData(nameof(RuntimeOrderSamples.LargestThatSinks))]
    [InlineData(nameof(RuntimeOrderSamples.AtLeastARoot))]
    [InlineData(nameof(RuntimeOrderSamples.MaxInRounds))]
    [InlineData(nameof(RuntimeOrderSamples.AtLeastTheRootOfAnIndex))]
    [InlineData(nameof(RuntimeOrderSamples.AtLeastTheShare))]
    [InlineData(nameof(RuntimeOrderSamples.AtLeastTheMean))]
    [InlineData(nameof(RuntimeOrderSamples.AtLeastTheDifference))]
    [InlineData(nameof(RuntimeOrderSamples.AtLeastAChoice))]
    [InlineData(nameof(RuntimeOrderSamples.AtLeastASwitch))]
    [InlineData(nameof(RuntimeOrderSamples.AtLeastAVariable))]
    [InlineData(nameof(RuntimeOrderSamples.AtLeastALengthOfEither))]
    [InlineData(nameof(RuntimeOrderSamples.AtLeastANegated))]
    [InlineData(nameof(RuntimeOrderSamples.AtLeastAMasked))]
    [InlineData(nameof(RuntimeOrderSamples.AtLeastAWeight))]
    [InlineData(nameof(RuntimeOrderSamples.AtLeastZero))]
    [InlineData(nameof(RuntimeOrderSamples.AtLeastACount))]
    [InlineData(nameof(RuntimeOrderSamples.MaxOfTwoReads))]
    [InlineData(nameof(RuntimeOrderSamples.MaxOfAQuotient))]
    [InlineData(nameof(RuntimeOrderSamples.MaxInACallWithANumber))]
    [InlineData(nameof(RuntimeOrderSamples.LongestWay))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsPlain))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsAfterSafeValue))]
    [InlineData(nameof(RuntimeOrderSamples.StaticEqualsAfterArray))]
    [InlineData(nameof(RuntimeOrderSamples.OperatorEqualsAfterArray))]
    [InlineData(nameof(RuntimeOrderSamples.TurnedEqualsAfterArray))]
    [InlineData(nameof(RuntimeOrderSamples.StaticOrdinalAfterArray))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsOfTwoNamesAfterArray))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsOfANameBeforeItIsSet))]
    [InlineData(nameof(RuntimeOrderSamples.OperatorEqualsAfterItIsSet))]
    [InlineData(nameof(RuntimeOrderSamples.ZerosAfterArray))]
    [InlineData(nameof(RuntimeOrderSamples.ZerosBelowAFieldThatIsSet))]
    [InlineData(nameof(RuntimeOrderSamples.ZerosOfAnElementAfterAReference))]
    [InlineData(nameof(RuntimeOrderSamples.OnesOfAParameterThatIsSet))]
    [InlineData(nameof(RuntimeOrderSamples.ZerosOfAParameterBeforeItIsSet))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsNullConstAfterArray))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsNonNullAfterArray))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsAfterShortCircuit))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsBeforeArray))]
    [InlineData(nameof(RuntimeOrderSamples.StartsWithCharAfterArray))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsAfterBranchOnRead))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsAfterDirectRefStoreInTry))]
    [InlineData(nameof(RuntimeOrderSamples.MinOfTheSameValueAfterAWrite))]
    [InlineData(nameof(RuntimeOrderSamples.MinOfTheSameValueAfterAnElement))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsWhereAnExceptionIsUsed))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsOfNullWithNullAfterArray))]
    [InlineData(nameof(RuntimeOrderSamples.AfterEqualsFirst))]
    [InlineData(nameof(RuntimeOrderSamples.AfterAnOperator))]
    [InlineData(nameof(RuntimeOrderSamples.AfterZerosOfAValue))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsAfterNewObject))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsOfTheEmptyTextAfterArray))]
    [InlineData(nameof(RuntimeOrderSamples.ZerosBesideASpan))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsInAFinallyBlock))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsInAFinallyBlockAfterAQuestion))]
    [InlineData(nameof(RuntimeOrderSamples.ZerosInAFinallyBlock))]
    [InlineData(nameof(RuntimeOrderSamples.ZerosOfOneMore))]
    [InlineData(nameof(RuntimeOrderSamples.ZerosBeforeOneMore))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsAfterFiveTexts))]
    [InlineData(nameof(RuntimeOrderSamples.LengthWhereItIsNull))]
    [InlineData(nameof(RuntimeOrderSamples.MinOfReadsAsked))]
    [InlineData(nameof(RuntimeOrderSamples.MinOfAReadThatIsNaN))]
    [InlineData(nameof(RuntimeOrderSamples.MinOfACallThatIsNaN))]
    [InlineData(nameof(RuntimeOrderSamples.MaxOfAReadThatIsNaN))]
    [InlineData(nameof(RuntimeOrderSamples.MinInACatchBlock))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsInACatchBlock))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsOfAReadInAFinallyBlock))]
    [InlineData(nameof(RuntimeOrderSamples.LeastAfterADivision))]
    [InlineData(nameof(RuntimeOrderSamples.LeastAfterAnObjectThatIsMissing))]
    [InlineData(nameof(RuntimeOrderSamples.LeastDecimalAfterAnObjectThatIsMissing))]
    [InlineData(nameof(RuntimeOrderSamples.LengthAfterADivision))]
    [InlineData(nameof(RuntimeOrderSamples.FirstLetterAfterADivision))]
    [InlineData(nameof(RuntimeOrderSamples.PartAfterADivision))]
    [InlineData(nameof(RuntimeOrderSamples.StaticEqualsAfterADivision))]
    [InlineData(nameof(RuntimeOrderSamples.DistanceAfterADivision))]
    [InlineData(nameof(RuntimeOrderSamples.RootAfterADivision))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsBesideAMadeException))]
    [InlineData(nameof(RuntimeOrderSamples.MinBesideAMadeException))]
    public void Ordinary_uses_stay_modeled_and_agree_with_dotnet(string method)
    {
        CodeModels models = CompiledCodeTests.ModelsOf(Here, $"{typeof(RuntimeOrderSamples).FullName}.{method}");
        MethodModel model = models.Methods.Single(m => m.Model.Method.Name == method).Model;
        MethodBase compiled = typeof(RuntimeOrderSamples).GetMethod(method)!;
        var runner = new ModelRunner(models);
        IReadOnlyList<Type> leaves = CompiledCodeSupport.LeavesOf(model, compiled);
        var random = new Random(1);
        int runs = 0;
        foreach (object?[] input in CompiledCodeSupport.Inputs(leaves, random, 48))
        {
            (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, input, static place => Assert.Fail(place));
            Assert.True(runner.Agrees(model, given, result, exception, out string ends), $"{method}({string.Join(", ", input)}): model {ends}, .NET {exception ?? result?.ToString() ?? "void"}");
            runs++;
        }
        Assert.True(runs > 0);
    }
}

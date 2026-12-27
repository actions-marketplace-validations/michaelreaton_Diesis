// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Runtime.CompilerServices;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>
/// Expressions where .NET 10 and 11 drop or reorder an operand's effect (an exception, a write, or a loop/recursion)
/// around <c>Math.Min</c>/<c>Math.Max</c> with a constant <c>double.NaN</c> or an instance <c>string.Equals</c> with a constant text,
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

    // ---- Ordinary Math.Min / Math.Max uses (must stay modeled and agree with .NET) ----

    public static double MinParamWithNaN(double x) => Math.Min(x, double.NaN);
    public static double MaxNaNWithExpr(double x) => Math.Max(double.NaN, x + 1.0);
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

    // ---- Instance string.Equals with constant text after an operand that has an effect (must be refused) ----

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

    // ---- Ordinary string.Equals uses (must stay modeled and agree with .NET) ----

    public static bool EqualsPlain(string? s) => s!.Equals("ab");
    public static int EqualsAfterSafeValue(string? s, int x) => unchecked(x + (s!.Equals("ab") ? 1 : 0));
    public static int StaticEqualsAfterArray(string? s, int[] a, int i) => unchecked(a[i] + (string.Equals(s, "ab") ? 1 : 0));
    public static int OperatorEqualsAfterArray(string? s, int[] a, int i) => unchecked(a[i] + (s == "ab" ? 1 : 0));
    public static int EqualsVarAfterArray(string? s, string? other, int[] a, int i) => unchecked(a[i] + (s!.Equals(other) ? 1 : 0));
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

    public static int EqualsAfterNewObject(int x, string? s) => unchecked(new CounterBox(x).Count + (s!.Equals("ab") ? 1 : 0));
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
    public void Min_or_Max_with_constant_NaN_and_an_operand_with_an_effect_is_refused(string method)
    {
        using CodeLibrary library = CodeLibrary.Beside(Here);
        CilMethod found = Assert.Single(CodeModels.Find(library.Open(Here), $"{typeof(RuntimeOrderSamples).FullName}.{method}"));
        Assert.Contains("NaN", Assert.Throws<NotModeledException>(() => new CodeModels().Add(found)).Construct, StringComparison.Ordinal);
    }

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
    public void Instance_string_Equals_with_constant_text_after_an_operand_with_an_effect_is_refused(string method)
    {
        using CodeLibrary library = CodeLibrary.Beside(Here);
        CilMethod found = Assert.Single(CodeModels.Find(library.Open(Here), $"{typeof(RuntimeOrderSamples).FullName}.{method}"));
        Assert.Contains("string.Equals", Assert.Throws<NotModeledException>(() => new CodeModels().Add(found)).Construct, StringComparison.Ordinal);
    }

    [Theory]
    [InlineData(nameof(RuntimeOrderSamples.MinParamWithNaN))]
    [InlineData(nameof(RuntimeOrderSamples.MaxNaNWithExpr))]
    [InlineData(nameof(RuntimeOrderSamples.MinArrWithNumberOfBits))]
    [InlineData(nameof(RuntimeOrderSamples.MinArrWithVar))]
    [InlineData(nameof(RuntimeOrderSamples.MinWriteWithVar))]
    [InlineData(nameof(RuntimeOrderSamples.MinAfterSeparateRead))]
    [InlineData(nameof(RuntimeOrderSamples.MinAfterSeparateWrite))]
    [InlineData(nameof(RuntimeOrderSamples.MinAfterBranch))]
    [InlineData(nameof(RuntimeOrderSamples.MinNullableBoxChecked))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsPlain))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsAfterSafeValue))]
    [InlineData(nameof(RuntimeOrderSamples.StaticEqualsAfterArray))]
    [InlineData(nameof(RuntimeOrderSamples.OperatorEqualsAfterArray))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsVarAfterArray))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsNullConstAfterArray))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsNonNullAfterArray))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsAfterShortCircuit))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsBeforeArray))]
    [InlineData(nameof(RuntimeOrderSamples.StartsWithCharAfterArray))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsAfterBranchOnRead))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsAfterDirectRefStoreInTry))]
    [InlineData(nameof(RuntimeOrderSamples.EqualsAfterNewObject))]
    public void Ordinary_Min_Max_and_string_Equals_stay_modeled_and_agree_with_dotnet(string method)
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

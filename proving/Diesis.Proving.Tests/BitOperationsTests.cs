// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Numerics;
using System.Reflection;
using Diesis.Cli;
using Diesis.Load;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>Conditions about counts of bits. They are read in their compiled form.</summary>
internal static class ProposedBits
{
    public static bool ALongHasAtMost64Ones(ulong x) => BitOperations.PopCount(x) <= 64;
    public static bool OnlyZeroHasNoOne(ulong x) => BitOperations.PopCount(x) == 0 == (x == 0);
    public static bool OnlyZeroHasAllZerosAbove(uint x) => BitOperations.LeadingZeroCount(x) == 32 == (x == 0);
    public static bool TheLowestOneIsWhereTheZerosEnd(ulong x) => x == 0 || (x >> BitOperations.TrailingZeroCount(x) & 1) == 1;
    public static bool TheLogarithmIsThatOfAPowerNotAbove(uint x) => x == 0 || 1u << BitOperations.Log2(x) <= x;
    public static bool TurnedAndTurnedBack(uint x, int by) => BitOperations.RotateRight(BitOperations.RotateLeft(x, by), by) == x;
    public static bool ANumberNeedsOneToTenBytes(ulong x) => (70 - BitOperations.LeadingZeroCount(x | 1)) / 7 is >= 1 and <= 10;
    public static bool ThePowerIsNotBelow(uint x) => x > 1u << 31 || BitOperations.RoundUpToPowerOf2(x) >= x;

    /// <summary>Wrong for the largest number only.</summary>
    public static bool ALongHasLessThan64Ones(ulong x) => BitOperations.PopCount(x) < 64;

    /// <summary>Wrong for zero only.</summary>
    public static bool ThereIsAlwaysAnEnd(uint x) => BitOperations.TrailingZeroCount(x) < 32;

    /// <summary>Wrong for a number above the highest power: there the result is zero.</summary>
    public static bool ThePowerIsNeverBelow(uint x) => BitOperations.RoundUpToPowerOf2(x) >= x;
}

/// <summary>Uses of a signed <c>Log2</c>. The runtime replaces the call, and in .NET 10 and 11 what it puts there does not always do what the code of the method says.</summary>
internal static class SignedLogarithms
{
    public static int OfInt(int x) => int.Log2(x);
    public static long OfLong(long x) => long.Log2(x);

    /// <summary>.NET 11 throws for the number before it looks into the array.</summary>
    public static int AfterAnElement(int[] numbers, int i, int x) => numbers[i] + int.Log2(x);

    /// <summary>.NET 10 and 11 call the method an invalid program.</summary>
    public static int OfAConstant() => int.Log2(-1);

    public static uint OfUInt(uint x) => uint.Log2(x);
    public static ulong OfULong(ulong x) => ulong.Log2(x);
    public static short OfShort(short x) => short.Log2(x);
}

/// <summary>The counts of bits, of which the Lean library says what they are. <see cref="CompiledCodeTests"/> runs the same samples on the values that all samples get, and here are those where a count changes.</summary>
public class BitOperationsTests
{
    /// <summary>Zero, everything, each single bit, everything below each bit and everything from it on, each with its neighbours.</summary>
    private static IEnumerable<ulong> WhereACountChanges()
        => Enumerable.Range(0, 64).Select(static n => 1UL << n).SelectMany(static bit => new[] { bit, bit - 1, bit + 1, ~bit, 0 - bit, bit | 1, bit | 1UL << 63, bit | 1UL << 31 }).Append(ulong.MaxValue).Distinct();

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void The_kernel_counts_bits_as_dotnet_does(bool optimized)
    {
        string path = CompiledCodeSupport.Samples(optimized);
        CodeModels models = CompiledCodeTests.ModelsOf(path, "Diesis.Samples.Bits Diesis.Samples.DoublesOfBits.Of Diesis.Samples.DoublesOfBits.OfSigned");
        var context = new System.Runtime.Loader.AssemblyLoadContext("samples", isCollectible: true);
        Assembly loaded = context.LoadFromAssemblyPath(path);
        var wrong = new List<string>();
        int runs = 0;
        CompiledCodeSupport.WithExport(CompiledCodeSupport.LibraryExport, export =>
        {
            (ExportFile file, TypeChecker checker) = (export.File, export.Checker);
            KernelTerms terms = CompiledCodeSupport.WithLoopsOfAtMost(100, file, checker);
            foreach (LeanDefinition model in models.Definitions)
                checker.AddDeclaration(ConstantKind.Definition, terms.Name(model.Name), [], terms.Of(model.Type), terms.Of(model.Value));
            foreach ((MethodModel model, string name) in models.Methods.Where(m => m.Item1.Method.Assembly.Path == path))
            {
                MethodBase compiled = CompiledCodeSupport.Loaded(loaded, model.Method);
                Type[] types = [.. compiled.GetParameters().Select(static p => p.ParameterType)];
                int turns = 0;
                foreach (ulong bits in WhereACountChanges())
                {
                    // How far to turn: also by nothing, by more than all bits, and by less than nothing.
                    object?[] input = [.. types.Select((t, i) => Of(t, i == 0 ? bits : (ulong)(turns++ % 140 - 70)))];
                    (LeanTerm got, LeanTerm expected) = CompiledCodeSupport.Run(model, name, compiled, input, static _ => { });
                    runs++;
                    if (!checker.IsDefEq(terms.Of(got), terms.Of(expected))) wrong.Add($"{model.Method.Display} on ({string.Join(", ", input)}) gives {expected.Write()}");
                }
            }
        });
        context.Unload();
        Assert.True(wrong.Count == 0, $"{wrong.Count} of {runs}: {string.Join("\n", wrong.Take(5))}");
        Assert.True(runs > 12000, $"only {runs} runs");
    }

    private static object Of(Type type, ulong bits) => Type.GetTypeCode(type) switch
    {
        TypeCode.SByte => (sbyte)bits,
        TypeCode.Byte => (byte)bits,
        TypeCode.Int16 => (short)bits,
        TypeCode.UInt16 => (ushort)bits,
        TypeCode.Int32 => (int)bits,
        TypeCode.UInt32 => (uint)bits,
        TypeCode.Int64 => (long)bits,
        TypeCode.UInt64 => bits,
        _ => throw new ArgumentException(type.Name),
    };

    [Theory]
    [InlineData("Of", "System.BitConverter.DoubleToUInt64Bits")]
    [InlineData("SignedOf", "System.BitConverter.DoubleToInt64Bits")]
    [InlineData("Single", "System.BitConverter.UInt32BitsToSingle")]
    [InlineData("Checksum", "System.Numerics.BitOperations.Crc32C")]
    [InlineData("OfNative", "nuint")]
    public void What_a_model_cannot_say_about_bits_is_refused_by_name(string method, string named)
    {
        foreach (bool optimized in (bool[])[true, false])
        {
            string path = CompiledCodeSupport.Samples(optimized);
            using CodeLibrary library = CodeLibrary.Beside(path);
            CilMethod found = Assert.Single(CodeModels.Find(library.Open(path), "Diesis.Samples.OtherBits." + method));
            Assert.Contains(named, Assert.Throws<NotModeledException>(() => new CodeModels().Add(found)).Message, StringComparison.Ordinal);
        }
    }

    [Theory]
    [InlineData(nameof(SignedLogarithms.OfInt), false)]
    [InlineData(nameof(SignedLogarithms.OfLong), false)]
    [InlineData(nameof(SignedLogarithms.AfterAnElement), false)]
    [InlineData(nameof(SignedLogarithms.OfAConstant), false)]
    [InlineData(nameof(SignedLogarithms.OfUInt), true)]
    [InlineData(nameof(SignedLogarithms.OfULong), true)]
    [InlineData(nameof(SignedLogarithms.OfShort), true)]
    public void A_logarithm_has_a_model_only_where_the_runtime_does_what_its_code_says(string method, bool hasModel)
    {
        string path = typeof(SignedLogarithms).Assembly.Location;
        using CodeLibrary library = CodeLibrary.Beside(path);
        CilMethod found = Assert.Single(CodeModels.Find(library.Open(path), $"{typeof(SignedLogarithms).FullName}.{method}"));
        if (hasModel) Assert.NotNull(new CodeModels().Add(found));
        else Assert.Contains("a logarithm of a signed number", Assert.Throws<NotModeledException>(() => new CodeModels().Add(found)).Message, StringComparison.Ordinal);
    }

    [Theory]
    [InlineData(nameof(ProposedBits.ALongHasLessThan64Ones), "18446744073709551615")]
    [InlineData(nameof(ProposedBits.ThereIsAlwaysAnEnd), "0")]
    [InlineData(nameof(ProposedBits.ThePowerIsNeverBelow), "")]
    public void A_wrong_claim_about_bits_gets_an_example(string name, string number)
    {
        (int exit, string text) = ProposeTests.Propose($"{typeof(ProposedBits).FullName}.{name}");
        Assert.Equal(CheckExport.ExitRejected, exit);
        Assert.Contains($"NO: ProposedBits.{name}({number}", text, StringComparison.Ordinal);
    }

    [Theory]
    [InlineData(nameof(ProposedBits.ALongHasAtMost64Ones))]
    [InlineData(nameof(ProposedBits.OnlyZeroHasNoOne))]
    [InlineData(nameof(ProposedBits.OnlyZeroHasAllZerosAbove))]
    [InlineData(nameof(ProposedBits.TheLowestOneIsWhereTheZerosEnd))]
    [InlineData(nameof(ProposedBits.TheLogarithmIsThatOfAPowerNotAbove))]
    [InlineData(nameof(ProposedBits.TurnedAndTurnedBack))]
    [InlineData(nameof(ProposedBits.ANumberNeedsOneToTenBytes))]
    [InlineData(nameof(ProposedBits.ThePowerIsNotBelow))]
    public void There_is_no_example_against_a_right_claim_about_bits(string name)
    {
        (int exit, string text) = ProposeTests.Propose($"{typeof(ProposedBits).FullName}.{name}");
        Assert.Equal(CheckExport.ExitAccepted, exit);
        Assert.DoesNotContain("NO:", text, StringComparison.Ordinal);
    }
}

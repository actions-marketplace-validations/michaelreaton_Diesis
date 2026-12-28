// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Numerics;
using Diesis.Cli;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>
/// Methods that build a <see cref="BigInteger"/> from bytes or by shifting, both without a known bound on the
/// resulting bit length and with one.
/// </summary>
internal static class BigIntegerLimitSamples
{
    private const int MostBytes = 268435448;
    private const int MostBits = 2147483584;

    // ---- unbounded makers that need the BigIntegersFit condition ----

    public static int NegInTry(byte[] bytes)
    {
        BigInteger value = new(bytes);
        try
        {
            return (-value).Sign;
        }
        catch (OverflowException)
        {
            return 42;
        }
    }

    public static int GcdInTry(byte[] bytes)
    {
        BigInteger value = new(bytes);
        try
        {
            return BigInteger.GreatestCommonDivisor(value, BigInteger.Zero).Sign;
        }
        catch (OverflowException)
        {
            return 42;
        }
    }

    public static long BytesBitLength(byte[] bytes) => new BigInteger(bytes).GetBitLength();

    public static BigInteger BytesShiftRightOne(byte[] bytes) => new BigInteger(bytes) >> 1;

    public static BigInteger BytesDivideByTwo(byte[] bytes) => new BigInteger(bytes) / 2;

    public static BigInteger BytesAddZero(byte[] bytes) => new BigInteger(bytes) + BigInteger.Zero;

    public static BigInteger BytesNegate(byte[] bytes) => -new BigInteger(bytes);

    public static BigInteger BytesGcd(byte[] bytes) => BigInteger.GreatestCommonDivisor(new BigInteger(bytes), BigInteger.Zero);

    public static BigInteger BytesSpan(byte[] bytes) => new(bytes.AsSpan(), isUnsigned: true, isBigEndian: false);

    public static BigInteger ShiftLeftByParameter(BigInteger value, int by) => value << by;

    public static BigInteger ShiftRightBySignedParameter(BigInteger value, int by) => value >> by;

    public static BigInteger ShiftUpThenDown(BigInteger value, int by) => (value << by) >> 1;

    public static int ShiftUpNegInTry(BigInteger value, int by)
    {
        BigInteger shifted = value << by;
        try
        {
            return (-shifted).Sign;
        }
        catch (OverflowException)
        {
            return 42;
        }
    }

    private static BigInteger MakeFromBytes(byte[] bytes) => new(bytes);

    public static int HelperNegInTry(byte[] bytes)
    {
        BigInteger value = MakeFromBytes(bytes);
        try
        {
            return (-value).Sign;
        }
        catch (OverflowException)
        {
            return 42;
        }
    }

    public static BigInteger ShiftInLoop(int rounds)
    {
        BigInteger value = BigInteger.One;
        for (int i = 0; i < rounds; i++) value <<= 100_000_000;
        return value;
    }

    public static BigInteger MismatchedRoundTrip(BigInteger value)
        => new(value.ToByteArray(isUnsigned: false, isBigEndian: false), isUnsigned: true, isBigEndian: true);

    public static BigInteger MutatedRoundTrip(BigInteger value)
    {
        byte[] bytes = value.ToByteArray();
        bytes[^1] = 0x7F;
        return new BigInteger(bytes);
    }

    public static BigInteger RecursiveShiftUp(BigInteger value, int rounds)
        => rounds <= 0 ? value : RecursiveShiftUp(value << 1, rounds - 1);

    public static BigInteger BytesCopy(byte[] bytes) => new(bytes);

    public static BigInteger BytesCopySame(byte[] bytes) => new(bytes, isUnsigned: false, isBigEndian: false);

    // ---- constant or parameterless makers that exceed the limit or cannot be conditioned ----

    public static long ShiftUpBitLength()
    {
        BigInteger value = BigInteger.One >> int.MinValue;
        return value.GetBitLength();
    }

    public static long ConstantShiftPastLimit(int ignored) => (BigInteger.One << MostBits).GetBitLength();

    public static long ConstantBytesPastLimit(int ignored)
    {
        byte[] bytes = new byte[MostBytes + 4];
        bytes[^1] = 0x7F;
        return new BigInteger(bytes).GetBitLength();
    }

    public static long LoopBytesWithoutParameters()
    {
        var list = new List<byte>();
        for (int i = 0; i < 4; i++) list.Add(0x7F);
        return new BigInteger(list.ToArray()).GetBitLength();
    }

    // ---- bounded makers that stay within the limit and need no condition ----

    public static BigInteger ConstantShiftWithinLimit() => BigInteger.One << 256;

    public static BigInteger ConstantShiftAtExactLimit() => BigInteger.One << (MostBits - 1);

    public static BigInteger ZeroShiftedLeft(int by) => BigInteger.Zero << by;

    public static BigInteger ZeroShiftedRight(int by) => BigInteger.Zero >> by;

    public static BigInteger DownwardShiftByOne(BigInteger value) => value >> 1;

    public static BigInteger DownwardShiftByUShort(BigInteger value, ushort by) => value >> by;

    public static BigInteger DownwardShiftGuardedRight(BigInteger value, int by) => by < 0 ? value : value >> by;

    public static BigInteger DownwardShiftGuardedLeft(BigInteger value, int by) => by > 0 ? value : value << by;

    public static BigInteger SmallIntShiftedByByte(int value, byte by) => (BigInteger)value << by;

    public static BigInteger SmallLongShiftedGuarded(long value, int by) => by > 1000 ? BigInteger.Zero : (BigInteger)value << by;

    public static BigInteger GuardedBitLengthShift(BigInteger value, int by)
        => value.GetBitLength() <= 1000 && by <= 1000 ? value << by : value;

    public static BigInteger GuardedByteCountShift(BigInteger value)
        => value.GetByteCount() <= 32 ? value << 100 : value;

    public static BigInteger ConstantShortBytes() => new(new byte[] { 1, 2, 3 });

    public static BigInteger FixedLengthNewBytes() => new(new byte[32]);

    public static BigInteger FixedLengthSlice(byte[] bytes, int start) => new(bytes.AsSpan(start, 32), isUnsigned: true);

    public static BigInteger GuardedByteLengthThrow(byte[] bytes)
    {
        if (bytes.Length > MostBytes) throw new ArgumentException("too many bytes", nameof(bytes));
        return new BigInteger(bytes);
    }

    public static BigInteger GuardedByteLengthBranch(byte[] bytes) => bytes.Length <= 32 ? new BigInteger(bytes) : BigInteger.Zero;

    public static BigInteger GuardedByteLengthSlice(byte[] bytes, int start)
        => bytes.Length <= 32 ? new BigInteger(bytes.AsSpan(start)) : BigInteger.Zero;

    public static BigInteger RoundTripSigned(BigInteger value) => new(value.ToByteArray());

    public static BigInteger RoundTripSignedBigEndian(BigInteger value)
        => new(value.ToByteArray(isUnsigned: false, isBigEndian: true), isUnsigned: false, isBigEndian: true);

    public static BigInteger RoundTripUnsigned(BigInteger value)
        => new(value.ToByteArray(isUnsigned: true, isBigEndian: false), isUnsigned: true, isBigEndian: false);

    public static BigInteger RecursiveShiftDown(BigInteger value, int rounds)
        => rounds <= 0 ? value : RecursiveShiftDown(value >> 1, rounds - 1);
}

/// <summary>
/// A <see cref="BigInteger"/> model covers numbers of at most 2,147,483,584 bits. Methods that can build a larger one
/// from bytes or by shifting ask for <c>Dotnet.BigIntegersFit</c>, and known-bounded uses need no condition.
/// </summary>
public class BigIntegerLimitTests
{
    private static readonly string Here = typeof(BigIntegerLimitSamples).Assembly.Location;
    private static readonly string Samples = typeof(BigIntegerLimitSamples).FullName!;

    private const string LimitReason = "a BigInteger that may have more than 2147483584 bits";

    [Theory]
    [InlineData(nameof(BigIntegerLimitSamples.NegInTry))]
    [InlineData(nameof(BigIntegerLimitSamples.GcdInTry))]
    [InlineData(nameof(BigIntegerLimitSamples.BytesBitLength))]
    [InlineData(nameof(BigIntegerLimitSamples.BytesShiftRightOne))]
    [InlineData(nameof(BigIntegerLimitSamples.BytesDivideByTwo))]
    [InlineData(nameof(BigIntegerLimitSamples.BytesAddZero))]
    [InlineData(nameof(BigIntegerLimitSamples.BytesNegate))]
    [InlineData(nameof(BigIntegerLimitSamples.BytesGcd))]
    [InlineData(nameof(BigIntegerLimitSamples.BytesSpan))]
    [InlineData(nameof(BigIntegerLimitSamples.ShiftLeftByParameter))]
    [InlineData(nameof(BigIntegerLimitSamples.ShiftRightBySignedParameter))]
    [InlineData(nameof(BigIntegerLimitSamples.ShiftUpThenDown))]
    [InlineData(nameof(BigIntegerLimitSamples.ShiftUpNegInTry))]
    [InlineData(nameof(BigIntegerLimitSamples.HelperNegInTry))]
    [InlineData(nameof(BigIntegerLimitSamples.ShiftInLoop))]
    [InlineData(nameof(BigIntegerLimitSamples.MismatchedRoundTrip))]
    [InlineData(nameof(BigIntegerLimitSamples.MutatedRoundTrip))]
    [InlineData(nameof(BigIntegerLimitSamples.RecursiveShiftUp))]
    public void An_unbounded_big_integer_maker_requires_the_limit_condition(string method)
    {
        Assert.Equal(LimitReason, Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsOf(Here, $"{Samples}.{method}")).Construct);

        using CodeLibrary library = CodeLibrary.Beside(Here);
        CilMethod found = Assert.Single(CodeModels.Find(library.Open(Here), $"{Samples}.{method}"));
        var models = new CodeModels();
        string name = models.AddWithCondition(found);
        Assert.EndsWith(".when", name, StringComparison.Ordinal);
        LeanDefinition asking = models.Definitions[^1];
        Assert.Equal(name, asking.Name);
        Assert.Contains("Dotnet.BigIntegersFit", asking.Write(), StringComparison.Ordinal);
    }

    [Theory]
    [InlineData(nameof(BigIntegerLimitSamples.ShiftUpBitLength))]
    [InlineData(nameof(BigIntegerLimitSamples.ConstantShiftPastLimit))]
    [InlineData(nameof(BigIntegerLimitSamples.ConstantBytesPastLimit))]
    [InlineData(nameof(BigIntegerLimitSamples.LoopBytesWithoutParameters))]
    public void A_big_integer_known_to_exceed_the_limit_or_without_inputs_is_refused(string method)
    {
        using CodeLibrary library = CodeLibrary.Beside(Here);
        CilMethod found = Assert.Single(CodeModels.Find(library.Open(Here), $"{Samples}.{method}"));
        NotModeledException problem = Assert.Throws<NotModeledException>(() => new CodeModels().AddWithCondition(found));
        Assert.Contains("BigInteger", problem.Construct, StringComparison.Ordinal);
    }

    [Theory]
    [InlineData(nameof(BigIntegerLimitSamples.ConstantShiftWithinLimit))]
    [InlineData(nameof(BigIntegerLimitSamples.ConstantShiftAtExactLimit))]
    [InlineData(nameof(BigIntegerLimitSamples.ZeroShiftedLeft))]
    [InlineData(nameof(BigIntegerLimitSamples.ZeroShiftedRight))]
    [InlineData(nameof(BigIntegerLimitSamples.DownwardShiftByOne))]
    [InlineData(nameof(BigIntegerLimitSamples.DownwardShiftByUShort))]
    [InlineData(nameof(BigIntegerLimitSamples.DownwardShiftGuardedRight))]
    [InlineData(nameof(BigIntegerLimitSamples.DownwardShiftGuardedLeft))]
    [InlineData(nameof(BigIntegerLimitSamples.SmallIntShiftedByByte))]
    [InlineData(nameof(BigIntegerLimitSamples.SmallLongShiftedGuarded))]
    [InlineData(nameof(BigIntegerLimitSamples.GuardedBitLengthShift))]
    [InlineData(nameof(BigIntegerLimitSamples.GuardedByteCountShift))]
    [InlineData(nameof(BigIntegerLimitSamples.ConstantShortBytes))]
    [InlineData(nameof(BigIntegerLimitSamples.FixedLengthNewBytes))]
    [InlineData(nameof(BigIntegerLimitSamples.FixedLengthSlice))]
    [InlineData(nameof(BigIntegerLimitSamples.GuardedByteLengthThrow))]
    [InlineData(nameof(BigIntegerLimitSamples.GuardedByteLengthBranch))]
    [InlineData(nameof(BigIntegerLimitSamples.GuardedByteLengthSlice))]
    [InlineData(nameof(BigIntegerLimitSamples.RoundTripSigned))]
    [InlineData(nameof(BigIntegerLimitSamples.RoundTripSignedBigEndian))]
    [InlineData(nameof(BigIntegerLimitSamples.RoundTripUnsigned))]
    [InlineData(nameof(BigIntegerLimitSamples.RecursiveShiftDown))]
    public void A_known_bounded_big_integer_maker_needs_no_condition(string method)
    {
        CodeModels models = CompiledCodeTests.ModelsOf(Here, $"{Samples}.{method}");
        (MethodModel model, _) = models.Methods[^1];
        Assert.False(model.HasConditions);
        Assert.DoesNotContain("Dotnet.BigIntegersFit", models.Write(), StringComparison.Ordinal);
    }

    [Theory]
    [InlineData("OfBytes")]
    [InlineData("OfBytesAsAsked")]
    [InlineData("OfTheRest")]
    [InlineData("OneMoreThanBytes")]
    [InlineData("Left")]
    [InlineData("Right")]
    public void Sample_methods_with_unbounded_bytes_or_shifts_carry_the_condition_in_both_builds(string method)
    {
        string[] written = new string[2];
        for (int i = 0; i < 2; i++)
        {
            string path = CompiledCodeSupport.Samples(i == 0);
            Assert.Equal(LimitReason, Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsOf(path, "Diesis.Samples.BigIntegers." + method)).Construct);
            using CodeLibrary library = CodeLibrary.Beside(path);
            CilMethod found = Assert.Single(CodeModels.Find(library.Open(path), "Diesis.Samples.BigIntegers." + method));
            var models = new CodeModels();
            string name = models.AddWithCondition(found);
            Assert.EndsWith(".when", name, StringComparison.Ordinal);
            written[i] = models.Write();
        }
        Assert.Equal(written[0], written[1]);
    }

    [Fact]
    public void All_other_big_integer_samples_need_no_condition()
    {
        HashSet<string> conditioned = ["OfBytes", "OfBytesAsAsked", "OfTheRest", "OneMoreThanBytes", "Left", "Right"];
        string path = CompiledCodeSupport.Samples(true);
        using CodeLibrary library = CodeLibrary.Beside(path);
        IReadOnlyList<CilMethod> all = CodeModels.Find(library.Open(path), "Diesis.Samples.BigIntegers");
        int plain = 0;
        foreach (CilMethod method in all)
        {
            if (conditioned.Contains(method.Name)) continue;
            var models = new CodeModels();
            if (method.Name is "TryWrite" or "TryWriteWithoutSign")
            {
                // The number of the bytes can be written into the bytes, by MemoryMarshal.Cast<byte, int>(bytes)[0]. The limit is not asked for.
                models.AddWithCondition(method);
                Assert.Equal([("into", "written")], models.Methods[^1].Model.DifferentPlaces());
                Assert.False(models.Methods[^1].Model.NeedsBigIntegerLimit, method.Display);
                continue;
            }
            models.Add(method);
            Assert.False(models.Methods[^1].Model.HasConditions, method.Display);
            plain++;
        }
        Assert.True(plain >= 60, $"only {plain}");
    }

    [Fact]
    public void The_start_of_a_proof_has_the_big_integer_limit_condition()
    {
        string folder = Directory.CreateTempSubdirectory("diesis-biglimit-").FullName;
        try
        {
            Assert.Equal(CheckExport.ExitAccepted, ModelCommand.Run([CompiledCodeSupport.Samples(true), "Diesis.Samples.BigIntegers.OfBytes", "--out", folder, "--start", "Start.lean"], static (_, run) => run()));
            string start = File.ReadAllText(Path.Combine(folder, "Start.lean"));
            string models = File.ReadAllText(Path.Combine(folder, "Compiled.lean"));
            Assert.Contains("OfBytes_is_right (a : Array (BitVec 8)) (_fit : Dotnet.BigIntegersFit) :\n    (Compiled.Diesis.Samples.BigIntegers.OfBytes.when a _fit).returns fun r => sorry", start, StringComparison.Ordinal);
            Assert.Contains("def Compiled.Diesis.Samples.BigIntegers.OfBytes.when (a : Array (BitVec 8)) (_fit : Dotnet.BigIntegersFit) :", models, StringComparison.Ordinal);
            Assert.Contains("for calls in which every BigInteger made from bytes or by a shift has at most 2147483584 bits", models, StringComparison.Ordinal);
        }
        finally
        {
            Directory.Delete(folder, recursive: true);
        }
    }

    [Fact]
    public void A_proposed_claim_carries_the_big_integer_limit_condition()
    {
        (int exit, string text) = ProposeTests.Propose($"{Samples}.{nameof(BigIntegerLimitSamples.BytesCopy)}", $"{Samples}.{nameof(BigIntegerLimitSamples.BytesCopySame)}", "--claim", "same");
        Assert.Contains("(fit1 : BigIntegersFit)", text, StringComparison.Ordinal);
        Assert.Contains("where every BigInteger made from bytes or by a shift has at most 2147483584 bits", text, StringComparison.Ordinal);
        Assert.Equal(CheckExport.ExitAccepted, exit);
    }

    /// <summary>
    /// Allocates one 256 MB byte array once to witness that .NET actually constructs a <see cref="BigInteger"/> past
    /// 2,147,483,584 bits and that subsequent operations throw or keep the oversized value.
    /// </summary>
    [Fact]
    public void Dotnet_can_build_a_big_integer_past_the_limit_from_bytes_and_shift()
    {
        const int mostBits = 2147483584;
        byte[] large = new byte[268435452];
        large[^1] = 0x7F;

        Assert.True(BigIntegerLimitSamples.BytesBitLength(large) > mostBits);
        Assert.Throws<OverflowException>(() => BigIntegerLimitSamples.BytesShiftRightOne(large));
        Assert.Throws<OverflowException>(() => BigIntegerLimitSamples.BytesDivideByTwo(large));
        Assert.Throws<OverflowException>(() => BigIntegerLimitSamples.BytesAddZero(large));

        if (Environment.Version.Major >= 11)
        {
            Assert.Equal(-1, BigIntegerLimitSamples.NegInTry(large));
            Assert.Equal(1, BigIntegerLimitSamples.GcdInTry(large));
            Assert.True(BigIntegerLimitSamples.BytesNegate(large).GetBitLength() > mostBits);
            Assert.True(BigIntegerLimitSamples.BytesGcd(large).GetBitLength() > mostBits);
            // 11.0.0 shifts past the limit, and 11.0.1 throws. A model says nothing about either, for its condition is that no number is so large.
            if (Environment.Version >= new Version(11, 0, 1)) Assert.Throws<OverflowException>(() => BigIntegerLimitSamples.ShiftUpBitLength());
            else Assert.True(BigIntegerLimitSamples.ShiftUpBitLength() > mostBits);
        }
        else
        {
            Assert.Equal(42, BigIntegerLimitSamples.NegInTry(large));
            Assert.Equal(42, BigIntegerLimitSamples.GcdInTry(large));
            Assert.Throws<OverflowException>(() => BigIntegerLimitSamples.BytesNegate(large));
            Assert.Throws<OverflowException>(() => BigIntegerLimitSamples.BytesGcd(large));
            Assert.Throws<OverflowException>(() => BigIntegerLimitSamples.ShiftUpBitLength());
        }
    }
}

// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Linq;

namespace Diesis.Proving;

/// <summary>
/// A calculation with <c>double</c>, <c>decimal</c> or <c>BigInteger</c>, a count of bits, or a question about the processor. Of those with <c>double</c>, and of <c>/</c> and <c>%</c> with <c>decimal</c>, the Lean library
/// knows no more than that they are calculations, and of the processor no more than that the answer is always the same. The others are written out there.
/// </summary>
/// <param name="Name">Its name in Lean.</param>
/// <param name="Arguments">The types of what it is given.</param>
/// <param name="Result">The type of what it gives.</param>
/// <param name="CanFail">Whether it may end with an exception.</param>
internal sealed record RealFunction(string Name, ImmutableArray<ModelType> Arguments, ModelType Result, bool CanFail)
{
    public static readonly ImmutableArray<RealFunction> All =
    [
        .. Same(ModelType.Double, 2, false, "add", "sub", "mul", "div", "rem", "max", "min", "pow", "atan2"),
        .. Same(ModelType.Double, 1, false, "neg", "abs", "sqrt", "floor", "ceiling", "truncate", "round", "exp", "log", "log10", "sin", "cos", "tan", "asin", "acos", "atan", "sinh", "cosh", "tanh", "cbrt", "log2"),
        new("Dotnet.Double.sort", [ModelType.ArrayOf(ModelType.Double)], ModelType.ArrayOf(ModelType.Double), false),
        .. new[] { "eq", "lt", "unordered" }.Select(static n => new RealFunction("Dotnet.Double." + n, [ModelType.Double, ModelType.Double], ModelType.Bool, false)),
        new("Dotnet.Double.isFinite", [ModelType.Double], ModelType.Bool, false),
        new("Dotnet.Double.roundTo", [ModelType.Double, ModelType.Bits32], ModelType.Double, true),
        new("Dotnet.Double.ofInt64", [ModelType.Bits64], ModelType.Double, false),
        new("Dotnet.Double.ofUInt64", [ModelType.Bits64], ModelType.Double, false),
        new("Dotnet.Double.toInt32", [ModelType.Double], ModelType.Bits32, false),
        new("Dotnet.Double.toInt64", [ModelType.Double], ModelType.Bits64, false),
        .. Same(ModelType.Decimal, 2, true, "add", "sub", "mul", "div", "rem"),
        .. Same(ModelType.Decimal, 1, false, "neg", "abs", "floor", "ceiling", "truncate", "round"),
        .. new[] { "eq", "lt" }.Select(static n => new RealFunction("Dotnet.Decimal." + n, [ModelType.Decimal, ModelType.Decimal], ModelType.Bool, false)),
        new("Dotnet.Decimal.ofInt64", [ModelType.Bits64], ModelType.Decimal, false),
        new("Dotnet.Decimal.ofUInt64", [ModelType.Bits64], ModelType.Decimal, false),
        new("Dotnet.Decimal.toInt32", [ModelType.Decimal], ModelType.Bits32, true),
        new("Dotnet.Decimal.toInt64", [ModelType.Decimal], ModelType.Bits64, true),
        new("Dotnet.Decimal.roundTo", [ModelType.Decimal, ModelType.Bits32], ModelType.Decimal, true),
        new("Dotnet.Decimal.roundWith", [ModelType.Decimal, ModelType.Bits32, ModelType.Bits32], ModelType.Decimal, true),
        .. Same(ModelType.BigInteger, 2, true, "add", "sub", "mul", "div", "rem"),
        .. Same(ModelType.BigInteger, 1, false, "neg", "abs"),
        .. new[] { "eq", "lt" }.Select(static n => new RealFunction("Dotnet.BigInteger." + n, [ModelType.BigInteger, ModelType.BigInteger], ModelType.Bool, false)),
        new("Dotnet.BigInteger.isEven", [ModelType.BigInteger], ModelType.Bool, false),
        new("Dotnet.BigInteger.getBitLength", [ModelType.BigInteger], ModelType.Bits64, false),
        new("Dotnet.BigInteger.getByteCount", [ModelType.BigInteger], ModelType.Bits32, false),
        new("Dotnet.BigInteger.getUnsignedByteCount", [ModelType.BigInteger], ModelType.Bits32, true),
        .. Same(ModelType.BigInteger, 2, true, "and", "or", "xor"),
        .. Same(ModelType.BigInteger, 1, true, "not"),
        .. Same(ModelType.BigInteger, 3, true, "modPow"),
        .. new[] { "shl", "shr", "pow" }.Select(static n => new RealFunction("Dotnet.BigInteger." + n, [ModelType.BigInteger, ModelType.Bits32], ModelType.BigInteger, true)),
        new("Dotnet.BigInteger.sign", [ModelType.BigInteger], ModelType.Bits32, false),
        .. Same(ModelType.BigInteger, 2, false, "gcd"),
        .. Same(ModelType.BigInteger, 1, false, "trailingZeroCount"),
        new("Dotnet.BigInteger.ofBytes", [ModelType.ArrayOf(ModelType.Bits(8)), ModelType.Bool, ModelType.Bool], ModelType.BigInteger, true),
        new("Dotnet.BigInteger.toBytes", [ModelType.BigInteger, ModelType.Bool], ModelType.ArrayOf(ModelType.Bits(8)), false),
        new("Dotnet.BigInteger.toUnsignedBytes", [ModelType.BigInteger, ModelType.Bool], ModelType.ArrayOf(ModelType.Bits(8)), true),
        .. new[] { 64, 128 }.SelectMany(static w => new[] { "ofInt", "ofUInt" }.Select(n => new RealFunction($"Dotnet.BigInteger.{n}{w}", [ModelType.Bits(w)], ModelType.BigInteger, false))),
        .. new[] { 8, 16, 32, 64, 128 }.SelectMany(static w => new[] { "toInt", "toUInt" }.Select(n => new RealFunction($"Dotnet.BigInteger.{n}{w}", [ModelType.BigInteger], ModelType.Bits(w), true))),
        new("Dotnet.Double.ofBits", [ModelType.Bits64], ModelType.Double, false),
        .. new[] { 32, 64 }.SelectMany(static w => new[] { "popCount", "leadingZeros", "trailingZeros" }.Select(n => new RealFunction($"Dotnet.BitOperations.{n}{w}", [ModelType.Bits(w)], ModelType.Bits32, false))),
        new("Dotnet.Processor.bmi2X64", [], ModelType.Bool, false),
    ];

    /// <summary>Whether the processor has the instructions of <c>Bmi2.X64</c>.</summary>
    public static RealFunction HasBmi2X64 => All[^1];

    private static readonly Dictionary<string, RealFunction> ByName = All.ToDictionary(static f => f.Name);

    /// <param name="type">Which kind of number it is about.</param>
    /// <param name="name">Its name in Lean without that of the type.</param>
    public static RealFunction Of(ModelType type, string name) => ByName[$"{type.Name}.{name}"];

    /// <summary>A count of bits: <c>popCount</c>, <c>leadingZeros</c> or <c>trailingZeros</c> of a number with 32 or 64 bits.</summary>
    public static RealFunction OfBits(string name, int width) => ByName[$"Dotnet.BitOperations.{name}{width}"];

    private static IEnumerable<RealFunction> Same(ModelType type, int count, bool canFail, params string[] names)
        => names.Select(n => new RealFunction($"{type.Name}.{n}", [.. Enumerable.Repeat(type, count)], type, canFail));
}

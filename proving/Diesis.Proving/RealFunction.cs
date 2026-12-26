// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Linq;

namespace Diesis.Proving;

/// <summary>
/// A calculation with <c>double</c> or <c>decimal</c>, of which the Lean library knows no more than that it is one, or a question about the processor, of which it knows no more than
/// that the answer is always the same.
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
        new("Dotnet.Processor.bmi2X64", [], ModelType.Bool, false),
    ];

    /// <summary>Whether the processor has the instructions of <c>Bmi2.X64</c>.</summary>
    public static RealFunction HasBmi2X64 => All[^1];

    private static readonly Dictionary<string, RealFunction> ByName = All.ToDictionary(static f => f.Name);

    /// <param name="type">Which kind of number it is about.</param>
    /// <param name="name">Its name in Lean without that of the type.</param>
    public static RealFunction Of(ModelType type, string name) => ByName[$"{type.Name}.{name}"];

    private static IEnumerable<RealFunction> Same(ModelType type, int count, bool canFail, params string[] names)
        => names.Select(n => new RealFunction($"{type.Name}.{n}", [.. Enumerable.Repeat(type, count)], type, canFail));
}

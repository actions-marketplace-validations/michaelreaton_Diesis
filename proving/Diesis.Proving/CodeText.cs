// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>Writes a value as a person writes it in C#.</summary>
internal static class CodeText
{
    /// <param name="value">The value, as <see cref="ModelRunner"/> has it.</param>
    /// <param name="type">Its type in the code. Null for several results of one call.</param>
    public static string Of(object? value, CilType? type)
    {
        switch (value)
        {
            case null: return "nothing";
            case bool yes: return yes ? "true" : "false";
            case double real:
                return double.IsNaN(real) ? "double.NaN" : double.IsPositiveInfinity(real) ? "double.PositiveInfinity" : double.IsNegativeInfinity(real) ? "double.NegativeInfinity"
                    : real.ToString("R", CultureInfo.InvariantCulture) is var digits && digits.All(static c => char.IsAsciiDigit(c) || c == '-') ? digits + ".0" : digits;
            case decimal real: return real.ToString(CultureInfo.InvariantCulture) + "m";
            case UInt128 number: return Number(number, type);
            case object[] parts when type?.Kind == CilTypeKind.Array || IsList(type):
                CilType? element = ElementOf(type!);
                return $"[{string.Join(", ", Elements([.. parts.Select(p => Of(p, element))]))}]";
            case object[] parts when type is not null && CodeTypes.Of(type).Record is { } record:
                return $"new {type.Text} {{ {string.Join(", ", record.Fields.Zip(parts, static (f, p) => $"{f.Name} = {Of(p, f.Code)}"))} }}";
            case object[] parts: return $"({string.Join(", ", parts.Select(static p => Of(p, null)))})";
            default: return value.ToString()!;
        }
    }

    /// <summary>The type of the elements of an array or a list, or null for another type.</summary>
    public static CilType? ElementOf(CilType type) => type.Kind == CilTypeKind.Generic ? type.Arguments is [var only] ? only : null : type.Element;

    /// <summary>The elements, with many equal ones in a row as one piece.</summary>
    private static IEnumerable<string> Elements(string[] elements)
    {
        for (int i = 0, next; i < elements.Length; i = next)
        {
            for (next = i + 1; next < elements.Length && elements[next] == elements[i];) next++;
            if (next - i > 5) yield return $".. Enumerable.Repeat({elements[i]}, {next - i})";
            else foreach (string one in elements[i..next]) yield return one;
        }
    }

    private static bool IsList(CilType? type) => type is not null && CodeTypes.ElementOfList(type) is not null;

    private static string Number(UInt128 number, CilType? type)
    {
        CilType? plain = type is null ? null : CodeTypes.Underlying(type);
        string text = plain is not { Kind: CilTypeKind.Primitive } ? type?.Text == "System.Int128" ? ((Int128)number).ToString(CultureInfo.InvariantCulture) : number.ToString(CultureInfo.InvariantCulture)
            : plain.Primitive switch
            {
                PrimitiveTypeCode.SByte => ((sbyte)(byte)number).ToString(CultureInfo.InvariantCulture),
                PrimitiveTypeCode.Int16 => ((short)(ushort)number).ToString(CultureInfo.InvariantCulture),
                PrimitiveTypeCode.Int32 => ((int)(uint)number) switch { int.MinValue => "int.MinValue", int.MaxValue => "int.MaxValue", var n => n.ToString(CultureInfo.InvariantCulture) },
                PrimitiveTypeCode.Int64 => ((long)(ulong)number) switch { long.MinValue => "long.MinValue", long.MaxValue => "long.MaxValue", var n => n.ToString(CultureInfo.InvariantCulture) },
                PrimitiveTypeCode.Char => $"(char){number.ToString(CultureInfo.InvariantCulture)}",
                _ => number.ToString(CultureInfo.InvariantCulture),
            };
        return plain is not null && type!.Kind != CilTypeKind.Primitive && plain.Kind == CilTypeKind.Primitive ? $"({type.Text}){text}" : text;
    }
}

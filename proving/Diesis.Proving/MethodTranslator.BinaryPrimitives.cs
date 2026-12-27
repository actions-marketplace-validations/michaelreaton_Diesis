// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <remarks>
/// <c>BinaryPrimitives</c> reads and writes integers from and to byte spans in little-endian or big-endian byte order and reverses byte order of integers.
/// Its code in .NET uses <c>MemoryMarshal</c>, <c>Unsafe</c>, and processor intrinsics, so each supported overload has its exact meaning here.
/// </remarks>
internal sealed partial class MethodTranslator
{
    /// <summary>A call of a method of <c>System.Buffers.Binary.BinaryPrimitives</c>. Null when it is of another type.</summary>
    private bool? CallOfBinaryPrimitives(CilMethod callee, CilInstruction instruction, CodeState state, ref StepPlace? place)
    {
        if (!callee.IsStatic || callee.Assembly.Name != "System.Private.CoreLib" || callee.TypeName != "System.Buffers.Binary.BinaryPrimitives")
            return null;

        CilType[] types = [.. callee.Signature.ParameterTypes];
        if (callee.Name == "ReverseEndianness")
        {
            if (types is not [var only] || IntegerWidth(only) is not var (width, signed))
                throw Refuse($"the method {callee.Display}", instruction);
            ModelValue raw = Pop(state, instruction);
            if (!raw.Type.IsBits || raw.Type.Width != Math.Max(width, 32))
                throw Refuse("a value of another type than its place", instruction);
            ModelValue reversed = ReverseBytes(_values.Resize(raw, width, signed: false), width);
            Push(state, _values.Resize(reversed, Math.Max(width, 32), signed));
            return true;
        }

        if (ParseBinaryOperation(callee.Name) is not var (kind, opWidth, opSigned, bigEndian))
            throw Refuse($"the method {callee.Display}", instruction);

        int byteCount = opWidth / 8;
        switch (kind)
        {
            case BinaryKind.Read when types is [var srcType] && IsByteSpan(srcType):
            {
                ModelValue source = SpanOf(Pop(state, instruction), state, instruction);
                ModelValue content = Read(state, source, instruction);
                if (content.Type != ModelType.ArrayOf(ModelType.Bits8))
                    throw Refuse("a value of another type than its place", instruction);
                ModelValue tooShort = _values.Compare(ModelOperation.UnsignedLess, _values.Length(content), _values.Literal(32, (ulong)byteCount));
                bool hadPlace = place is not null;
                if (!Fails(tooShort, "System.ArgumentOutOfRangeException", ref place)) return false;
                if (hadPlace && place is null) return true;
                Push(state, _values.Resize(ReadBytes(content, byteCount, bigEndian), Math.Max(opWidth, 32), opSigned));
                return true;
            }
            case BinaryKind.TryRead when types is [var srcType, { IsPlace: true } outType] && IsByteSpan(srcType) && IntegerWidth(outType.Element!) == (opWidth, opSigned):
            {
                ModelValue into = Pop(state, instruction);
                if (TypeOf(TypeAt(into, instruction), instruction) != ModelType.Bits(opWidth))
                    throw Refuse("a value of another type than its place", instruction);
                ModelValue source = SpanOf(Pop(state, instruction), state, instruction);
                ModelValue content = Read(state, source, instruction);
                if (content.Type != ModelType.ArrayOf(ModelType.Bits8))
                    throw Refuse("a value of another type than its place", instruction);
                ModelValue tooShort = _values.Compare(ModelOperation.UnsignedLess, _values.Length(content), _values.Literal(32, (ulong)byteCount));
                if (place is not null) tooShort = Known(tooShort, place);
                ModelValue ok = _values.Not(tooShort);
                ModelValue zero = _values.Literal(opWidth, 0);
                ModelValue value = ok == _values.False ? zero
                    : ok == _values.True ? ReadBytes(content, byteCount, bigEndian)
                    : _values.Select(ok, ReadBytes(content, byteCount, bigEndian), zero);
                Write(state, into, value, instruction);
                Push(state, _values.FromBool(ok));
                return true;
            }
            case BinaryKind.Write when types is [var dstType, var valType] && IsWritableByteSpan(dstType) && IntegerWidth(valType) == (opWidth, opSigned):
            {
                ModelValue raw = Pop(state, instruction);
                if (!raw.Type.IsBits || raw.Type.Width != Math.Max(opWidth, 32))
                    throw Refuse("a value of another type than its place", instruction);
                ModelValue destination = SpanOf(Pop(state, instruction), state, instruction);
                ModelValue content = Read(state, destination, instruction);
                if (content.Type != ModelType.ArrayOf(ModelType.Bits8))
                    throw Refuse("a value of another type than its place", instruction);
                ModelValue tooShort = _values.Compare(ModelOperation.UnsignedLess, _values.Length(content), _values.Literal(32, (ulong)byteCount));
                bool hadPlace = place is not null;
                if (!Fails(tooShort, "System.ArgumentOutOfRangeException", ref place)) return false;
                if (hadPlace && place is null) return true;
                Write(state, destination, WriteBytes(content, _values.Resize(raw, opWidth, signed: false), byteCount, bigEndian), instruction);
                return true;
            }
            case BinaryKind.TryWrite when types is [var dstType, var valType] && IsWritableByteSpan(dstType) && IntegerWidth(valType) == (opWidth, opSigned):
            {
                ModelValue raw = Pop(state, instruction);
                if (!raw.Type.IsBits || raw.Type.Width != Math.Max(opWidth, 32))
                    throw Refuse("a value of another type than its place", instruction);
                ModelValue destination = SpanOf(Pop(state, instruction), state, instruction);
                ModelValue content = Read(state, destination, instruction);
                if (content.Type != ModelType.ArrayOf(ModelType.Bits8))
                    throw Refuse("a value of another type than its place", instruction);
                ModelValue tooShort = _values.Compare(ModelOperation.UnsignedLess, _values.Length(content), _values.Literal(32, (ulong)byteCount));
                if (place is not null) tooShort = Known(tooShort, place);
                ModelValue ok = _values.Not(tooShort);
                if (ok != _values.False)
                {
                    ModelValue updated = WriteBytes(content, _values.Resize(raw, opWidth, signed: false), byteCount, bigEndian);
                    Write(state, destination, ok == _values.True ? updated : _values.Select(ok, updated, content), instruction);
                }
                Push(state, _values.FromBool(ok));
                return true;
            }
            default:
                throw Refuse($"the method {callee.Display}", instruction);
        }
    }

    private enum BinaryKind { Read, TryRead, Write, TryWrite }

    private static bool IsByteSpan(CilType type) => CodeTypes.ElementOfSpan(type)?.Is(PrimitiveTypeCode.Byte) == true;

    private static bool IsWritableByteSpan(CilType type) => type.Kind == CilTypeKind.Generic && type.Element!.Text == "System.Span`1" && IsByteSpan(type);

    private static (int Width, bool Signed)? IntegerWidth(CilType type) => type.Kind switch
    {
        CilTypeKind.Primitive => type.Primitive switch
        {
            PrimitiveTypeCode.SByte => (8, true),
            PrimitiveTypeCode.Byte => (8, false),
            PrimitiveTypeCode.Int16 => (16, true),
            PrimitiveTypeCode.UInt16 => (16, false),
            PrimitiveTypeCode.Int32 => (32, true),
            PrimitiveTypeCode.UInt32 => (32, false),
            PrimitiveTypeCode.Int64 => (64, true),
            PrimitiveTypeCode.UInt64 => (64, false),
            _ => null,
        },
        CilTypeKind.Named when IsWideType(type) => (128, type.Text == "System.Int128"),
        _ => null,
    };

    private static (BinaryKind Kind, int Width, bool Signed, bool BigEndian)? ParseBinaryOperation(string name)
    {
        BinaryKind kind;
        ReadOnlySpan<char> rest;
        if (name.StartsWith("TryRead", StringComparison.Ordinal)) { kind = BinaryKind.TryRead; rest = name.AsSpan(7); }
        else if (name.StartsWith("Read", StringComparison.Ordinal)) { kind = BinaryKind.Read; rest = name.AsSpan(4); }
        else if (name.StartsWith("TryWrite", StringComparison.Ordinal)) { kind = BinaryKind.TryWrite; rest = name.AsSpan(8); }
        else if (name.StartsWith("Write", StringComparison.Ordinal)) { kind = BinaryKind.Write; rest = name.AsSpan(5); }
        else return null;

        bool bigEndian;
        if (rest.EndsWith("LittleEndian", StringComparison.Ordinal)) { bigEndian = false; rest = rest[..^12]; }
        else if (rest.EndsWith("BigEndian", StringComparison.Ordinal)) { bigEndian = true; rest = rest[..^9]; }
        else return null;

        return rest switch
        {
            "Int16" => (kind, 16, true, bigEndian),
            "UInt16" => (kind, 16, false, bigEndian),
            "Int32" => (kind, 32, true, bigEndian),
            "UInt32" => (kind, 32, false, bigEndian),
            "Int64" => (kind, 64, true, bigEndian),
            "UInt64" => (kind, 64, false, bigEndian),
            "Int128" => (kind, 128, true, bigEndian),
            "UInt128" => (kind, 128, false, bigEndian),
            _ => null,
        };
    }

    private ModelValue ReverseBytes(ModelValue value, int width)
    {
        if (width == 8) return value;
        int byteCount = width / 8;
        if (value.IsLiteral)
        {
            UInt128 raw = value.Literal, swapped = 0;
            for (int i = 0; i < byteCount; i++)
                swapped |= ((raw >> (i * 8)) & 0xFF) << ((byteCount - 1 - i) * 8);
            return _values.Literal(width, swapped);
        }
        ModelValue? result = null;
        for (int i = 0; i < byteCount; i++)
        {
            int fromShift = i * 8, toShift = (byteCount - 1 - i) * 8;
            ModelValue part = fromShift == 0 ? value : _values.Shift(ModelOperation.UnsignedShiftRight, value, _values.Literal(32, (ulong)fromShift));
            ModelValue b = _values.Resize(_values.Resize(part, 8, signed: false), width, signed: false);
            ModelValue placed = toShift == 0 ? b : _values.Shift(ModelOperation.ShiftLeft, b, _values.Literal(32, (ulong)toShift));
            result = result is null ? placed : _values.Binary(ModelOperation.Or, result, placed);
        }
        return result!;
    }

    private ModelValue ReadBytes(ModelValue content, int byteCount, bool bigEndian)
    {
        int width = byteCount * 8;
        ModelValue? result = null;
        for (int i = 0; i < byteCount; i++)
        {
            ModelValue b = _values.Resize(_values.Element(content, _values.Literal(32, (ulong)i)), width, signed: false);
            int shiftBits = (bigEndian ? byteCount - 1 - i : i) * 8;
            ModelValue placed = shiftBits == 0 ? b : _values.Shift(ModelOperation.ShiftLeft, b, _values.Literal(32, (ulong)shiftBits));
            result = result is null ? placed : _values.Binary(ModelOperation.Or, result, placed);
        }
        return result!;
    }

    private ModelValue WriteBytes(ModelValue content, ModelValue value, int byteCount, bool bigEndian)
    {
        ModelValue updated = content;
        for (int i = 0; i < byteCount; i++)
        {
            int shiftBits = (bigEndian ? byteCount - 1 - i : i) * 8;
            ModelValue shifted = shiftBits == 0 ? value : _values.Shift(ModelOperation.UnsignedShiftRight, value, _values.Literal(32, (ulong)shiftBits));
            updated = _values.SetElement(updated, _values.Literal(32, (ulong)i), _values.Resize(shifted, 8, signed: false));
        }
        return updated;
    }
}

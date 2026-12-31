// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <remarks>
/// The methods of <c>BitOperations</c> that count bits ask first what the processor can do, so their code is not read. The Lean library says what they count. Rotations, and the methods of
/// <c>int</c>, <c>uint</c>, <c>long</c> and <c>ulong</c> with the same names, have code without such a question, and that code is read. <c>BitOperationsTests</c> compares all of them with .NET.
/// </remarks>
internal sealed partial class MethodTranslator
{
    /// <summary>Whether the runtime replaces the method by an instruction that does the same as its code.</summary>
    private static bool IsRotationOrCount(CilMethod method)
        => method.Assembly.Name == "System.Private.CoreLib" && method.Signature.ParameterTypes.All(static p => p.Primitive is >= PrimitiveTypeCode.Int32 and <= PrimitiveTypeCode.UInt64)
            && (method.TypeName, method.Name) is ("System.Numerics.BitOperations", "RotateLeft" or "RotateRight" or "TrailingZeroCount")
                or ("System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64", "RotateLeft" or "RotateRight" or "PopCount" or "LeadingZeroCount" or "TrailingZeroCount")
                or ("System.UInt32" or "System.UInt64", "Log2");

    /// <summary>Why a method with a call of one of them has no model.</summary>
    internal const string SignedLogarithm = "a logarithm of a signed number, which .NET 10 and 11 do not always calculate as its code says";

    /// <summary>
    /// Whether the method is <c>int.Log2</c>, <c>long.Log2</c> or <c>nint.Log2</c>. Their code throws for a negative number, and what .NET 10 and 11 put in place of a call does not always do that: a constant makes
    /// the calling method an invalid program, and .NET 11 can throw before an operand that comes first, or not at all when nobody uses the result.
    /// </summary>
    /// <remarks>So a method with such a call is refused, also when nothing comes to the call. <see cref="LoadedTypes"/> looks at all of the code and finds them.</remarks>
    internal static bool IsSignedLogarithm(CilMethod method)
        => method.Assembly.Name == "System.Private.CoreLib" && (method.TypeName, method.Name) is ("System.Int32" or "System.Int64" or "System.IntPtr", "Log2");

    /// <summary>
    /// On a processor without an instruction for it, .NET counts before it does anything for the operands that stand to the left, though these come first. That can only be seen with a variable that one of them changes
    /// through a reference.
    /// </summary>
    private void RequireCountInOrder(CilMethod callee, CilInstruction instruction, CodeState state)
    {
        if (callee.Name is "LeadingZeroCount" or "TrailingZeroCount" && callee.Assembly.Name == "System.Private.CoreLib" && state.HasEffectBelow(1) && _blocks.OperandNamesReferred(instruction.Offset, i => CilStack.Of(_assembly, i)))
            throw Refuse($"{callee.Name} beside a variable that another operand may change", instruction);
    }

    /// <summary>A call of a method that counts bits, or makes a <c>double</c> or <c>float</c> of them. Null when it is anything else.</summary>
    private bool? CallOfBits(CilMethod callee, CilInstruction instruction, CodeState state)
    {
        if (!callee.IsStatic || callee.Assembly.Name != "System.Private.CoreLib" || callee.Signature.ParameterTypes is not [{ Kind: CilTypeKind.Primitive, Primitive: var given }]) return null;
        if (callee is { TypeName: "System.BitConverter", Name: "Int64BitsToDouble" or "UInt64BitsToDouble" })
        {
            PushOfBits(ModelType.Double);
            return true;
        }
        if (callee is { TypeName: "System.BitConverter", Name: "Int32BitsToSingle" or "UInt32BitsToSingle" })
        {
            PushOfBits(ModelType.Single);
            return true;
        }
        if (callee.TypeName != "System.Numerics.BitOperations" || given is not (PrimitiveTypeCode.UInt32 or PrimitiveTypeCode.UInt64)) return null;
        int width = given == PrimitiveTypeCode.UInt32 ? 32 : 64;
        switch (callee.Name)
        {
            case "PopCount":
                Push(state, Count("popCount", PopBits(width)));
                return true;
            case "LeadingZeroCount":
                Push(state, Count("leadingZeros", PopBits(width)));
                return true;
            case "TrailingZeroCount":
                Push(state, Count("trailingZeros", PopBits(width)));
                return true;
            case "Log2":
                // Of zero it is zero, as of one. Its code begins with this too.
                Push(state, _values.Binary(ModelOperation.Subtract, _values.Literal(32, (UInt128)(width - 1)), Count("leadingZeros", _values.Binary(ModelOperation.Or, PopBits(width), _values.Literal(width, 1)))));
                return true;
            case "RoundUpToPowerOf2":
            {
                // What its code does on a processor without these instructions: every bit below the highest 1 of the number before becomes 1.
                ModelValue one = _values.Literal(width, 1), filled = _values.Binary(ModelOperation.Subtract, PopBits(width), one);
                for (int by = 1; by < width; by *= 2) filled = _values.Binary(ModelOperation.Or, filled, _values.Shift(ModelOperation.UnsignedShiftRight, filled, _values.Literal(32, (UInt128)by)));
                Push(state, _values.Binary(ModelOperation.Add, filled, one));
                return true;
            }
            default:
                return null;
        }

        ModelValue Count(string name, ModelValue number) => _values.Calculate(RealFunction.OfBits(name, width), number);

        void PushOfBits(ModelType type)
        {
            ModelValue bits = PopBits(type.Width);
            _makesOfBits |= MayBeNoNumber(type, bits);
            Push(state, _values.Calculate(RealFunction.Of(type, "ofBits"), bits));
        }

        ModelValue PopBits(int bits) => Pop(state, instruction) is var value && value.Type == ModelType.Bits(bits) ? value : throw Refuse("a value of another type than its place", instruction);
    }
}

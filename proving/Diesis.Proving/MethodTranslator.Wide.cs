// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <remarks>
/// An <c>Int128</c> and a <c>UInt128</c> are numbers of 128 bits, as exact as an <c>int</c>. For .NET they are structs, and an operator of them is a method that asks what the
/// processor can do. So each operator has its meaning here: that of the instruction for shorter numbers. <c>CompiledCodeTests</c> runs each of them beside its model.
/// </remarks>
internal sealed partial class MethodTranslator
{
    private static bool IsWide(CilMethod method) => method.TypeName is "System.Int128" or "System.UInt128" && method.Assembly.Name == "System.Private.CoreLib";

    /// <summary>A number from its upper and its lower half.</summary>
    private bool NewWide(CilMethod constructor, CilInstruction instruction, CodeState state)
    {
        (ModelValue upper, ModelValue lower) = PopPair(state, instruction);
        if (constructor.Signature.ParameterTypes.Length != 2 || upper.Type != ModelType.Bits64) throw Refuse($"the method {constructor.Display}", instruction);
        Push(state, upper.IsLiteral && lower.IsLiteral ? _values.Literal(128, (upper.Literal << 64) | lower.Literal)
            : _values.Binary(ModelOperation.Or, _values.Shift(ModelOperation.ShiftLeft, _values.Resize(upper, 128, signed: false), _values.Literal(32, 64)), _values.Resize(lower, 128, signed: false)));
        return true;
    }

    private ModelValue UpperHalf(ModelValue product) => _values.Resize(_values.Shift(ModelOperation.UnsignedShiftRight, product, _values.Literal(32, 64)), 64, signed: false);

    /// <summary>A call of a method that is a calculation with 128 bits. Null when it is anything else.</summary>
    private bool? CallOfWide(CilMethod callee, CilInstruction instruction, CodeState state, ref StepPlace? place)
    {
        CilType[] types = [.. callee.Signature.ParameterTypes];
        if (callee is { TypeName: "System.Math", Name: "BigMul", IsStatic: true } && callee.Assembly.Name == "System.Private.CoreLib" && types.Length == 2 && IsWideType(callee.Signature.ReturnType))
        {
            (ModelValue x, ModelValue y) = PopPair(state, instruction);
            bool isSigned = IsSigned(types[0]);
            Push(state, _values.Binary(ModelOperation.Multiply, _values.Resize(x, 128, isSigned), _values.Resize(y, 128, isSigned)));
            return true;
        }
        if (callee is { TypeName: "System.Math", Name: "BigMul", IsStatic: true } && callee.Assembly.Name == "System.Private.CoreLib" && types is [_, _, { IsPlace: true }]
            && callee.Signature.ReturnType is { Kind: CilTypeKind.Primitive, Primitive: PrimitiveTypeCode.Int64 or PrimitiveTypeCode.UInt64 } half)
        {
            // The lower half goes to the place, and the upper one is the result.
            ModelValue place64 = Pop(state, instruction);
            if (TypeOf(TypeAt(place64, instruction), instruction) != ModelType.Bits64) throw Refuse("a value of another type than its place", instruction);
            (ModelValue x, ModelValue y) = PopPair(state, instruction);
            if (x.Type != ModelType.Bits64 || y.Type != ModelType.Bits64) throw Refuse("a value of another type than its place", instruction);
            ModelValue product = _values.Binary(ModelOperation.Multiply, _values.Resize(x, 128, IsSigned(half)), _values.Resize(y, 128, IsSigned(half)));
            Write(state, place64, _values.Resize(product, 64, signed: false), instruction);
            Push(state, UpperHalf(product));
            return true;
        }
        if (callee is { TypeName: "System.Runtime.Intrinsics.X86.Bmi2.X64", IsStatic: true } && callee.Assembly.Name == "System.Private.CoreLib")
        {
            ModelValue isThere = _values.Calculate(RealFunction.HasBmi2X64);
            if (callee.Name == "get_IsSupported" && types.Length == 0)
            {
                Push(state, _values.FromBool(isThere));
                return true;
            }
            if (callee.Name == "MultiplyNoFlags" && types is [{ Primitive: PrimitiveTypeCode.UInt64 }, { Primitive: PrimitiveTypeCode.UInt64 }])
            {
                (ModelValue x, ModelValue y) = PopPair(state, instruction);
                if (x.Type != ModelType.Bits64 || y.Type != ModelType.Bits64) throw Refuse("a value of another type than its place", instruction);
                Push(state, UpperHalf(_values.Binary(ModelOperation.Multiply, _values.Resize(x, 128, signed: false), _values.Resize(y, 128, signed: false))));
                return Fails(_values.Not(isThere), "System.PlatformNotSupportedException", ref place);
            }
            throw Refuse($"the method {callee.Display}", instruction);
        }
        if (!IsWide(callee)) return null;
        if (!callee.IsStatic) throw Refuse($"the method {callee.Display}", instruction);
        bool signed = callee.TypeName == "System.Int128";
        if (callee.Name is "op_Implicit" or "op_Explicit" or "op_CheckedExplicit") return ConvertWide(callee, types[0], callee.Signature.ReturnType, instruction, state, ref place);

        UInt128? constant = (callee.Name, signed) switch
        {
            ("get_Zero" or "get_MinValue", false) or ("get_Zero", true) => 0,
            ("get_One", _) => 1,
            ("get_NegativeOne", true) or ("get_MaxValue", false) => UInt128.MaxValue,
            ("get_MaxValue", true) => (UInt128)Int128.MaxValue,
            ("get_MinValue", true) => (UInt128)Int128.MinValue,
            _ => null,
        };
        if (constant is { } number)
        {
            Push(state, _values.Literal(128, number));
            return true;
        }

        if (callee.Name is "op_LeftShift" or "op_RightShift" or "op_UnsignedRightShift")
        {
            ModelValue by = PopNumber(state, instruction);
            if (by.Type != ModelType.Bits32) throw Refuse("a value of another type than its place", instruction);
            // As for the shorter numbers, only the lowest bits count.
            by = by.IsLiteral ? _values.Literal(32, by.Literal & 127) : _values.Binary(ModelOperation.And, by, _values.Literal(32, 127));
            Push(state, _values.Shift(callee.Name switch
            {
                "op_LeftShift" => ModelOperation.ShiftLeft,
                "op_RightShift" when signed => ModelOperation.SignedShiftRight,
                _ => ModelOperation.UnsignedShiftRight,
            }, PopWide(), by));
            return true;
        }

        ModelValue zero = _values.Literal(128, 0);
        ModelValue one = _values.Literal(128, 1);
        ILOpCode add = signed ? ILOpCode.Add_ovf : ILOpCode.Add_ovf_un;
        ILOpCode subtract = signed ? ILOpCode.Sub_ovf : ILOpCode.Sub_ovf_un;
        if (types is [var only] && IsWideType(only))
        {
            ModelValue a = PopWide();
            switch (callee.Name)
            {
                case "op_UnaryPlus":
                    Push(state, a);
                    return true;
                case "op_UnaryNegation":
                    Push(state, _values.Unary(ModelOperation.Negate, a));
                    return true;
                case "op_OnesComplement":
                    Push(state, _values.Unary(ModelOperation.Complement, a));
                    return true;
                case "op_Increment":
                    Push(state, _values.Binary(ModelOperation.Add, a, one));
                    return true;
                case "op_Decrement":
                    Push(state, _values.Binary(ModelOperation.Subtract, a, one));
                    return true;
                case "op_CheckedUnaryNegation":
                    return CalculateChecked(subtract, zero, a, state, ref place);
                case "op_CheckedIncrement":
                    return CalculateChecked(add, a, one, state, ref place);
                case "op_CheckedDecrement":
                    return CalculateChecked(subtract, a, one, state, ref place);
                case "IsNegative" when signed:
                    Push(state, _values.FromBool(_values.Compare(ModelOperation.SignedLess, a, zero)));
                    return true;
                case "Abs" when signed:
                    Push(state, _values.Select(_values.Compare(ModelOperation.SignedLess, a, zero), _values.Unary(ModelOperation.Negate, a), a));
                    return Fails(_values.Equal(a, _values.Literal(128, (UInt128)Int128.MinValue)), "System.OverflowException", ref place);
            }
        }
        else if (types.Length == 2 && types.All(IsWideType))
        {
            ModelValue b = PopWide();
            ModelValue a = PopWide();
            ModelOperation? plain = callee.Name switch
            {
                "op_Addition" => ModelOperation.Add,
                "op_Subtraction" => ModelOperation.Subtract,
                "op_Multiply" => ModelOperation.Multiply,
                "op_BitwiseAnd" => ModelOperation.And,
                "op_BitwiseOr" => ModelOperation.Or,
                "op_ExclusiveOr" => ModelOperation.Xor,
                _ => null,
            };
            if (plain is { } operation)
            {
                Push(state, _values.Binary(operation, a, b));
                return true;
            }
            ModelValue? answer = callee.Name switch
            {
                "op_Equality" => _values.Equal(a, b),
                "op_Inequality" => _values.Not(_values.Equal(a, b)),
                "op_LessThan" => Less(a, b),
                "op_GreaterThan" => Less(b, a),
                "op_LessThanOrEqual" => _values.Not(Less(b, a)),
                "op_GreaterThanOrEqual" => _values.Not(Less(a, b)),
                _ => null,
            };
            if (answer is not null)
            {
                Push(state, _values.FromBool(answer));
                return true;
            }
            switch (callee.Name)
            {
                case "Max":
                    Push(state, _values.Select(Less(a, b), b, a));
                    return true;
                case "Min":
                    Push(state, _values.Select(Less(b, a), b, a));
                    return true;
                case "op_CheckedAddition":
                    return CalculateChecked(add, a, b, state, ref place);
                case "op_CheckedSubtraction":
                    return CalculateChecked(subtract, a, b, state, ref place);
                case "op_CheckedMultiply":
                    return CalculateChecked(signed ? ILOpCode.Mul_ovf : ILOpCode.Mul_ovf_un, a, b, state, ref place);
                case "op_Division" or "op_CheckedDivision":
                    return Divide(signed ? ILOpCode.Div : ILOpCode.Div_un, a, b, state, ref place);
                case "op_Modulus":
                    return Divide(signed ? ILOpCode.Rem : ILOpCode.Rem_un, a, b, state, ref place);
            }
        }
        throw Refuse($"the method {callee.Display}", instruction);

        ModelValue Less(ModelValue x, ModelValue y) => _values.Compare(signed ? ModelOperation.SignedLess : ModelOperation.UnsignedLess, x, y);

        ModelValue PopWide() => Pop(state, instruction) is var value && value.Type == ModelType.Bits128 ? value : throw Refuse("a value of another type than its place", instruction);
    }

    private static bool IsWideType(CilType type) => type.Kind == CilTypeKind.Named && type.Text is "System.Int128" or "System.UInt128" && CodeTypes.Of(type) == ModelType.Bits128;

    /// <summary>A conversion with 128 bits on one side or on both. It goes by the sign that the type of the number has, also when it is not checked.</summary>
    private bool ConvertWide(CilMethod callee, CilType from, CilType to, CilInstruction instruction, CodeState state, ref StepPlace? place)
    {
        if (!IsNumber(from) || !IsNumber(to)) throw Refuse($"the conversion of {from.Text} to {to.Text}", instruction);
        ModelValue a = Pop(state, instruction);
        int width = CodeTypes.Of(to).Width;
        if (!a.Type.IsBits || a.Type.Width != Math.Max(CodeTypes.Of(from).Width, 32)) throw Refuse("a value of another type than its place", instruction);
        var conversion = new Conversion(width, HasSign(to), callee.Name == "op_CheckedExplicit", !HasSign(from));
        ModelValue number = _values.Resize(a, width, HasSign(from));
        Push(state, _values.Resize(number, Math.Max(width, 32), conversion.Signed));
        return !conversion.Checked || Fails(_values.Not(Fits(conversion, a, number)), "System.OverflowException", ref place);

        static bool IsNumber(CilType type) => IsWideType(type) || (type.Kind == CilTypeKind.Primitive && type.Primitive is >= PrimitiveTypeCode.Char and <= PrimitiveTypeCode.UInt64);

        static bool HasSign(CilType type) => type.Kind == CilTypeKind.Named ? type.Text == "System.Int128" : IsSigned(type);
    }
}

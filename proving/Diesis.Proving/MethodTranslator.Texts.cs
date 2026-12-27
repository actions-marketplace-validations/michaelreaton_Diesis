// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <remarks>
/// A <c>string</c> is a value: null, or its characters of 16 bits. Nothing can change one, so whether two variables have the same object could only be seen by a comparison of
/// references, and that is refused. The methods here have their meaning from this file and not from their code, since the runtime replaces them or reads the memory behind them.
/// <c>CompiledCodeTests</c> runs each of them beside its model. A method that goes by the rules of a language or of the machine it runs on is refused.
/// </remarks>
internal sealed partial class MethodTranslator
{
    /// <summary>For each method on a text the number of <see cref="StringComparison"/> that compares character by character.</summary>
    private const ulong Ordinal = (ulong)StringComparison.Ordinal;

    private static bool IsString(CilType type) => type.Is(PrimitiveTypeCode.String);

    private static bool IsCharacters(ModelValue value) => value.Type == ModelType.Characters;

    /// <summary>Drops the texts that a method is given and of which nothing depends. A model has no place for them.</summary>
    private void DropUnreadTexts(ModelValue?[] inputs, System.Collections.Generic.HashSet<ModelValue> used)
    {
        for (int i = 0; i < inputs.Length; i++)
            if (!_parameters[i].IsPlace && inputs[i] is { } input && IsCharacters(input) && !used.Contains(input)) inputs[i] = null;
    }

    /// <summary>One of two values of which one is a text: null is one too, and with a text of which nothing is known the choice is not known either.</summary>
    /// <returns>False when they are something else.</returns>
    private bool AsTexts(ref ModelValue a, ref ModelValue b)
    {
        if (IsAnyText(a) || IsAnyText(b) || IsBoxedValue(a) || IsBoxedValue(b))
        {
            if (!(IsAnyText(a) || IsBoxedValue(a) || IsCharacters(a) || a == _null) || !(IsAnyText(b) || IsBoxedValue(b) || IsCharacters(b) || b == _null)) return false;
            a = b = _opaque;
            return true;
        }
        if (!IsCharacters(a) && !IsCharacters(b)) return false;
        a = OrNull(a);
        b = OrNull(b);
        return IsCharacters(a) && IsCharacters(b);
    }

    private ModelValue OrNull(ModelValue value) => value == _null ? _values.Characters(null) : value;

    /// <summary>The same for any number of ways that meet.</summary>
    private void AsTexts(ModelValue[] ways)
    {
        if (!ways.Any(w => IsAnyText(w) || IsBoxedValue(w) || IsCharacters(w)) || !ways.All(w => IsAnyText(w) || IsBoxedValue(w) || IsCharacters(w) || w == _null)) return;
        bool isKnown = !ways.Any(w => IsAnyText(w) || IsBoxedValue(w));
        for (int i = 0; i < ways.Length; i++) ways[i] = isKnown ? OrNull(ways[i]) : _opaque;
    }

    /// <summary>A text as a variable of the type <c>string</c> or <c>object</c> has it. Null when it is no text.</summary>
    private ModelValue? NarrowText(ModelValue value, CilType type)
        => IsString(type) ? value == _null ? _values.Characters(null) : IsCharacters(value) || IsAnyText(value) ? value : null
            : IsCharacters(value) && type.Is(PrimitiveTypeCode.Object) ? _opaque : null;

    /// <summary>A text whose characters are read or compared.</summary>
    private ModelValue PopText(CodeState state, CilInstruction instruction)
    {
        ModelValue text = OrNull(Pop(state, instruction));
        return IsCharacters(text) ? text : throw Refuse("a text that is not known", instruction);
    }

    /// <summary>The characters of a text on which a method is called. With null, .NET fails there.</summary>
    /// <returns>Null when there is a step to write and no place for it, or when it always fails.</returns>
    private ModelValue? UnitsOf(ModelValue text, ref StepPlace? place)
        => Fails(_values.IsNull(text), "System.NullReferenceException", ref place) ? _values.Units(text) : null;

    /// <summary>A call of a method of <c>string</c>. Null when it is of something else, or of one that is read from its code.</summary>
    private bool? CallOfText(CilMethod callee, CilInstruction instruction, CodeState state, ref StepPlace? place)
    {
        if (callee.Assembly.Name != "System.Private.CoreLib") return null;
        CilType[] types = [.. callee.Signature.ParameterTypes];
        // Its only question is whether its first argument is null.
        if (callee is { TypeName: "System.ArgumentNullException", Name: "ThrowIfNull" } && types.Length == 2 && state.Stack.Count >= 2 && IsCharacters(state.Stack[^2]))
        {
            Pop(state, instruction);
            return Fails(_values.IsNull(Pop(state, instruction)), "System.ArgumentNullException", ref place);
        }
        if (callee.TypeName != "System.String") return null;
        switch (callee.Name)
        {
            case "get_Length":
            {
                if (UnitsOf(PopText(state, instruction), ref place) is not { } units) return false;
                Push(state, _values.Length(units));
                return true;
            }
            case "get_Chars":
            {
                ModelValue index = PopNumber(state, instruction);
                if (UnitsOf(PopText(state, instruction), ref place) is not { } units) return false;
                if (!Fails(_values.Not(_values.InRange(index, units)), "System.IndexOutOfRangeException", ref place)) return false;
                Push(state, _values.Resize(_values.Element(units, index), 32, signed: false));
                return true;
            }
            case "op_Equality" or "op_Inequality":
            {
                ModelValue b = PopText(state, instruction), a = PopText(state, instruction);
                Push(state, _values.FromBool(callee.Name == "op_Equality" ? _values.Equal(a, b) : _values.Not(_values.Equal(a, b))));
                return true;
            }
            case "Equals" when types.Length == (callee.IsStatic ? 2 : 1) || (types.Length == (callee.IsStatic ? 3 : 2) && types[^1].Text == "System.StringComparison"):
            {
                if (types[^1].Text == "System.StringComparison") RequireOrdinal(callee, Pop(state, instruction), instruction);
                ModelValue b = PopText(state, instruction), a = PopText(state, instruction);
                if (!callee.IsStatic && b is { Operation: ModelOperation.Text, Name: not null } && state.StackHasEffect.Contains(true))
                {
                    if (place is null) return false;
                    if (Known(_values.IsNull(a), place) != _values.False)
                        throw Refuse("string.Equals with a constant text after an operand that has an effect", instruction);
                }
                if (!callee.IsStatic && !Fails(_values.IsNull(a), "System.NullReferenceException", ref place)) return false;
                Push(state, _values.FromBool(_values.Equal(a, b)));
                return true;
            }
            case "ToString" when types.Length == 0:
            {
                ModelValue text = PopText(state, instruction);
                if (!Fails(_values.IsNull(text), "System.NullReferenceException", ref place)) return false;
                Push(state, text);
                return true;
            }
            case "ToCharArray" when types.Length == 0:
            {
                if (UnitsOf(PopText(state, instruction), ref place) is not { } units) return false;
                Make(units, callee.Signature.ReturnType, instruction, state);
                return true;
            }
            // With one character, these compare it by its number.
            case "StartsWith" or "EndsWith" when types is [var only] && only.Is(PrimitiveTypeCode.Char):
            {
                ModelValue letter = _values.Resize(PopNumber(state, instruction), 16, signed: false);
                if (UnitsOf(PopText(state, instruction), ref place) is not { } units) return false;
                ModelValue at = callee.Name == "StartsWith" ? _values.Literal(32, 0) : _values.Binary(ModelOperation.Subtract, _values.Length(units), _values.Literal(32, 1));
                Push(state, _values.FromBool(_values.And(_values.InRange(at, units), _values.Equal(_values.Element(units, at), letter))));
                return true;
            }
            case "Substring":
            {
                ModelValue? given = types.Length == 2 ? PopNumber(state, instruction) : null;
                ModelValue start = PopNumber(state, instruction);
                if (UnitsOf(PopText(state, instruction), ref place) is not { } units) return false;
                const string Outside = "System.ArgumentOutOfRangeException";
                // A number below zero is a large one here, as in .NET.
                if (!Fails(_values.Compare(ModelOperation.UnsignedLess, _values.Length(units), start), Outside, ref place)) return false;
                ModelValue rest = _values.Binary(ModelOperation.Subtract, _values.Length(units), start);
                if (given is not null && !Fails(_values.Compare(ModelOperation.UnsignedLess, rest, given), Outside, ref place)) return false;
                ModelValue many = given ?? rest;
                Push(state, _values.TextOf(_values.Copy(units, start, _values.NewArray(ModelType.Bits16, many), _values.Literal(32, 0), many)));
                return true;
            }
            case "Concat" when callee.IsStatic && types.All(IsString) && state.Stack.TakeLast(types.Length).Any(IsAnyText):
            {
                foreach (CilType _ in types)
                    if (OrNull(Pop(state, instruction)) is var part && !IsAnyText(part) && !IsCharacters(part)) throw Refuse("a text that is not known", instruction);
                Push(state, _opaque);
                return true;
            }
            case "Concat" when callee.IsStatic && types.Length == 1 && state.Stack[^1].Place is { } parts && _arraysOfParts.Contains(parts.Variable):
            {
                Push(state, Joined(Read(state, Pop(state, instruction), instruction), parts.Variable, instruction));
                return true;
            }
            case "Concat" when callee.IsStatic && types.All(IsString):
            {
                // A null among them adds nothing, and the result is never null.
                ModelValue all = _values.EmptyArray(ModelType.Bits16);
                foreach (ModelValue part in types.Select(_ => PopText(state, instruction)).Reverse().ToArray()) all = _values.Append(all, _values.Units(part));
                Push(state, _values.TextOf(all));
                return true;
            }
            case "op_Implicit" when callee.IsStatic && types is [var only] && IsString(only) && CodeTypes.ElementOfSpan(callee.Signature.ReturnType) is { } elem && elem.Is(PrimitiveTypeCode.Char):
            {
                MakeImmutableSpan(_values.Units(PopText(state, instruction)), callee.Signature.ReturnType, instruction, state);
                return true;
            }
            case "CopyTo" when !callee.IsStatic && types is [var dstType] && CodeTypes.ElementOfSpan(dstType) is { } dstElem && dstElem.Is(PrimitiveTypeCode.Char):
            {
                ModelValue destination = SpanOf(Pop(state, instruction), state, instruction);
                if (UnitsOf(PopText(state, instruction), ref place) is not { } units) return false;
                if (place is null) return true;
                ModelValue dstContent = Read(state, destination, instruction);
                ModelValue srcLen = _values.Length(units);
                if (!Fails(_values.Compare(ModelOperation.UnsignedLess, _values.Length(dstContent), srcLen), "System.ArgumentException", ref place)) return false;
                if (place is not null) Write(state, destination, _values.Copy(units, _values.Literal(32, 0), dstContent, _values.Literal(32, 0), srcLen), instruction);
                return true;
            }
            case "TryCopyTo" when !callee.IsStatic && types is [var dstType] && CodeTypes.ElementOfSpan(dstType) is { } dstElem && dstElem.Is(PrimitiveTypeCode.Char):
            {
                ModelValue destination = SpanOf(Pop(state, instruction), state, instruction);
                if (UnitsOf(PopText(state, instruction), ref place) is not { } units) return false;
                if (place is null) return true;
                ModelValue dstContent = Read(state, destination, instruction);
                ModelValue srcLen = _values.Length(units);
                ModelValue fits = _values.Not(_values.Compare(ModelOperation.UnsignedLess, _values.Length(dstContent), srcLen));
                ModelValue copied = _values.Copy(units, _values.Literal(32, 0), dstContent, _values.Literal(32, 0), srcLen);
                Write(state, destination, _values.Select(fits, copied, dstContent), instruction);
                Push(state, _values.FromBool(fits));
                return true;
            }
            default:
                // What has an object reads the memory behind it. What has none may ask nothing but what is above.
                return callee.IsStatic ? null : throw Refuse($"the method {callee.Display}", instruction);
        }
    }

    private void RequireOrdinal(CilMethod callee, ModelValue comparison, CilInstruction instruction)
    {
        if (!comparison.IsLiteral || comparison.Literal != Ordinal) throw Refuse($"the method {callee.Display} with another comparison than StringComparison.Ordinal", instruction);
    }

    /// <summary>A new text from an array or span of characters. Null when it is made in another way.</summary>
    private bool? NewText(CilMethod constructor, CilInstruction instruction, CodeState state)
    {
        if (constructor.TypeName != "System.String" || constructor.Assembly.Name != "System.Private.CoreLib") return null;
        if (constructor.Signature.ParameterTypes is [var spanType] && CodeTypes.ElementOfSpan(spanType) is { } spanElem && spanElem.Is(PrimitiveTypeCode.Char))
        {
            ModelValue span = SpanOf(Pop(state, instruction), state, instruction);
            Push(state, _values.TextOf(Read(state, span, instruction)));
            return true;
        }
        if (constructor.Signature.ParameterTypes is not [{ Kind: CilTypeKind.Array } only] || !only.Element!.Is(PrimitiveTypeCode.Char)) throw Refuse($"the method {constructor.Display}", instruction);
        ModelValue array = Pop(state, instruction);
        // Without an array it is the empty text.
        Push(state, array == _null ? _values.Characters("") : _values.TextOf(Read(state, array, instruction)));
        return true;
    }
}

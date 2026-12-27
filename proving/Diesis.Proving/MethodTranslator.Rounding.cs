// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <remarks>Rounding a <c>decimal</c> with a <c>MidpointRounding</c>. The Lean library says what each mode does, and which exception a number of places or a mode ends with that there is not.</remarks>
internal sealed partial class MethodTranslator
{
    /// <summary><c>Round(value, mode)</c> and <c>Round(value, places, mode)</c> of <c>Math</c> and <c>decimal</c>. Null when it is anything else.</summary>
    private bool? RoundWithMode(CilMethod callee, ModelType type, CilType[] types, CilInstruction instruction, CodeState state, ref StepPlace? place)
    {
        if (type != ModelType.Decimal || callee.Name != "Round" || types.Length is not (2 or 3) || types[^1].Text != "System.MidpointRounding") return null;
        if (types.Length == 3 && !types[1].Is(PrimitiveTypeCode.Int32)) return null;
        if (place is null) return false;
        RequireNothingCaught(OfCalculations, instruction);
        ModelValue mode = PopNumber(state, instruction);
        ModelValue places = types.Length == 3 ? PopNumber(state, instruction) : _values.Literal(32, 0);
        ModelValue number = Pop(state, instruction);
        if (number.Type != ModelType.Decimal || places.Type != ModelType.Bits32 || mode.Type != ModelType.Bits32) throw Refuse("a value of another type than its place", instruction);
        ModelValue given = _values.Variable(ModelType.Decimal, null);
        StepPlace rest = place.Below();
        place.Step = new CallStep(null, [number, places, mode], given, rest) { Function = RealFunction.Of(ModelType.Decimal, "roundWith") };
        place = rest;
        _instructionHasEffect = true;
        Push(state, given);
        return true;
    }
}

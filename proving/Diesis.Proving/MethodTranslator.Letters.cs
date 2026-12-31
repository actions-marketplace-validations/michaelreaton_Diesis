// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <remarks>
/// The methods of <c>char</c> that ask what kind of character one is look into a small table for the first 128 or 256, which is read like every other table. For the others they ask
/// <c>CharUnicodeInfo</c>, whose tables grow with Unicode from one version of .NET to the next. So the kind is an unknown function of the character here: the same one always gives the same. What white space
/// is has not changed since 2013, and the Lean library says it. <c>LetterTests</c> compares it with .NET for each character.
/// </remarks>
internal sealed partial class MethodTranslator
{
    /// <summary>A question to the tables of <c>CharUnicodeInfo</c>. Null when it is anything else.</summary>
    private bool? CallOfLetters(CilMethod callee, CilInstruction instruction, CodeState state)
    {
        if (callee is not { IsStatic: true, TypeName: "System.Globalization.CharUnicodeInfo" } || callee.Assembly.Name != "System.Private.CoreLib") return null;
        switch (callee.Name)
        {
            // Those who call it have asked whether there is such a character.
            case "GetUnicodeCategoryNoBoundsChecks" when callee.Signature.ParameterTypes is [var code] && code.Is(PrimitiveTypeCode.UInt32):
                Push(state, _values.Calculate(RealFunction.UnicodeCategory, _values.Resize(PopNumber(state, instruction), 32, signed: false)));
                return true;
            // char.IsWhiteSpace has a model of its own. Rune.IsWhiteSpace asks here.
            case "GetIsWhiteSpace" when callee.Signature.ParameterTypes is [var letter] && letter.Is(PrimitiveTypeCode.Char):
                Push(state, _values.FromBool(_values.Calculate(RealFunction.IsWhiteSpace, _values.Resize(PopNumber(state, instruction), 16, signed: false))));
                return true;
            default:
                return null;
        }
    }
}

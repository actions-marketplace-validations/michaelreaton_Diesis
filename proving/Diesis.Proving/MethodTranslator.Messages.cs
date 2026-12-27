// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>
/// Calls inside .NET that every check of an argument makes and that calculate nothing: the texts of its error messages, and what kind of type a generic method is used for.
/// </summary>
internal sealed partial class MethodTranslator
{
    /// <summary>
    /// The error texts of .NET itself, which it reads from its resource files. Each of its assemblies has a class of its own for them. Which text it is does not matter: the result can
    /// only become part of an exception's message, and every other use of it is refused. A class of the same name in another assembly is followed like any other code.
    /// </summary>
    private bool CallOfMessage(CilMethod callee, CilInstruction instruction, CodeState state)
    {
        if (callee is not { TypeName: "System.SR", IsStatic: true, Assembly.IsPartOfDotnet: true } || !callee.Signature.ReturnType.Is(PrimitiveTypeCode.String)) return false;
        for (int i = 0; i < callee.Signature.ParameterTypes.Length; i++) Pop(state, instruction);
        Push(state, _opaque);
        return true;
    }

    /// <summary>Whether a type is a reference or has one in it. The runtime answers that for each type when it compiles the method. For a struct the question stays refused.</summary>
    private bool CallOfReferenceQuestion(CilMethod callee, CodeState state)
    {
        if (callee is not { TypeName: "System.Runtime.CompilerServices.RuntimeHelpers", Name: "IsReferenceOrContainsReferences", TypeArguments: [var asked], Assembly.Name: "System.Private.CoreLib" }) return false;
        CilType type = CodeTypes.Underlying(asked);
        if (type.Kind == CilTypeKind.Array || type.Is(PrimitiveTypeCode.String) || type.Is(PrimitiveTypeCode.Object)) Push(state, _values.Literal(32, 1));
        else if (type.Kind == CilTypeKind.Primitive && type.Primitive is >= PrimitiveTypeCode.Boolean and <= PrimitiveTypeCode.Double or PrimitiveTypeCode.IntPtr or PrimitiveTypeCode.UIntPtr) Push(state, _values.Literal(32, 0));
        else return false;
        return true;
    }

    /// <summary>A text of which nothing is known on one way and a known one on the other are together a text of which nothing is known. Null for two values of one type, which are not this case.</summary>
    private ModelValue? OneOfTwoTexts(ModelValue a, ModelValue b)
    {
        if (a.Type == b.Type) return null;
        return (IsAnyText(a) || IsCharacters(a)) && (IsAnyText(b) || IsCharacters(b)) ? _opaque : throw Refuse("a text that is not known");
    }

    /// <summary>
    /// Whether a method does nothing but give back a text of which nothing is known. Such a method ends for every argument, throws nothing and changes nothing, so a call of it is only this
    /// text, and no step.
    /// </summary>
    private static bool GivesOnlyUnknownText(MethodModel model) => model is { Written.Count: 0, Root.Step: ReturnStep { Result.Type.Kind: ModelTypeKind.Opaque } };
}

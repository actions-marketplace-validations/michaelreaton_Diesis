// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>The hidden class that the compiler writes for lambdas without captured variables, and for the delegates that it keeps. Its name and its mark can be written by others, too, so only the code counts here.</summary>
internal static class LambdaClass
{
    /// <summary>Whether the first use of a class cannot fail: it has no static constructor, or one that makes the object of <see cref="ObjectIn"/> and does nothing more.</summary>
    public static bool CannotFail(CodeAssembly assembly, TypeDefinitionHandle type) => StaticConstructorsOf(assembly, type).Length == 0 ? IsPlain(assembly, type) : ObjectIn(assembly, type) is not null;

    /// <summary>
    /// .NET cannot load every class: a method of an interface can be missing, or a field can have a type that no field may have. The compiler writes one that is derived from <c>object</c>, has no
    /// interface, says nothing about where its fields lie, and has only static fields for delegates and for its own object.
    /// </summary>
    private static bool IsPlain(CodeAssembly assembly, TypeDefinitionHandle type)
    {
        TypeDefinition definition = assembly.Metadata.GetTypeDefinition(type);
        return CodeTypes.IsPlainClass(assembly, type) && (definition.Attributes & TypeAttributes.Interface) == 0 && (definition.Attributes & TypeAttributes.LayoutMask) == TypeAttributes.AutoLayout && definition.GetInterfaceImplementations().Count == 0
            && definition.GetFields().Select(assembly.Metadata.GetFieldDefinition).All(f => (f.Attributes & FieldAttributes.Static) != 0 && IsForAnObject(f.DecodeSignature(assembly.Types, CilContext.None)));

        static bool IsForAnObject(CilType content) => content.Modifier is null && (content.Kind == CilTypeKind.Generic ? content.Element : content) is { Kind: CilTypeKind.Named, IsValueType: false };
    }

    /// <summary>The <c>static readonly</c> field with the only object that a class makes of itself, before anybody can read it: <c>public static readonly C Only = new C();</c>, and a C needs nothing. Null when there is none.</summary>
    public static FieldDefinitionHandle? ObjectIn(CodeAssembly assembly, TypeDefinitionHandle type)
    {
        if (StaticConstructorsOf(assembly, type) is not [{ IsStaticConstructor: true, Address: not 0 } constructor] || !IsPlain(assembly, type)) return null;
        // .NET makes no object of an abstract class.
        if ((assembly.Metadata.GetTypeDefinition(type).Attributes & TypeAttributes.Abstract) != 0) return null;
        if (constructor.CodeToFollow() is not [{ Operation: ILOpCode.Newobj } made, { Operation: ILOpCode.Stsfld } kept, { Operation: ILOpCode.Ret }]) return null;
        // That of `C<int>` could put its object into the field of any other `C<T>`.
        if (!CodeTypes.IsOfItself(assembly, CilStack.TokenOf(made), type) || !CodeTypes.IsOfItself(assembly, CilStack.TokenOf(kept), type)) return null;
        (CodeAssembly owner, FieldDefinitionHandle field) = CodeTypes.FieldOf(assembly, CilStack.TokenOf(kept));
        FieldDefinition definition = owner.Metadata.GetFieldDefinition(field);
        if (owner != assembly || definition.GetDeclaringType() != type || (definition.Attributes & (FieldAttributes.InitOnly | FieldAttributes.Static)) != (FieldAttributes.InitOnly | FieldAttributes.Static) || !assembly.FieldsWrittenOnce.Contains(field)) return null;
        // C# has a field of the class itself there. In one of another type the object would not be what the code takes it for.
        if (!CodeTypes.IsOfItself(definition.DecodeSignature(assembly.Types, CilContext.None), assembly, type)) return null;
        CilMethod maker = CilMethod.Resolve(assembly, CilStack.TokenOf(made), constructor.Context);
        return maker.Assembly == assembly && maker.DeclaringType == type && maker is { IsConstructor: true, IsStatic: false, Address: not 0, Signature: { GenericParameterCount: 0, ParameterTypes.Length: 0, ReturnType: var gives } } && gives.Is(PrimitiveTypeCode.Void)
            && maker.CodeToFollow() is [{ Operation: ILOpCode.Ldarg_0 }, { Operation: ILOpCode.Call } above, { Operation: ILOpCode.Ret }]
            && CilMethod.Resolve(assembly, CilStack.TokenOf(above), maker.Context) is { TypeName: "System.Object", IsConstructor: true, Assembly.Name: "System.Private.CoreLib" } ? field : null;
    }

    private static CilMethod[] StaticConstructorsOf(CodeAssembly assembly, TypeDefinitionHandle type) => [.. CilMethod.OfType(assembly, type).Where(static m => m.Name == ".cctor")];
}

// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Collections.Generic;
using System.Collections.Immutable;
using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

internal enum CilTypeKind
{
    /// <summary>One of the types that have a code of their own: numbers, <c>bool</c>, <c>char</c>, <c>string</c>, <c>object</c>, <c>void</c>.</summary>
    Primitive,

    /// <summary>A class, struct, interface, delegate or enum, by name.</summary>
    Named,

    /// <summary>An array with one dimension that begins at 0.</summary>
    Array,

    /// <summary>A generic type with its arguments.</summary>
    Generic,

    /// <summary>Anything else: a reference, a pointer, a type parameter, an array with several dimensions, a function pointer.</summary>
    Other,
}

/// <summary>A type as a signature names it.</summary>
/// <param name="Kind">What it is.</param>
/// <param name="Text">How it is written, for messages and for comparing signatures.</param>
internal sealed record CilType(CilTypeKind Kind, string Text)
{
    public PrimitiveTypeCode Primitive { get; init; }

    /// <summary>For a named type, where it is defined or referred to.</summary>
    public EntityHandle Handle { get; init; }

    /// <summary>For a named type, the assembly whose metadata <see cref="Handle"/> belongs to.</summary>
    public CodeAssembly? Assembly { get; init; }

    /// <summary>Whether a signature says that it is a struct or an enum.</summary>
    public bool IsValueType { get; init; }

    /// <summary>For an array the type of its elements, for a reference that of the place, and for a generic type its declaration.</summary>
    public CilType? Element { get; init; }

    /// <summary>Whether a variable of the type has a reference to an array or an object, or is a span, which stands for its array. Only the type in a signature says so, and not one that an instruction names.</summary>
    public bool IsReference => Kind switch
    {
        CilTypeKind.Array => true,
        CilTypeKind.Named => !IsValueType,
        CilTypeKind.Generic => !Element!.IsValueType || CodeTypes.ElementOfSpan(this) is not null || CodeTypes.ElementOfMemory(this) is not null,
        _ => false,
    };

    /// <summary>Whether it is a reference to a place where a value of the type <see cref="Element"/> is, as <c>ref</c>, <c>out</c> and <c>in</c> give.</summary>
    public bool IsPlace { get; init; }

    public ImmutableArray<CilType> Arguments { get; init; } = [];

    /// <summary>The type that a signature marks this one with, as for <c>in</c>, and whether a caller has to know the mark.</summary>
    public (CilType Type, bool IsRequired)? Modifier { get; init; }

    public bool Is(PrimitiveTypeCode code) => Kind == CilTypeKind.Primitive && Primitive == code;

    public bool SameAs(CilType other) => Text == other.Text;
}

/// <summary>What stands for the type parameters of a generic type and of a generic method in it.</summary>
internal sealed record CilContext(IReadOnlyList<CilType> OfType, IReadOnlyList<CilType> OfMethod)
{
    /// <summary>For code outside of anything generic. The type parameters stay as they are.</summary>
    public static readonly CilContext None = new([], []);

    public static string TextOf(IReadOnlyList<CilType> types) => string.Join(", ", types.Select(static t => t.Text));
}

/// <summary>Reads the types in signatures.</summary>
internal sealed class CilTypeReader(CodeAssembly assembly) : ISignatureTypeProvider<CilType, CilContext>
{
    public CilType GetPrimitiveType(PrimitiveTypeCode typeCode)
        => new(CilTypeKind.Primitive, typeCode switch
        {
            PrimitiveTypeCode.Void => "void",
            PrimitiveTypeCode.Boolean => "bool",
            PrimitiveTypeCode.Char => "char",
            PrimitiveTypeCode.SByte => "sbyte",
            PrimitiveTypeCode.Byte => "byte",
            PrimitiveTypeCode.Int16 => "short",
            PrimitiveTypeCode.UInt16 => "ushort",
            PrimitiveTypeCode.Int32 => "int",
            PrimitiveTypeCode.UInt32 => "uint",
            PrimitiveTypeCode.Int64 => "long",
            PrimitiveTypeCode.UInt64 => "ulong",
            PrimitiveTypeCode.IntPtr => "nint",
            PrimitiveTypeCode.UIntPtr => "nuint",
            PrimitiveTypeCode.Single => "float",
            PrimitiveTypeCode.Double => "double",
            PrimitiveTypeCode.String => "string",
            PrimitiveTypeCode.Object => "object",
            _ => typeCode.ToString(),
        })
        { Primitive = typeCode };

    public CilType GetTypeFromDefinition(MetadataReader reader, TypeDefinitionHandle handle, byte rawTypeKind)
        => Named(handle, assembly.NameOf(handle), rawTypeKind);

    public CilType GetTypeFromReference(MetadataReader reader, TypeReferenceHandle handle, byte rawTypeKind)
        => Named(handle, assembly.NameOf(handle), rawTypeKind);

    private CilType Named(EntityHandle handle, string name, byte rawTypeKind)
        => new(CilTypeKind.Named, name) { Handle = handle, Assembly = assembly, IsValueType = rawTypeKind == (byte)SignatureTypeKind.ValueType };

    public CilType GetTypeFromSpecification(MetadataReader reader, CilContext genericContext, TypeSpecificationHandle handle, byte rawTypeKind)
        => reader.GetTypeSpecification(handle).DecodeSignature(this, genericContext);

    public CilType GetSZArrayType(CilType elementType) => new(CilTypeKind.Array, elementType.Text + "[]") { Element = elementType };

    public CilType GetGenericInstantiation(CilType genericType, ImmutableArray<CilType> typeArguments)
        => new(CilTypeKind.Generic, CodeTypes.TextOf(genericType.Text, typeArguments))
        {
            Element = genericType,
            Arguments = typeArguments,
        };

    public CilType GetArrayType(CilType elementType, ArrayShape shape) => Other($"{elementType.Text}[{new string(',', shape.Rank - 1)}]", elementType);

    public CilType GetByReferenceType(CilType elementType) => Other(elementType.Text + "&", elementType) with { IsPlace = true };

    public CilType GetPointerType(CilType elementType) => Other(elementType.Text + "*", elementType);

    public CilType GetPinnedType(CilType elementType) => Other("pinned " + elementType.Text, elementType);

    /// <summary>The text of every type of a function pointer.</summary>
    public const string FunctionPointer = "function pointer";

    public CilType GetFunctionPointerType(MethodSignature<CilType> signature) => Other(FunctionPointer, null);

    public CilType GetGenericMethodParameter(CilContext genericContext, int index)
        => index < genericContext.OfMethod.Count ? genericContext.OfMethod[index] : Other($"!!{index}", null);

    public CilType GetGenericTypeParameter(CilContext genericContext, int index)
        => index < genericContext.OfType.Count ? genericContext.OfType[index] : Other($"!{index}", null);

    // A modifier such as `in` or `volatile` changes what a caller may do. It is not dropped in silence.
    public CilType GetModifiedType(CilType modifier, CilType unmodifiedType, bool isRequired)
    {
        CilType modified = Other($"{unmodifiedType.Text} modified by {modifier.Text}", unmodifiedType) with { Modifier = (modifier, isRequired) };
        // The mark of `init`, which says who may call.
        if (unmodifiedType.Is(PrimitiveTypeCode.Void)) return unmodifiedType with { Text = modified.Text, Modifier = modified.Modifier };
        // The mark of `in`, which forbids to write there. That can only be less than what a model allows for.
        return unmodifiedType.IsPlace && modifier.Text == "System.Runtime.InteropServices.InAttribute" ? modified with { Element = unmodifiedType.Element, IsPlace = true } : modified;
    }

    private static CilType Other(string text, CilType? element) => new(CilTypeKind.Other, text) { Element = element };
}

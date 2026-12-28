// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>
/// Whether two methods have the same types, as the runtime asks when it looks for the method that takes a place. It asks once for each class as the class is written (ECMA-335, II.10.3 and II.12.2), with
/// the type parameters of that class still open. So <c>F(T)</c> and <c>F(int)</c> are two methods, also in a <c>Box&lt;int&gt;</c>, where nobody can tell them apart afterwards.
/// </summary>
internal static class DeclaredSignature
{
    /// <summary>Both signatures have to be read with the type parameters of one and the same class open.</summary>
    /// <exception cref="NotModeledException">It cannot be told.</exception>
    public static bool IsSame(MethodSignature<CilType> a, MethodSignature<CilType> b)
        => a.Header == b.Header && a.GenericParameterCount == b.GenericParameterCount && a.ParameterTypes.Length == b.ParameterTypes.Length
            && IsSame(a.ReturnType, b.ReturnType) && a.ParameterTypes.Zip(b.ParameterTypes).All(static p => IsSame(p.First, p.Second));

    private static bool IsSame(CilType a, CilType b)
    {
        if (!a.SameAs(b)) return false;
        // The text of such a type does not say what the function takes and gives.
        if (a.Text.Contains(CilTypeReader.FunctionPointer, System.StringComparison.Ordinal)) throw new NotModeledException("a method that is found by the type of a function pointer");
        if (a.Modifier is { } one && b.Modifier is { } other && (one.IsRequired != other.IsRequired || !IsSame(one.Type, other.Type))) return false;
        // Two assemblies can each have a type of this name.
        if (a.Kind == CilTypeKind.Named && b.Kind == CilTypeKind.Named && (a.Assembly != b.Assembly || a.Handle != b.Handle) && a.Assembly!.Resolve(a.Handle) != b.Assembly!.Resolve(b.Handle)) return false;
        return (a.Element is null || b.Element is null || IsSame(a.Element, b.Element)) && a.Arguments.Zip(b.Arguments).All(static p => IsSame(p.First, p.Second));
    }
}

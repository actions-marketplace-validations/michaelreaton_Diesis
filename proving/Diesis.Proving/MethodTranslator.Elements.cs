// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;

namespace Diesis.Proving;

/// <summary>
/// What .NET asks of the elements of an array, and what the type in the code does not tell. An array of a class can be one of a derived class: whoever writes an object of the class into it, or makes a
/// reference or a span of it, gets an ArrayTypeMismatchException. And what .NET fills with zeros has null for each object, while the model of an array has an object in each place.
/// </summary>
internal sealed partial class MethodTranslator
{
    /// <summary>The variables with an array that was made here with exactly the type that the code gives it.</summary>
    private readonly HashSet<int> _ofExactType = [];

    /// <summary>Whether an array of this type can be one whose elements are of another type. Of a struct, of a text and of a class from which none is derived, there is only one.</summary>
    private static bool MayBeOfDerived(ModelType element)
    {
        while (element.IsOptional) element = element.Element!;
        // An array of arrays can be one of arrays of a derived class.
        if (element.Kind == ModelTypeKind.Array) return MayBeOfDerived(element.Element!);
        return element.Record is { IsObject: true } record && (record.IsInterface || record.Definition is not { } home || !home.Assembly.IsLast(home.Type));
    }

    /// <summary>Asks for an array into which an object of the class of its elements can be written.</summary>
    /// <param name="array">Where the array is.</param>
    /// <param name="content">The array.</param>
    /// <param name="instruction">What writes into it.</param>
    private void RequireExactArray(ModelValue array, ModelValue content, CilInstruction instruction)
    {
        if (MayBeOfDerived(content.Type.Element!) && !(array.Place is { Path.IsEmpty: true } place && _ofExactType.Contains(place.Variable)))
            throw Refuse("a write into an array that may be one of a derived class", instruction);
    }

    /// <summary>What .NET puts into each element that it clears.</summary>
    private ModelValue Cleared(ModelType element, CilInstruction instruction)
        => element.BeginsWithNull ? throw Refuse("an array of objects that is cleared", instruction) : _values.Zero(element);

    /// <summary>Notes that the array on the stack was made with exactly the type that the code gives it.</summary>
    private void NoteExactType(CodeState state)
    {
        if (state.Stack[^1].Place is { Path.IsEmpty: true } place) _ofExactType.Add(place.Variable);
    }

    /// <summary>
    /// Behind a null of <c>T?</c> .NET has a struct of zeros, with null for each object in it, and <c>GetValueOrDefault()</c> gives that. A model has some struct there, in which no object is null. So the code
    /// has to have asked whether there is one, as it does for <c>a ?? b</c>, <c>a?.Field</c> and <c>a is { } b</c>.
    /// </summary>
    private void RequireAskedWhetherThere(CilMethod callee, ModelValue nullable, CodeState state, StepPlace? place, CilInstruction instruction)
    {
        if (callee is not { Name: "GetValueOrDefault", Assembly.Name: "System.Private.CoreLib", IsStatic: false } || !callee.TypeName.StartsWith("System.Nullable<", StringComparison.Ordinal)) return;
        ModelValue there = nullable.Place is null ? nullable : Read(state, nullable, instruction);
        if (there.Type.Parts is not [_, var value] || !HasNullInZeros(value)) return;
        ModelValue isThere = _values.Part(there, 0);
        if ((place is null ? isThere : Known(isThere, place)) != _values.True) throw Refuse("the value of a struct that may be null", instruction);

        // The zeros of a Memory are an empty one.
        static bool HasNullInZeros(ModelField field)
            => (field.Code is null || CodeTypes.ElementOfMemory(field.Code) is null) && (field.Type.CanBeNull || field.Type.Parts.Any(HasNullInZeros));
    }
}

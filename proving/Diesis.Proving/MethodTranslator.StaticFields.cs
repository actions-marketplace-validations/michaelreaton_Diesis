// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

namespace Diesis.Proving;

/// <remarks>
/// A <c>static readonly</c> field has a value that is known, see <see cref="StaticFields"/>. A number, a struct or a text stands in the model as if it stood in the code. An array gets a
/// definition of its own, so that a table is there once. Nothing may write to it, and nothing may hand it to anybody who could.
/// </remarks>
internal sealed partial class MethodTranslator
{
    /// <summary>For each static field with an array or object that this method reads, the variable for it. Two instructions that read one field find one array.</summary>
    private readonly Dictionary<(CodeAssembly Assembly, FieldDefinitionHandle Field), int> _staticFields = [];

    /// <summary>For what stands on the stack for bytes of the file, the field that has them.</summary>
    private readonly Dictionary<ModelValue, FieldDefinitionHandle> _data = [];

    private void RequireNoEffect(TypeDefinitionHandle type)
    {
        try
        {
            _assembly.Library.StaticFields.RequireNoEffect(_assembly, type, _models);
        }
        catch (NotModeledException)
        {
            throw Refuse("a type with a static constructor");
        }
    }

    private void ReadStatic(CilInstruction instruction, CodeState state)
    {
        try
        {
            (CodeAssembly home, FieldDefinitionHandle field) = CodeTypes.FieldOf(_assembly, Token(instruction));
            FieldDefinition definition = home.Metadata.GetFieldDefinition(field);
            bool isPlace = instruction.Operation == ILOpCode.Ldsflda;
            // The runtime writes this one itself.
            if (!isPlace && home.Name == "System.Private.CoreLib" && home.NameOf(definition.GetDeclaringType()) == "System.String" && home.Metadata.GetString(definition.Name) == "Empty")
            {
                Push(state, _values.Text(ModelType.Opaque, ""));
                return;
            }
            (ModelValue known, CilMethod? initializer) = home.Library.StaticFields.ValueOf(home, field, _method, _models);
            CilType type = definition.DecodeSignature(home.Types, CilContext.None);
            if (isPlace)
            {
                if (type.IsReference || known.Type.CanBeNull) throw Refuse("a reference to a reference", instruction);
                _readOnly.Add(MadeAt(instruction, state));
                Make(Known(known), type, instruction, state);
                return;
            }
            if (!known.Type.CanBeNull)
            {
                Push(state, IsAnyText(Known(known)) ? Known(known) : Widen(Known(known), type, instruction));
                return;
            }
            if (known.Type.HasReferences || initializer is null || (known.Type.Kind != ModelTypeKind.Array && known.Type.Record is not { IsFixed: true })) throw Refuse("a static field for an object that can change", instruction);
            if (!_staticFields.TryGetValue((home, field), out int variable))
            {
                _staticFields.Add((home, field), variable = _parameters.Count + _localTypes.Length + _madeAt[instruction.Offset]);
                _madeTypes[variable] = type;
                _givenAway.Add(variable);
            }
            state.Variable(variable) = known.Type.Kind == ModelTypeKind.Array ? _values.Constant(initializer, known) : Known(known);
            Push(state, _values.Address(new ModelPlace(variable, [])));
        }
        catch (NotModeledException problem)
        {
            throw Refuse(problem.Construct, instruction);
        }
    }

    /// <summary>A value of <see cref="StaticFields"/> as one of this model.</summary>
    private ModelValue Known(ModelValue value)
        => StaticFields.Calculated(_values, value, [.. value.Arguments.Select(Known)]) ?? throw new InvalidOperationException("A static field has a value that is not known.");

    // ---- arrays that begin with bytes of the file -----------------------------------------

    private void ReadData(CilInstruction instruction, CodeState state)
    {
        if (Token(instruction) is not { Kind: HandleKind.FieldDefinition } token || (_assembly.Metadata.GetFieldDefinition((FieldDefinitionHandle)token).Attributes & FieldAttributes.HasFieldRVA) == 0) throw Refuse("the instruction ldtoken", instruction);
        ModelValue data = _values.Variable(ModelType.Opaque, null);
        _data.Add(data, (FieldDefinitionHandle)token);
        Push(state, data);
    }

    private void InitializeArray(CilInstruction instruction, CodeState state)
    {
        ModelValue data = Pop(state, instruction);
        ModelValue array = Pop(state, instruction);
        ModelValue content = Read(state, array, instruction);
        if (!_data.TryGetValue(data, out FieldDefinitionHandle field) || content is not { Operation: ModelOperation.NewArray, Arguments: [{ IsLiteral: true } length, _] } || length.Literal > StaticFields.MostElements)
            throw Refuse("an array with a long text of numbers", instruction);
        CilType type = CodeTypes.Underlying(TypeAt(array, instruction).Element!);
        int size = content.Type.Element! == ModelType.Bool ? 1 : content.Type.Element == ModelType.Double ? 8 : type.Kind == CilTypeKind.Primitive && content.Type.Element!.IsBits ? content.Type.Element.Width / 8 : throw Refuse("an array with bytes of the file", instruction);
        ImmutableArray<byte> bytes = _assembly.DataAt(_assembly.Metadata.GetFieldDefinition(field).GetRelativeVirtualAddress(), (int)length.Literal * size);
        if (bytes.Length < (int)length.Literal * size) throw Refuse("code that cannot be read", instruction);
        var elements = new ModelValue[(int)length.Literal];
        for (int i = 0; i < elements.Length; i++)
        {
            ulong number = 0;
            for (int k = size - 1; k >= 0; k--) number = number << 8 | bytes[i * size + k];
            elements[i] = content.Type.Element == ModelType.Double ? _values.Real(ModelType.Double, number)
                : content.Type.Element == ModelType.Bool ? number <= 1 ? _values.Bool(number == 1) : throw Refuse("code that cannot be read", instruction) : _values.Literal(size * 8, number);
        }
        Write(state, array, _values.Elements(content.Type.Element!, elements), instruction);
    }
}

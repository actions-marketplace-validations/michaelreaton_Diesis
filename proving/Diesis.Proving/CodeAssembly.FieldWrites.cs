// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Buffers;
using System.Buffers.Binary;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

namespace Diesis.Proving;

/// <summary>Who may write to a <c>readonly</c> field. The question comes for a few fields of a large program, so the code is not taken apart for it: its bytes say where the name of a field may stand.</summary>
internal sealed partial class CodeAssembly
{
    /// <summary><c>ldflda</c>, <c>stfld</c>, <c>ldsflda</c> and <c>stsfld</c>, each a single byte with the name of a field behind it.</summary>
    private static readonly SearchValues<byte> Writes = SearchValues.Create([(byte)ILOpCode.Ldflda, (byte)ILOpCode.Stfld, (byte)ILOpCode.Ldsflda, (byte)ILOpCode.Stsfld]);

    /// <summary>What the code here calls the fields of other assemblies and of generic types, by the name of the field.</summary>
    public ILookup<string, MemberReferenceHandle> FieldsNamed => field ??= Metadata.MemberReferences.Where(r => Metadata.GetMemberReference(r).GetKind() == MemberReferenceKind.Field)
        .ToLookup(r => Metadata.GetString(Metadata.GetMemberReference(r).Name));

    /// <summary>
    /// For each <c>readonly</c> field of this assembly, and for each name in <see cref="FieldsNamed"/>, the methods that may write to it or make a reference to it. It can be too many: the same bytes can be a number in the code.
    /// </summary>
    public ILookup<EntityHandle, MethodDefinitionHandle> WritersOfFields => field ??= FindWritersOfFields().Distinct().ToLookup(static w => w.Field, static w => w.Method);

    /// <summary>For the structs of which it was asked so far: whether every method that .NET could call only reads the struct.</summary>
    public Dictionary<TypeDefinitionHandle, bool> StructsThatStay { get; } = [];

    private List<(EntityHandle Field, MethodDefinitionHandle Method)> FindWritersOfFields()
    {
        HashSet<int> asked = [.. Metadata.FieldDefinitions.Where(f => (Metadata.GetFieldDefinition(f).Attributes & FieldAttributes.InitOnly) != 0).Select(static f => MetadataTokens.GetToken(f)),
            .. FieldsNamed.SelectMany(static f => f).Select(static r => MetadataTokens.GetToken(r))];
        var found = new List<(EntityHandle, MethodDefinitionHandle)>();
        foreach (MethodDefinitionHandle handle in Metadata.MethodDefinitions)
        {
            int address = Metadata.GetMethodDefinition(handle).RelativeVirtualAddress;
            if (address == 0) continue;
            ReadOnlySpan<byte> code = CodeAt(address);
            for (int next; (next = code.IndexOfAny(Writes)) >= 0 && next + sizeof(int) < code.Length; code = code[(next + 1)..])
            {
                int token = BinaryPrimitives.ReadInt32LittleEndian(code[(next + 1)..]);
                if (asked.Contains(token)) found.Add((MetadataTokens.EntityHandle(token), handle));
            }
        }
        return found;
    }

    private ReadOnlySpan<byte> CodeAt(int address)
    {
        try
        {
            return BodyAt(address).GetILContent().AsSpan();
        }
        catch (BadImageFormatException)
        {
            // .NET does not run a method whose code has no beginning or end.
            return [];
        }
    }
}

// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Collections.Generic;
using System.Reflection;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>
/// A <c>readonly</c> field changes only while a constructor runs, or so C# says. But <c>in field</c> gives a reference to it, <c>new ReadOnlySpan&lt;int&gt;(in field)</c> a span over it, and
/// <c>MemoryMarshal.GetReference</c> makes of the span a reference through which anybody can write. .NET also lets a struct in such a span compare itself where it stands.
/// </summary>
internal sealed partial class StaticFields
{
    /// <summary>The <c>readonly</c> fields of an assembly of which a method hands on a reference to somewhere where it could be written through.</summary>
    /// <param name="home">The assembly.</param>
    public static HashSet<FieldDefinitionHandle> ReadOnlyFieldsHandedOnIn(CodeAssembly home)
    {
        MetadataReader metadata = home.Metadata;
        var found = new HashSet<FieldDefinitionHandle>();
        foreach (MethodDefinitionHandle handle in metadata.MethodDefinitions)
        {
            MethodDefinition method = metadata.GetMethodDefinition(handle);
            if (method.RelativeVirtualAddress == 0) continue;
            List<CilInstruction> code = CilCode.Read(home.BodyAt(method.RelativeVirtualAddress).GetILReader(), "");
            for (int i = 0; i < code.Count; i++)
                if (code[i].Operation is ILOpCode.Ldflda or ILOpCode.Ldsflda && FieldAt(code[i]) is { } field && !found.Contains(field) && !IsMadeHere(method, code, i, field) && !new ArrayUses(home, null, isDeep: false).IsOnlyRead(handle, code, i, 0, Lead.Place))
                    found.Add(field);
        }
        return found;

        FieldDefinitionHandle? FieldAt(CilInstruction instruction)
        {
            try
            {
                (CodeAssembly owner, FieldDefinitionHandle field) = CodeTypes.FieldOf(home, CilStack.TokenOf(instruction));
                return owner == home && (metadata.GetFieldDefinition(field).Attributes & FieldAttributes.InitOnly) != 0 ? field : null;
            }
            catch (NotModeledException)
            {
                // It belongs to another assembly, which is not there.
                return null;
            }
        }

        // A constructor may write to its own fields in every way, and the reference is gone when it ends.
        bool IsMadeHere(MethodDefinition method, List<CilInstruction> code, int at, FieldDefinitionHandle field)
            => method.GetDeclaringType() == metadata.GetFieldDefinition(field).GetDeclaringType()
                && metadata.GetString(method.Name) == (code[at].Operation == ILOpCode.Ldsflda ? ".cctor" : ".ctor") && (code[at].Operation == ILOpCode.Ldsflda || (at > 0 && CilStack.ArgumentOf(code[at - 1]) == 0));
    }
}

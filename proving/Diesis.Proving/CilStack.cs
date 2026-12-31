// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

namespace Diesis.Proving;

/// <summary>How many values each instruction takes from the evaluation stack and puts there.</summary>
internal static class CilStack
{
    public static (int Takes, int Puts) Of(CodeAssembly from, CilInstruction instruction)
    {
        switch (instruction.Operation)
        {
            case ILOpCode.Call or ILOpCode.Callvirt or ILOpCode.Newobj:
            {
                bool isNew = instruction.Operation == ILOpCode.Newobj;
                (int parameters, bool hasThis, bool gives) = SignatureOf(from.Metadata, TokenOf(instruction));
                return (parameters + (hasThis && !isNew ? 1 : 0), isNew || gives ? 1 : 0);
            }
            case ILOpCode.Nop or ILOpCode.Break or ILOpCode.Br or ILOpCode.Br_s or ILOpCode.Leave or ILOpCode.Leave_s or ILOpCode.Endfinally or ILOpCode.Rethrow or ILOpCode.Jmp
                or ILOpCode.Constrained or ILOpCode.Readonly or ILOpCode.Tail or ILOpCode.Unaligned or ILOpCode.Volatile:
                return (0, 0);
            case ILOpCode.Dup:
                return (1, 2);
            case (>= ILOpCode.Ldarg_0 and <= ILOpCode.Ldloc_3) or ILOpCode.Ldarg_s or ILOpCode.Ldarga_s or ILOpCode.Ldloc_s or ILOpCode.Ldloca_s or ILOpCode.Ldarg or ILOpCode.Ldarga or ILOpCode.Ldloc or ILOpCode.Ldloca
                or (>= ILOpCode.Ldnull and <= ILOpCode.Ldc_r8) or ILOpCode.Ldstr or ILOpCode.Ldsfld or ILOpCode.Ldsflda or ILOpCode.Ldtoken or ILOpCode.Ldftn or ILOpCode.Sizeof or ILOpCode.Arglist:
                return (0, 1);
            case (>= ILOpCode.Stloc_0 and <= ILOpCode.Stloc_3) or ILOpCode.Stloc_s or ILOpCode.Stloc or ILOpCode.Starg or ILOpCode.Starg_s or ILOpCode.Pop or ILOpCode.Stsfld or ILOpCode.Brtrue or ILOpCode.Brtrue_s
                or ILOpCode.Brfalse or ILOpCode.Brfalse_s or ILOpCode.Switch or ILOpCode.Initobj or ILOpCode.Throw or ILOpCode.Endfilter:
                return (1, 0);
            case (>= ILOpCode.Beq_s and <= ILOpCode.Blt_un_s) or (>= ILOpCode.Beq and <= ILOpCode.Blt_un) or (>= ILOpCode.Stind_ref and <= ILOpCode.Stind_r8) or ILOpCode.Stind_i or ILOpCode.Stobj or ILOpCode.Stfld or ILOpCode.Cpobj:
                return (2, 0);
            case (>= ILOpCode.Add and <= ILOpCode.Shr_un) or (>= ILOpCode.Add_ovf and <= ILOpCode.Sub_ovf_un) or ILOpCode.Ceq or ILOpCode.Cgt or ILOpCode.Cgt_un or ILOpCode.Clt or ILOpCode.Clt_un
                or (>= ILOpCode.Ldelema and <= ILOpCode.Ldelem_ref) or ILOpCode.Ldelem:
                return (2, 1);
            case (>= ILOpCode.Stelem_i and <= ILOpCode.Stelem_ref) or ILOpCode.Stelem or ILOpCode.Cpblk or ILOpCode.Initblk:
                return (3, 0);
            case ILOpCode.Calli or ILOpCode.Ret:
                // What these take depends on more than the instruction, and nobody asks.
                return (int.MaxValue, 0);
            default:
                return (1, 1);
        }
    }

    /// <summary>Whether an instruction can follow <c>constrained.</c>. .NET runs no code where another one does, but for a few prefixes that no compiler writes there: those are refused, too.</summary>
    public static bool TakesType(ILOpCode operation) => operation is ILOpCode.Call or ILOpCode.Callvirt or ILOpCode.Ldftn or ILOpCode.Tail;

    public const string NothingTakesType = "a type for an instruction that takes none";

    /// <summary>What <c>constrained.</c> says to a call. Another prefix can stand between them.</summary>
    /// <param name="code">The instructions.</param>
    /// <param name="at">Which one is the call.</param>
    public static CilInstruction? TypeBefore(IReadOnlyList<CilInstruction> code, int at)
    {
        while (--at >= 0 && code[at].Operation is ILOpCode.Constrained or ILOpCode.Readonly or ILOpCode.Tail or ILOpCode.Unaligned or ILOpCode.Volatile)
            if (code[at].Operation == ILOpCode.Constrained) return code[at];
        return null;
    }

    /// <summary>What an instruction names.</summary>
    /// <exception cref="BadImageFormatException">It names nothing that there could be.</exception>
    public static EntityHandle TokenOf(CilInstruction instruction)
    {
        try
        {
            return MetadataTokens.EntityHandle((int)instruction.Operand);
        }
        catch (ArgumentException problem)
        {
            throw new BadImageFormatException("An instruction names nothing.", problem);
        }
    }

    /// <summary>Whether an instruction has a token for a type, a method or a field.</summary>
    public static bool NamesSomething(ILOpCode operation)
        => operation is ILOpCode.Jmp or ILOpCode.Call or ILOpCode.Callvirt or ILOpCode.Newobj or ILOpCode.Cpobj or ILOpCode.Ldobj or ILOpCode.Castclass or ILOpCode.Isinst or ILOpCode.Unbox or ILOpCode.Unbox_any
            or ILOpCode.Ldfld or ILOpCode.Ldflda or ILOpCode.Stfld or ILOpCode.Ldsfld or ILOpCode.Ldsflda or ILOpCode.Stsfld or ILOpCode.Stobj or ILOpCode.Box or ILOpCode.Newarr or ILOpCode.Ldelema or ILOpCode.Ldelem
            or ILOpCode.Stelem or ILOpCode.Refanyval or ILOpCode.Mkrefany or ILOpCode.Ldtoken or ILOpCode.Ldftn or ILOpCode.Ldvirtftn or ILOpCode.Initobj or ILOpCode.Constrained or ILOpCode.Sizeof;

    /// <summary>For each instruction, how many values there are on the stack before it.</summary>
    public static int[] DepthsBefore(CodeAssembly from, List<CilInstruction> code)
    {
        var depths = new int[code.Count];
        var at = new Dictionary<int, int>();
        int depth = 0;
        for (int i = 0; i < code.Count; i++)
        {
            // Behind a jump the stack is as another jump has brought it here.
            if (i > 0 && !code[i - 1].FallsThrough) depth = at.GetValueOrDefault(code[i].Offset);
            depths[i] = depth;
            if (code[i].Operation is ILOpCode.Calli or ILOpCode.Ret) continue;
            (int takes, int puts) = Of(from, code[i]);
            depth += puts - takes;
            foreach (int target in code[i].IsBranch ? [(int)code[i].Operand] : code[i].Targets) at[target] = depth;
        }
        return depths;
    }

    /// <summary>The local variable that an instruction names.</summary>
    public static int? LocalOf(CilInstruction instruction) => instruction.Operation switch
    {
        >= ILOpCode.Ldloc_0 and <= ILOpCode.Ldloc_3 => instruction.Operation - ILOpCode.Ldloc_0,
        >= ILOpCode.Stloc_0 and <= ILOpCode.Stloc_3 => instruction.Operation - ILOpCode.Stloc_0,
        ILOpCode.Ldloc_s or ILOpCode.Ldloca_s or ILOpCode.Stloc_s or ILOpCode.Ldloc or ILOpCode.Ldloca or ILOpCode.Stloc => (int)instruction.Operand,
        _ => null,
    };

    /// <summary>The argument that an instruction names.</summary>
    public static int? ArgumentOf(CilInstruction instruction) => instruction.Operation switch
    {
        >= ILOpCode.Ldarg_0 and <= ILOpCode.Ldarg_3 => instruction.Operation - ILOpCode.Ldarg_0,
        ILOpCode.Ldarg_s or ILOpCode.Ldarga_s or ILOpCode.Starg_s or ILOpCode.Ldarg or ILOpCode.Ldarga or ILOpCode.Starg => (int)instruction.Operand,
        _ => null,
    };

    public static bool IsStore(ILOpCode operation) => operation is (>= ILOpCode.Stloc_0 and <= ILOpCode.Stloc_3) or ILOpCode.Stloc_s or ILOpCode.Stloc or ILOpCode.Starg_s or ILOpCode.Starg;

    private static (int Parameters, bool HasThis, bool Gives) SignatureOf(MetadataReader metadata, EntityHandle method)
    {
        if (method.Kind == HandleKind.MethodSpecification) method = metadata.GetMethodSpecification((MethodSpecificationHandle)method).Method;
        BlobHandle blob = method.Kind switch
        {
            HandleKind.MethodDefinition => metadata.GetMethodDefinition((MethodDefinitionHandle)method).Signature,
            HandleKind.MemberReference => metadata.GetMemberReference((MemberReferenceHandle)method).Signature,
            _ => throw new System.BadImageFormatException(),
        };
        BlobReader reader = metadata.GetBlobReader(blob);
        SignatureHeader header = reader.ReadSignatureHeader();
        if (header.IsGeneric) reader.ReadCompressedInteger();
        int parameters = reader.ReadCompressedInteger();
        SignatureTypeCode result = reader.ReadSignatureTypeCode();
        // The runtime marks some results, and init setters give void with such a mark.
        while (result is SignatureTypeCode.RequiredModifier or SignatureTypeCode.OptionalModifier)
        {
            reader.ReadTypeHandle();
            result = reader.ReadSignatureTypeCode();
        }
        return (parameters, header.IsInstance, result != SignatureTypeCode.Void);
    }
}

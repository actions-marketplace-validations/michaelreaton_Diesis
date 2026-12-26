// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>One instruction of a method.</summary>
/// <param name="Offset">Where it begins.</param>
/// <param name="Next">Where the one after it begins.</param>
/// <param name="Operation">What it does.</param>
/// <param name="Operand">Its number, token or variable; for a branch the offset it goes to.</param>
/// <param name="Targets">For <c>switch</c>, the offsets it goes to.</param>
internal readonly record struct CilInstruction(int Offset, int Next, ILOpCode Operation, long Operand, int[] Targets)
{
    /// <summary>Its name as it is written in listings, such as <c>ldc.i4.s</c>.</summary>
    public string Name => NameOf(Operation);

    public static string NameOf(ILOpCode operation)
    {
        string text = operation.ToString();
        return string.Create(text.Length, text, static (span, from) =>
        {
            for (int i = 0; i < from.Length; i++) span[i] = from[i] == '_' ? '.' : char.ToLowerInvariant(from[i]);
        });
    }

    /// <summary>Whether control can go to the next instruction.</summary>
    public bool FallsThrough => Operation is not (ILOpCode.Br or ILOpCode.Br_s or ILOpCode.Ret or ILOpCode.Throw
        or ILOpCode.Rethrow or ILOpCode.Jmp or ILOpCode.Leave or ILOpCode.Leave_s or ILOpCode.Endfinally or ILOpCode.Endfilter);

    /// <summary>Whether it goes, or may go, to its operand.</summary>
    public bool IsBranch => Operation != ILOpCode.Switch && Operation.IsBranch();
}

/// <summary>Takes the bytes of a method apart. Anything that is not a whole, known instruction is refused.</summary>
internal static class CilCode
{
    public static List<CilInstruction> Read(BlobReader reader, string method)
    {
        var instructions = new List<CilInstruction>();
        int length = reader.Length;
        while (reader.RemainingBytes > 0)
        {
            int offset = reader.Offset;
            try
            {
                instructions.Add(ReadOne(ref reader, offset, length));
            }
            catch (BadImageFormatException)
            {
                throw new NotModeledException("a damaged instruction", method, offset);
            }
        }
        return instructions;
    }

    private static CilInstruction ReadOne(ref BlobReader reader, int offset, int length)
    {
        int code = reader.ReadByte();
        if (code == 0xFE) code = 0xFE00 | reader.ReadByte();
        var operation = (ILOpCode)code;
        if (!Enum.IsDefined(operation)) throw new BadImageFormatException();

        int[] targets = [];
        long operand = 0;
        if (operation == ILOpCode.Switch)
        {
            uint count = reader.ReadUInt32();
            if (count > (uint)reader.RemainingBytes / 4) throw new BadImageFormatException();
            targets = new int[count];
            for (int i = 0; i < targets.Length; i++) targets[i] = reader.ReadInt32();
            for (int i = 0; i < targets.Length; i++) targets[i] = Target(reader.Offset, targets[i], length);
        }
        else if (operation.IsBranch())
        {
            int distance = operation.GetBranchOperandSize() == 1 ? reader.ReadSByte() : reader.ReadInt32();
            operand = Target(reader.Offset, distance, length);
        }
        else
        {
            operand = ReadOperand(ref reader, operation);
        }
        return new CilInstruction(offset, reader.Offset, operation, operand, targets);
    }

    private static int Target(int next, int distance, int length)
    {
        long target = (long)next + distance;
        return target >= 0 && target < length ? (int)target : throw new BadImageFormatException();
    }

    private static long ReadOperand(ref BlobReader reader, ILOpCode operation)
    {
        switch (operation)
        {
            case ILOpCode.Ldc_i4_s:
                return reader.ReadSByte();
            case ILOpCode.Ldarg_s or ILOpCode.Ldarga_s or ILOpCode.Starg_s or ILOpCode.Ldloc_s or ILOpCode.Ldloca_s or ILOpCode.Stloc_s
                or ILOpCode.Unaligned:
                return reader.ReadByte();
            case ILOpCode.Ldarg or ILOpCode.Ldarga or ILOpCode.Starg or ILOpCode.Ldloc or ILOpCode.Ldloca or ILOpCode.Stloc:
                return reader.ReadUInt16();
            case ILOpCode.Ldc_i4 or ILOpCode.Ldc_r4:
                return reader.ReadInt32();
            case ILOpCode.Ldc_i8 or ILOpCode.Ldc_r8:
                return reader.ReadInt64();
            case ILOpCode.Jmp or ILOpCode.Call or ILOpCode.Calli or ILOpCode.Callvirt or ILOpCode.Newobj or ILOpCode.Cpobj or ILOpCode.Ldobj
                or ILOpCode.Ldstr or ILOpCode.Castclass or ILOpCode.Isinst or ILOpCode.Unbox or ILOpCode.Unbox_any or ILOpCode.Ldfld
                or ILOpCode.Ldflda or ILOpCode.Stfld or ILOpCode.Ldsfld or ILOpCode.Ldsflda or ILOpCode.Stsfld or ILOpCode.Stobj
                or ILOpCode.Box or ILOpCode.Newarr or ILOpCode.Ldelema or ILOpCode.Ldelem or ILOpCode.Stelem or ILOpCode.Refanyval
                or ILOpCode.Mkrefany or ILOpCode.Ldtoken or ILOpCode.Ldftn or ILOpCode.Ldvirtftn or ILOpCode.Initobj
                or ILOpCode.Constrained or ILOpCode.Sizeof:
                int token = reader.ReadInt32();
                // The highest bit marks a handle of the reader itself. No file has one.
                return token >= 0 ? token : throw new BadImageFormatException();
            default:
                return 0;
        }
    }
}

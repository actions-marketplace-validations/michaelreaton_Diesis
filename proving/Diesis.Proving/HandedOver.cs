// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Collections.Generic;
using System.Collections.Immutable;
using System.Linq;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

namespace Diesis.Proving;

/// <summary>What type a method has written down for a value that it hands to another one, where that can be read off the instructions before the call.</summary>
internal sealed class HandedOver
{
    private readonly ReachAssembly _assembly;
    private readonly List<CilInstruction> _code;
    private readonly ImmutableArray<string> _parameters, _locals;
    private readonly bool _isStatic;

    /// <summary>Where control can come from elsewhere. What was put on the stack there is not known here.</summary>
    private readonly HashSet<int> _entered;

    public HandedOver(ReachAssembly assembly, MethodDefinition method, MethodBodyBlock body, List<CilInstruction> code)
    {
        _assembly = assembly;
        _code = code;
        MethodSignature<string> signature = method.DecodeSignature(assembly.Text, null);
        _isStatic = !signature.Header.IsInstance;
        _parameters = signature.ParameterTypes;
        _locals = body.LocalSignature.IsNil ? [] : assembly.Metadata.GetStandaloneSignature(body.LocalSignature).DecodeLocalSignature(assembly.Text, null);
        _entered = [.. code.Where(static i => i.IsBranch).Select(static i => (int)i.Operand), .. code.SelectMany(static i => i.Targets), .. body.ExceptionRegions.SelectMany(static r => (int[])[r.HandlerOffset, r.FilterOffset])];
    }

    /// <param name="call">Which instruction is the call.</param>
    /// <param name="parameters">How many parameters it has.</param>
    /// <returns>The type of each argument, or null where it is not known.</returns>
    public string?[] Before(int call, int parameters)
    {
        var types = new string?[parameters];
        int at = call;
        for (int p = parameters - 1; p >= 0; p--)
        {
            if (_entered.Contains(_code[at].Offset) || Value(at - 1, 0) is not { } value) break;
            types[p] = value.Type;
            at = value.Start;
        }
        return types;
    }

    /// <summary>The instructions that make one value, read backwards.</summary>
    private (int Start, string? Type)? Value(int last, int depth)
    {
        if (last < 0 || depth > 16) return null;
        CilInstruction one = _code[last];
        int number = one.Operation switch
        {
            >= ILOpCode.Ldarg_0 and <= ILOpCode.Ldarg_3 => one.Operation - ILOpCode.Ldarg_0,
            >= ILOpCode.Ldloc_0 and <= ILOpCode.Ldloc_3 => one.Operation - ILOpCode.Ldloc_0,
            _ => (int)one.Operand,
        };
        switch (one.Operation)
        {
            case >= ILOpCode.Ldarg_0 and <= ILOpCode.Ldarg_3 or ILOpCode.Ldarg or ILOpCode.Ldarg_s:
                number -= _isStatic ? 0 : 1;
                return (last, number >= 0 && number < _parameters.Length ? _parameters[number] : null);
            case >= ILOpCode.Ldloc_0 and <= ILOpCode.Ldloc_3 or ILOpCode.Ldloc or ILOpCode.Ldloc_s:
                return (last, number < _locals.Length ? _locals[number] : null);
            case ILOpCode.Ldstr:
                return (last, "System.String");
            case ILOpCode.Ldnull:
                return (last, "null");
            case >= ILOpCode.Ldc_i4_m1 and <= ILOpCode.Ldc_r8 or ILOpCode.Ldsfld or ILOpCode.Ldsflda or ILOpCode.Ldarga or ILOpCode.Ldarga_s or ILOpCode.Ldloca or ILOpCode.Ldloca_s:
                return (last, null);
            case ILOpCode.Box:
                return After(1) is { } boxed ? (boxed, Boxed(MetadataTokens.EntityHandle((int)one.Operand))) : null;
            case ILOpCode.Ldfld or ILOpCode.Ldobj or ILOpCode.Neg or ILOpCode.Not or ILOpCode.Ldlen or ILOpCode.Conv_i4 or ILOpCode.Conv_i8 or ILOpCode.Conv_u1 or ILOpCode.Conv_u8 or ILOpCode.Conv_r4 or ILOpCode.Conv_r8 or ILOpCode.Castclass or ILOpCode.Isinst:
                return After(1) is { } from ? (from, null) : null;
            case ILOpCode.Add or ILOpCode.Sub or ILOpCode.Mul or ILOpCode.Div or ILOpCode.Rem or ILOpCode.And or ILOpCode.Or or ILOpCode.Xor or ILOpCode.Ceq or ILOpCode.Cgt or ILOpCode.Clt:
                return After(2) is { } both ? (both, null) : null;
            default:
                return null;
        }

        // A simple type is a reference to .NET here, and has only its name in a signature.
        string Boxed(EntityHandle type) => type.Kind == HandleKind.TypeReference && _assembly.Find(type) is null ? _assembly.NameOf(type) : _assembly.TextOf(type);

        // Where the values begin that this instruction takes.
        int? After(int values)
        {
            int at = last;
            for (int i = 0; i < values; i++)
            {
                if (_entered.Contains(_code[at].Offset) || Value(at - 1, depth + 1) is not { } value) return null;
                at = value.Start;
            }
            return at;
        }
    }
}

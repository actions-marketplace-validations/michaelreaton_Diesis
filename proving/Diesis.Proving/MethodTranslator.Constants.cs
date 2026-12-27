// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <remarks>
/// Some code in .NET asks <c>RuntimeHelpers.IsKnownConstant</c>, and goes a shorter way when the compiler knows the argument. So one method runs in two ways, and which one it is depends on the caller, on
/// the optimization and on the processor. A model can follow one of them only where both do the same, and that has to be looked at for each method that asks.
/// </remarks>
internal sealed partial class MethodTranslator
{
    /// <summary>
    /// The instructions of <c>DateTime.DateToTicks</c>, which makes the ticks for each constructor with a year, a month and a day. For a month that is known to be January it does not ask whether the year is
    /// a leap year, and takes the table of the leap years. In both tables January begins with day 0 and ends with day 31, and no other entry is read for it. <c>KnownConstantTests</c> compares both ways.
    /// </summary>
    private static readonly ILOpCode[] DateToTicks =
    [
        // The three numbers have to be in their ranges.
        ILOpCode.Ldarg_0, ILOpCode.Ldc_i4_1, ILOpCode.Blt_s, ILOpCode.Ldarg_0, ILOpCode.Ldc_i4, ILOpCode.Bgt_s, ILOpCode.Ldarg_1, ILOpCode.Ldc_i4_1, ILOpCode.Blt_s,
        ILOpCode.Ldarg_1, ILOpCode.Ldc_i4_s, ILOpCode.Bgt_s, ILOpCode.Ldarg_2, ILOpCode.Ldc_i4_1, ILOpCode.Bge_s, ILOpCode.Call,
        // The question, whether it is January, and whether it is a leap year.
        ILOpCode.Ldarg_1, ILOpCode.Call, ILOpCode.Brfalse_s, ILOpCode.Ldarg_1, ILOpCode.Ldc_i4_1, ILOpCode.Beq_s, ILOpCode.Ldarg_0, ILOpCode.Call, ILOpCode.Brtrue_s,
        ILOpCode.Call, ILOpCode.Br_s, ILOpCode.Call, ILOpCode.Stloc_0,
        // The day has to be in the month.
        ILOpCode.Ldarg_2, ILOpCode.Ldloca_s, ILOpCode.Ldarg_1, ILOpCode.Call, ILOpCode.Ldind_u4, ILOpCode.Ldloca_s, ILOpCode.Ldarg_1, ILOpCode.Ldc_i4_1, ILOpCode.Sub, ILOpCode.Call, ILOpCode.Ldind_u4,
        ILOpCode.Sub, ILOpCode.Ble_un_s, ILOpCode.Call,
        ILOpCode.Ldarg_0, ILOpCode.Call, ILOpCode.Ldloca_s, ILOpCode.Ldarg_1, ILOpCode.Ldc_i4_1, ILOpCode.Sub, ILOpCode.Call, ILOpCode.Ldind_u4, ILOpCode.Add, ILOpCode.Ldarg_2, ILOpCode.Add,
        ILOpCode.Ldc_i4_1, ILOpCode.Sub, ILOpCode.Conv_u8, ILOpCode.Ldc_i8, ILOpCode.Mul, ILOpCode.Ret,
    ];

    /// <summary>The question whether the compiler knows a number, in a method where both answers lead to the same. The model says no. Null when it is a call of something else.</summary>
    private bool? CallOfKnownConstant(CilMethod callee, CilInstruction instruction, CodeState state)
    {
        if (callee is not { Assembly.Name: "System.Private.CoreLib", TypeName: "System.Runtime.CompilerServices.RuntimeHelpers", Name: "IsKnownConstant" }) return null;
        // The next version of .NET may ask for another reason.
        if (_method is not { Assembly.Name: "System.Private.CoreLib", TypeName: "System.DateTime", Name: "DateToTicks" }
            || !CilCode.Read(_assembly.BodyAt(_method.Address).GetILReader(), _method.Display).Select(static i => i.Operation).SequenceEqual(DateToTicks))
            throw Refuse("the question whether the compiler knows a constant", instruction);
        Pop(state, instruction);
        Push(state, _values.FromBool(_values.False));
        return true;
    }
}

// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;

namespace Diesis;

/// <summary>
/// Whether the arrays of this runtime begin where <see cref="Table.First"/> takes them to begin. Asked
/// once, before a file is read, for each type of element that is reached that way. The values, environments and closures
/// of a store and the terms lie in arrays of words, see <see cref="ValNodes"/>.
/// </summary>
internal static class ArrayStarts
{
    internal const string Wrong = "This program does not fit its runtime: the elements of an array do not begin where it expects them.";

    internal static bool AreAsExpected()
#if DIESIS_V5
        => Is<uint>() && Is<int>() && Is<ulong>() && Is<byte>()
            && ValueStore.ArraysStartAsExpected() && ValueChecker.ArraysStartAsExpected() && LevelArena.ArraysStartAsExpected();
#else
        => true;
#endif

    private sealed class Holder<T>
    {
        internal T[] Items = new T[2];
    }

    internal static bool Is<T>()
    {
        var holder = new Holder<T>();
        return Unsafe.AreSame(ref Table.First(in holder.Items), ref MemoryMarshal.GetArrayDataReference(holder.Items))
            && Unsafe.AreSame(ref Table.AtField(in holder.Items, 1), ref holder.Items[1]);
    }
}

#if DIESIS_V5
internal partial class ValueStore
{
    internal static bool ArraysStartAsExpected()
        => ArrayStarts.Is<Key2ValSlot>() && ArrayStarts.Is<MonoSlot>()
            && ArrayStarts.Is<ConversionEntry>() && ArrayStarts.Is<CheckedExprSlot>() && ArrayStarts.Is<LevelSubNode>()
            && ArrayStarts.Is<TripleKeySlot>();
}

internal sealed partial class ValueChecker
{
    internal static new bool ArraysStartAsExpected()
        => ArrayStarts.Is<ShapeMemo>() && ArrayStarts.Is<ShapeEntry>() && ArrayStarts.Is<TelescopeHeader>()
            && ArrayStarts.Is<TelescopeBinder>() && ArrayStarts.Is<TelescopeApp>() && ArrayStarts.Is<TelePatNode>()
            && ArrayStarts.Is<TelePlan>() && ArrayStarts.Is<TeleOp>() && ArrayStarts.Is<EnvPlan>()
            && ArrayStarts.Is<RevMemoSlot>() && ArrayStarts.Is<RevApp>() && ArrayStarts.Is<WideRevApp>()
            && ArrayStarts.Is<Wide1Slot>() && ArrayStarts.Is<SubstitutedApp>() && ArrayStarts.Is<ApplicationCode>()
            && ArrayStarts.Is<ClosedPrefixSlot>() && ArrayStarts.Is<ChainEnd>() && ArrayStarts.Is<GroupFact>()
            && ArrayStarts.Is<ShiftedSlot>() && ArrayStarts.Is<ShapeCheck>() && ArrayStarts.Is<FieldRead>()
            && ArrayStarts.Is<DefProjEntry>() && ArrayStarts.Is<CheckedList>() && ArrayStarts.Is<(ExprId, ExprId)>();
}

public sealed partial class LevelArena
{
    internal static bool ArraysStartAsExpected() => ArrayStarts.Is<LNode>();
}
#endif

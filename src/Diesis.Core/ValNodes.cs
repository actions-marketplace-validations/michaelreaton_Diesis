// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_V5
global using NodeUnit = System.UInt64;
#else
global using NodeUnit = Diesis.ValNode;
#endif

using System.Runtime.CompilerServices;

namespace Diesis;

/// <summary>
/// The values of a store by their numbers.
/// </summary>
/// <remarks>
/// A V5 record has 32 bytes, and no address can scale an index by 32. The numbers of the values
/// therefore count the words of eight bytes before a value: 0, 4, 8 and so on, and the address
/// needs no shift. A number names one value as before. The base reference is one to a unit and
/// not to a value, so a step that forgets <see cref="At(ref NodeUnit, nuint)"/> does not compile.
/// </remarks>
internal readonly struct ValNodes(NodeUnit[] units)
{
    /// <summary>How far apart the numbers of two neighbours are.</summary>
#if DIESIS_V5
    internal const int Step = 4;
#else
    internal const int Step = 1;
#endif

    private readonly NodeUnit[] _units = units;

    /// <summary>How many values the array has room for.</summary>
    public int Length => _units.Length / Step;

    public ref ValNode this[uint number]
    {
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        get => ref Unsafe.As<NodeUnit, ValNode>(ref _units[number]);
    }

    public ref ValNode this[int number]
    {
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        get => ref Unsafe.As<NodeUnit, ValNode>(ref _units[number]);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static ref ValNode At(ref NodeUnit first, nuint number)
        => ref Unsafe.As<NodeUnit, ValNode>(ref Unsafe.Add(ref first, number));

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static ref ValNode At(ref NodeUnit first, nint number)
        => ref Unsafe.As<NodeUnit, ValNode>(ref Unsafe.Add(ref first, number));

    /// <summary>The same for the array that <see cref="Table.Before"/> has given.</summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static ref ValNode After(ref NodeUnit before, nuint number)
        => ref Unsafe.As<NodeUnit, ValNode>(ref Unsafe.Add(ref Table.After(ref before, 0), number));

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static ref ValNode After(ref NodeUnit before, nint number)
        => ref Unsafe.As<NodeUnit, ValNode>(ref Unsafe.Add(ref Table.After(ref before, 0), number));
}

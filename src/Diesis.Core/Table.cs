// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;

namespace Diesis;

/// <summary>Elements of arrays whose index is known to be in range.</summary>
internal static class Table
{
    /// <summary>
    /// The element at <paramref name="index"/>. The index comes in as a value, so it is
    /// complete before the address is formed and the distance to the first element becomes
    /// part of that address. Written in place, an index that is loaded or computed after
    /// the array costs an addition of its own.
    /// </summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static ref T At<T>(T[] array, nint index) => ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(array), index);

    /// <summary>
    /// The entry of sixteen bytes at half of the even number <paramref name="doubled"/>. An address
    /// is formed with a scale of at most eight, so a place kept doubled needs no shift of its own.
    /// </summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static ref T AtDoubled<T>(T[] array, uint doubled) where T : struct
    {
        // Known when the code is compiled, so nothing of the test is left in it.
        if (Unsafe.SizeOf<T>() != 16) throw new NotSupportedException("The entry does not have sixteen bytes.");
        return ref Unsafe.As<byte, T>(ref Unsafe.AddByteOffset(ref Unsafe.As<T, byte>(ref MemoryMarshal.GetArrayDataReference(array)), (nuint)doubled * 8));
    }
}

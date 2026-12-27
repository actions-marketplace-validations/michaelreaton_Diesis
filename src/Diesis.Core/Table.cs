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

    /// <summary>
    /// The first element of an array that a field holds. The field must never be null.
    /// </summary>
    /// <remarks>
    /// <para>
    /// Reached through the array, the first element costs a null test of its own wherever the compiler does
    /// not know that the array is there. It never knows that of a field, although every field that is read
    /// this way is set by its constructor and always holds an array. These tests were 1.1% of all
    /// instructions of a run over Mathlib.
    /// </para>
    /// <para>
    /// The native programs that are published are built with DIESIS_BARE_ARRAYS. There the field is read
    /// as a reference to a place in memory and not as an array. The compiler asks no such reference
    /// whether it is null, and the collector follows it as it follows any reference into an array. The
    /// element is sixteen bytes further. That is how the runtime lays out an array
    /// and no promise of it, so <see cref="ArrayStarts"/> compares it for each type of element before a
    /// file is read. The runtime is part of such a program and does not change under it. Everything
    /// else, the library too, runs on the runtime it finds and has the plain form.
    /// </para>
    /// <para>
    /// BareArrayTests holds every such field to an array at all times. This is the only place that
    /// knows the layout.
    /// </para>
    /// </remarks>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static ref T First<T>(ref readonly T[] field)
#if DIESIS_BARE_ARRAYS
        => ref Unsafe.AddByteOffset(ref Unsafe.As<T[], Start<T>>(ref Unsafe.AsRef(in field)).At, BeforeFirst);

    // The type of the array and its length, each in eight bytes.
    private const int BeforeFirst = 16;

    private ref struct Start<T>(ref T at)
    {
        internal ref T At = ref at;
    }
#else
        => ref MemoryMarshal.GetArrayDataReference(field);
#endif

    /// <summary>
    /// The array of a field, for a method that reads several elements of it. Only <see cref="After"/> turns this
    /// into an element. Where the first element is meant to be kept in a register, the distance to it
    /// costs an addition. Here it is part of each address. The condition is that of <see cref="First"/>.
    /// </summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static ref T Before<T>(ref readonly T[] field)
#if DIESIS_BARE_ARRAYS
        => ref Unsafe.As<T[], Start<T>>(ref Unsafe.AsRef(in field)).At;
#else
        => ref MemoryMarshal.GetArrayDataReference(field);
#endif

    /// <summary>The element at <paramref name="index"/> of the array that <see cref="Before"/> has given.</summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static ref T After<T>(ref T array, nint index)
#if DIESIS_BARE_ARRAYS
        => ref Unsafe.Add(ref Unsafe.AddByteOffset(ref array, BeforeFirst), index);
#else
        => ref Unsafe.Add(ref array, index);
#endif

    /// <summary>As <see cref="AtDoubled"/> for the array that <see cref="Before"/> has given.</summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static ref T AfterDoubled<T>(ref T array, nint doubled) where T : struct
    {
        if (Unsafe.SizeOf<T>() != 16) throw new NotSupportedException("The entry does not have sixteen bytes.");
        return ref Unsafe.As<ulong, T>(ref Unsafe.Add(ref Unsafe.As<T, ulong>(ref After(ref array, 0)), doubled));
    }

    /// <summary>
    /// The entry that begins <paramref name="words"/> words of eight bytes into the array that <see cref="Before"/> has
    /// given. For entries whose numbers count words, so that an address needs no multiplication.
    /// </summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static ref T AfterWords<T>(ref T array, nint words) where T : struct
        => ref Unsafe.As<ulong, T>(ref Unsafe.Add(ref Unsafe.As<T, ulong>(ref After(ref array, 0)), words));

    /// <summary><see cref="At"/> for an array that a field holds, under the condition of <see cref="First"/>.</summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static ref T AtField<T>(ref readonly T[] field, nint index) => ref Unsafe.Add(ref First(in field), index);

    /// <summary><see cref="AtDoubled"/> for an array that a field holds, under the condition of <see cref="First"/>.</summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static ref T AtDoubledField<T>(ref readonly T[] field, uint doubled) where T : struct
    {
        if (Unsafe.SizeOf<T>() != 16) throw new NotSupportedException("The entry does not have sixteen bytes.");
        return ref Unsafe.As<byte, T>(ref Unsafe.AddByteOffset(ref Unsafe.As<T, byte>(ref First(in field)), (nuint)doubled * 8));
    }
}

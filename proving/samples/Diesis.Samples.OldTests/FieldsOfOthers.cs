// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Runtime.InteropServices;

namespace Diesis.Samples.OldTests;

/// <summary>What one assembly can do to the <c>readonly</c> fields of another one, and to those of .NET.</summary>
internal static class FieldsOfOthers
{
    private static readonly int Own = 3, Cast = 3;

    public static int OnlyReads() => SharedFields.Twice(in SharedFields.Read) + SharedFields.Read.CompareTo(2) + SharedFields.Marked.And(4) + SharedFields.Twice(in SharedFields.Untouched.Value);
    public static void WriteWritten() => MemoryMarshal.GetReference(new ReadOnlySpan<int>(in SharedFields.Written)) = 99;
    public static void WriteCounted() => MemoryMarshal.GetReference(new ReadOnlySpan<int>(in SharedFields.Counted.Value)) = 99;

    /// <summary>Nobody runs this one: .NET and everything else in the process has the same field.</summary>
    public static void WriteLeast() => MemoryMarshal.GetReference(new ReadOnlySpan<TimeSpan>(in TimeSpan.MinValue)) = TimeSpan.Zero;
    public static long OfLeast() => TimeSpan.MinValue.Ticks;
    public static long OfMost() => TimeSpan.MaxValue.Ticks;

    /// <summary>It needs nothing of another assembly, and has a model where that one is missing.</summary>
    public static int OfOwn() => SharedByNobody.Twice(in Own);
    public static int InMarks() => MemoryMarshal.Cast<int, SharedMark>(new ReadOnlySpan<int>(in Cast)).Length;

    private static class SharedByNobody
    {
        public static int Twice(in int number) => number * 2;
    }
}

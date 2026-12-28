// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;

namespace Diesis.Samples;

internal sealed class HasMemory
{
    public Memory<int> Numbers;
    public ReadOnlyMemory<int> Fixed;
}

internal struct MemoryInside
{
    public Memory<int> Numbers;
}

internal sealed class HasMemoryInside
{
    public MemoryInside Inside;
}

/// <summary>A reference to a field that has a <c>Memory</c> is not a copy of it.</summary>
internal static class ReferencesToMemories
{
    public static int GivenAnother() { var a = new HasMemory { Numbers = new int[3] }; ref Memory<int> there = ref a.Numbers; a.Numbers = new int[5]; return there.Length; }

    public static int Emptied() { var a = new HasMemory { Numbers = new int[3] }; ref Memory<int> there = ref a.Numbers; a.Numbers = default; return there.Length; }

    public static int ReadOnlyGivenAnother() { var a = new HasMemory { Fixed = new int[3] }; ref ReadOnlyMemory<int> there = ref a.Fixed; a.Fixed = new int[5]; return there.Length; }

    public static int OfTheCaller(HasMemory a) { ref Memory<int> there = ref a.Numbers; a.Numbers = new int[5]; return there.Length; }

    public static int InAStruct(HasMemoryInside a) { ref Memory<int> there = ref a.Inside.Numbers; a.Inside.Numbers = new int[5]; return there.Length; }

    public static int Twice(HasMemory a) { ref Memory<int> there = ref a.Numbers; int before = there.Length; a.Numbers = new int[5]; return there.Length - before; }

    public static int Copied() { var a = new HasMemory { Numbers = new int[3] }; Memory<int> there = a.Numbers; a.Numbers = new int[5]; return there.Length; }

    public static int OfAVariable() { Memory<int> numbers = new int[3]; ref Memory<int> there = ref numbers; numbers = new int[5]; return there.Length; }

    public static int Part(HasMemory a) => a.Numbers.Slice(1, a.Numbers.Length - 2).Length;
}

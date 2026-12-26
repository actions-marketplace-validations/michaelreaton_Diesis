// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Runtime.Intrinsics.X86;

namespace Diesis.Samples;

/// <summary>Code that asks what the processor can do. Its models leave the answer open.</summary>
internal static class Processors
{
    public static bool HasLongMultiplication() => Bmi2.X64.IsSupported;
    public static ulong UpperHalf(ulong a, ulong b) => Bmi2.X64.IsSupported ? Bmi2.X64.MultiplyNoFlags(a, b) : Math.BigMul(a, b, out _);
    public static ulong UpperHalfUnasked(ulong a, ulong b) => Bmi2.X64.MultiplyNoFlags(a, b);
}

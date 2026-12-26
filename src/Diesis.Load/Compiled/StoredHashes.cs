// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Numerics;

namespace Diesis.Load.Compiled;

/// <summary>
/// The word that Lean keeps with each term and each universe level: 32 bits of hash, and a few
/// facts about its variables. It is computed again here from the parts, so that a term is refused
/// when a byte of it, or a pointer in it, is not what Lean wrote.
/// </summary>
/// <remarks>The hash covers everything the kernel takes for a difference between two terms. Up to Lean 4.36 it is the same for a function and for a product.</remarks>
internal static class StoredHashes
{
    private const int Parameters = 1 << 3;

    // ---- universe levels: hash, one bit for variables Lean has solved for, one for parameters, and the depth above.

    public static ulong OfLevel(int kind, ulong first, ulong second)
    {
        ulong flags = (first | second) & (3UL << 32), depth = ulong.Max(first >> 40, second >> 40) + 1;
        return kind switch
        {
            CompiledLevel.Zero => 2221,
            CompiledLevel.Parameter => (uint)LeanHash.Mix(2239, first) | (2UL << 32),
            CompiledLevel.Successor => (uint)LeanHash.Mix(2243, (uint)first) | flags | (depth << 40),
            _ => (uint)LeanHash.Mix(kind == CompiledLevel.Max ? 2251UL : 2267UL, LeanHash.Mix((uint)first, (uint)second)) | flags | (depth << 40),
        };
    }

    /// <summary>The hash of a list of levels, one level after the other, from <see cref="NoLevels"/> on.</summary>
    public static ulong WithLevel(ulong levels, ulong level) => LeanHash.Mix(levels, (uint)level);

    public const ulong NoLevels = 7;

    // ---- terms: hash, depth in 8 bits, four flags, and in 20 bits how many binders its variables reach out to.

    public static ulong OfVariable(uint index) => Word((uint)LeanHash.Mix(7, index), index + 1UL, 0, 0);

    public static ulong OfSort(ulong level) => Word((uint)LeanHash.Mix(11, (uint)level), 0, 0, HasParameters(level) ? Parameters : 0);

    public static ulong OfConstant(ulong name, ulong levels, bool hasParameters)
        => Word((uint)LeanHash.Mix(5, LeanHash.Mix(name, levels)), 0, 0, hasParameters ? Parameters : 0);

    public static bool HasParameters(ulong level) => (level >> 33 & 1) != 0;

    public static ulong OfLiteral(ulong hash) => Word((uint)LeanHash.Mix(3, hash), 0, 0, 0);

    /// <param name="format">The number of the file format, which tells the older formulas from the newer.</param>
    public static ulong OfApplication(int format, ulong function, ulong argument)
        => Word(format < 4 ? (uint)LeanHash.Mix(function, argument) : Mix((uint)function, (uint)argument), ulong.Max(Range(function), Range(argument)), Depth(function, argument), Flags(function | argument));

    public static ulong OfAnnotation(int format, ulong term)
        => Word(format < 4 ? (uint)LeanHash.Mix(Depth(term, 0), (uint)term) : Mix(19, (uint)term), Range(term), Depth(term, 0), Flags(term));

    public static ulong OfProjection(int format, ulong name, uint field, ulong term)
        => Word(
            format < 4
                ? (uint)LeanHash.Mix(Depth(term, 0), LeanHash.Mix(name, LeanHash.Mix(field, (uint)term)))
                : Mix((uint)LeanHash.Mix(23, LeanHash.Mix(name, field)), (uint)term),
            Range(term), Depth(term, 0), Flags(term));

    public static ulong OfBinder(int format, bool isLambda, ulong type, ulong body)
        => Word(
            format < 4
                ? (uint)LeanHash.Mix(Depth(type, body), LeanHash.Mix((uint)type, (uint)body))
                : Mix(Mix(isLambda ? 29u : 31u, (uint)type), (uint)body),
            ulong.Max(Range(type), Under(body)), Depth(type, body), Flags(type | body));

    public static ulong OfLet(int format, bool independent, ulong type, ulong value, ulong body)
    {
        ulong depth = ulong.Max(Depth(type, value), Depth(body, 0));
        return Word(
            format < 4
                ? (uint)LeanHash.Mix(depth, LeanHash.Mix((uint)type, LeanHash.Mix((uint)value, (uint)body)))
                : Mix(Mix(Mix(independent ? 41u : 37u, (uint)type), (uint)value), (uint)body),
            ulong.Max(ulong.Max(Range(type), Range(value)), Under(body)), depth, Flags(type | value | body));
    }

    private static ulong Word(uint hash, ulong range, ulong depth, int flags)
        => hash | (ulong.Min(depth, 255) << 32) | ((ulong)flags << 40) | (range << 44);

    private static ulong Range(ulong term) => term >> 44;

    private static ulong Under(ulong body) => Range(body) is > 0 and ulong range ? range - 1 : 0;

    // One more than the deepest part, which is never counted beyond 255.
    private static ulong Depth(ulong one, ulong other) => ulong.Max((byte)(one >> 32), (byte)(other >> 32)) + 1UL;

    private static int Flags(ulong terms) => (int)(terms >> 40) & 15;

    private static uint Mix(uint hash, uint next)
    {
        next = unchecked(next * 0xcc9e2d51);
        next ^= next >> 15;
        next = unchecked(next * 0x1b873593);
        return unchecked((BitOperations.RotateLeft(hash ^ next, 13) * 5) + 0xe6546b64);
    }
}

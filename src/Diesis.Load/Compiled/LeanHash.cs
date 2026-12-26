// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Buffers.Binary;
using System.IO;

namespace Diesis.Load.Compiled;

/// <summary>
/// The 64-bit hash of Lean's runtime (MurmurHash64A) and Lean's way to combine two of them. Lean keeps
/// it with every name, and Lake writes it down for every file it has read or made.
/// </summary>
/// <remarks>It finds damage and forgotten builds. Anybody can make two files with one hash, so it proves nothing.</remarks>
internal static class LeanHash
{
    /// <summary>The hash of the anonymous name, with which Lake begins as well.</summary>
    public const ulong Nil = 1723;

    private const ulong Factor = 0xc6a4a7935bd1e995;

    public static ulong OfBytes(ReadOnlySpan<byte> bytes) => Last(Begin(bytes.Length), bytes);

    /// <summary>The state before the first part of a content that is hashed part by part. Its whole length goes in first.</summary>
    public static ulong Begin(long length) => 11 ^ unchecked((ulong)length * Factor);

    /// <summary>The state after another part, whose length must be a multiple of eight. The end belongs to <see cref="Last"/>.</summary>
    public static ulong Next(ulong hash, ReadOnlySpan<byte> bytes)
    {
        if (bytes.Length % 8 != 0) throw new ArgumentException("A part before the last one must be a multiple of eight bytes long.", nameof(bytes));
        return Words(hash, ref bytes);
    }

    /// <summary>The hash of the content, from the state before its last part.</summary>
    public static ulong Last(ulong hash, ReadOnlySpan<byte> bytes)
    {
        hash = Words(hash, ref bytes);
        if (bytes.Length > 0)
        {
            Span<byte> rest = stackalloc byte[8];
            rest.Clear();
            bytes.CopyTo(rest);
            hash = unchecked((hash ^ BinaryPrimitives.ReadUInt64LittleEndian(rest)) * Factor);
        }
        hash ^= hash >> 47;
        hash = unchecked(hash * Factor);
        return hash ^ (hash >> 47);
    }

    private static ulong Words(ulong hash, ref ReadOnlySpan<byte> bytes)
    {
        while (bytes.Length >= 8)
        {
            hash = unchecked((hash ^ Scramble(BinaryPrimitives.ReadUInt64LittleEndian(bytes))) * Factor);
            bytes = bytes[8..];
        }
        return hash;
    }

    public static ulong Mix(ulong hash, ulong next)
    {
        next = unchecked(next * Factor);
        next ^= next >> 47;
        next ^= Factor;
        return unchecked((hash ^ next) * Factor);
    }

    /// <summary>What Lake writes down for a file with this content.</summary>
    public static ulong OfFile(ReadOnlySpan<byte> content) => Mix(Nil, OfBytes(content));

    /// <summary>The same for a file on disk, which is read piece by piece.</summary>
    /// <exception cref="IOException">It cannot be read, or its length changed meanwhile.</exception>
    public static ulong OfFile(string path)
    {
        using var file = new FileStream(path, FileMode.Open, FileAccess.Read, FileShare.ReadWrite | FileShare.Delete, bufferSize: 0);
        long left = file.Length;
        ulong hash = Begin(left);
        var piece = new byte[1 << 16];
        for (; left > piece.Length; left -= piece.Length)
        {
            file.ReadExactly(piece);
            hash = Next(hash, piece);
        }
        file.ReadExactly(piece.AsSpan(0, (int)left));
        if (file.ReadByte() >= 0) throw new IOException($"{path} became longer while it was read.");
        return Mix(Nil, Last(hash, piece.AsSpan(0, (int)left)));
    }

    /// <summary>What Lake writes down for a text file, in which it reads CR LF as LF.</summary>
    public static ulong OfTextFile(ReadOnlySpan<byte> content)
    {
        if (content.IndexOf("\r\n"u8) < 0) return OfFile(content);
        var text = new byte[content.Length];
        int length = 0;
        for (int i = 0; i < content.Length; i++)
            if (content[i] != (byte)'\r' || i + 1 == content.Length || content[i + 1] != (byte)'\n')
                text[length++] = content[i];
        return OfFile(text.AsSpan(0, length));
    }

    private static ulong Scramble(ulong word)
    {
        word = unchecked(word * Factor);
        word ^= word >> 47;
        return unchecked(word * Factor);
    }
}

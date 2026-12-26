// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.IO;
using System.Security.Cryptography;

namespace Diesis.Cli;

/// <summary>An export as the reader reads it, with the SHA-256 of the bytes that the reader was given.</summary>
internal sealed class HashedExport : ReadOnceStream
{
    private readonly FileStream _file;
    private readonly IncrementalHash _hash = IncrementalHash.CreateHash(HashAlgorithmName.SHA256);

    private HashedExport(FileStream file)
        : base(file.SafeFileHandle, file.CanSeek ? file.Length : -1, pieceBytes: 1 << 20, waiting: 8, threads: 1)
    {
        _file = file;
        Start();
    }

    public static HashedExport Open(string path) => new(new FileStream(path, FileMode.Open, FileAccess.Read, FileShare.Read, bufferSize: 0));

    protected override void Take(ReadOnlySpan<byte> piece, long at) => _hash.AppendData(piece);

    /// <summary>The digest. The reader has read the file to its end when it gives an export.</summary>
    public Fingerprint Finish()
    {
        if (!AllTaken()) throw new InvalidOperationException("The export was not read to its end.");
        Span<byte> digest = stackalloc byte[Fingerprint.Size];
        _hash.GetHashAndReset(digest);
        _hash.Dispose();
        return Fingerprint.FromBytes(digest);
    }

    protected override void Dispose(bool disposing)
    {
        base.Dispose(disposing);
        if (disposing) _file.Dispose();
    }
}

// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Microsoft.Win32.SafeHandles;

namespace Diesis.Cli.Changed;

/// <summary>
/// The export as the reader reads it, with the digest of every leaf computed from the bytes that
/// the reader was given.
/// </summary>
internal sealed class DigestingStream : ReadOnceStream
{
    private readonly Fingerprint[] _digests;

    public DigestingStream(SafeFileHandle file, long length, int jobs)
        : base(file, length, LeafDigests.GroupBytes, waiting: 4 * jobs, threads: Math.Max(1, jobs / 2))
    {
        _digests = new Fingerprint[LeafDigests.CountFor(length)];
        Start();
    }

    protected override void Take(ReadOnlySpan<byte> piece, long at)
        => LeafDigests.Hash(piece, _digests.AsSpan((int)(at / LeafDigests.LeafBytes)));

    /// <summary>The digests, or null when the reader did not read the file from its beginning to its end.</summary>
    public Fingerprint[]? Finish() => AllTaken() ? _digests : null;
}

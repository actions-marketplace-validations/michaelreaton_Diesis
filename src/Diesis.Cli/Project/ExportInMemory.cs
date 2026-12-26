// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;

namespace Diesis.Cli.Project;

/// <summary>An export that is written once and then read from its beginning, as often as the check needs it.</summary>
/// <remarks>It stays in memory, in blocks, because one array holds less than the export of a large library.</remarks>
internal sealed class ExportInMemory : Stream
{
    // Below the size from which .NET keeps an array apart, where each few megabytes cost a collection of everything.
    private const int BlockBytes = 1 << 16;

    private readonly List<byte[]> _blocks = [];
    private long _length;

    public Stream OpenRead() => new Reader(this);

    public override void Write(ReadOnlySpan<byte> buffer)
    {
        while (!buffer.IsEmpty)
        {
            int at = (int)(_length % BlockBytes);
            if (at == 0) _blocks.Add(new byte[BlockBytes]);
            int take = Math.Min(BlockBytes - at, buffer.Length);
            buffer[..take].CopyTo(_blocks[^1].AsSpan(at));
            buffer = buffer[take..];
            _length += take;
        }
    }

    public override void Write(byte[] buffer, int offset, int count) => Write(buffer.AsSpan(offset, count));
    public override void Flush() { }
    public override bool CanRead => false;
    public override bool CanSeek => false;
    public override bool CanWrite => true;
    public override long Length => _length;
    public override long Position { get => _length; set => throw new NotSupportedException(); }
    public override int Read(byte[] buffer, int offset, int count) => throw new NotSupportedException();
    public override long Seek(long offset, SeekOrigin origin) => throw new NotSupportedException();
    public override void SetLength(long value) => throw new NotSupportedException();

    private sealed class Reader(ExportInMemory export) : Stream
    {
        private long _position;

        public override int Read(Span<byte> buffer)
        {
            int at = (int)(_position % BlockBytes);
            int take = (int)Math.Min(Math.Min(BlockBytes - at, buffer.Length), Math.Max(0, export._length - _position));
            if (take <= 0) return 0;
            export._blocks[(int)(_position / BlockBytes)].AsSpan(at, take).CopyTo(buffer);
            _position += take;
            return take;
        }

        public override int Read(byte[] buffer, int offset, int count) => Read(buffer.AsSpan(offset, count));
        public override bool CanRead => true;
        public override bool CanSeek => true;
        public override bool CanWrite => false;
        public override long Length => export._length;

        public override long Position
        {
            get => _position;
            set
            {
                ArgumentOutOfRangeException.ThrowIfNegative(value);
                _position = value;
            }
        }

        public override long Seek(long offset, SeekOrigin origin) => Position = offset + origin switch
        {
            SeekOrigin.Current => _position,
            SeekOrigin.End => export._length,
            _ => 0,
        };

        public override void Flush() { }
        public override void SetLength(long value) => throw new NotSupportedException();
        public override void Write(byte[] buffer, int offset, int count) => throw new NotSupportedException();
    }
}

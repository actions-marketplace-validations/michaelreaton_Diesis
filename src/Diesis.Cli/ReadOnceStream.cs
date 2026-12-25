// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Concurrent;
using System.IO;
using System.Runtime.ExceptionServices;
using System.Threading;
using Microsoft.Win32.SafeHandles;

namespace Diesis.Cli;

/// <summary>
/// An export as the reader reads it, once and from its beginning, whose bytes are also given to
/// other threads, which compute digests of them.
/// </summary>
/// <remarks>
/// A digest says that this build accepted certain bytes. They have to be the ones the kernel
/// checked, and not those that a second look at the file finds.
/// </remarks>
internal abstract class ReadOnceStream : Stream
{
    private readonly SafeFileHandle _file;
    private readonly long _length;
    private readonly int _pieceBytes;
    private readonly BlockingCollection<(byte[] Bytes, int Count, long At)> _full;
    private readonly ConcurrentBag<byte[]> _empty = [];
    private readonly Thread[] _threads;
    private ExceptionDispatchInfo? _failure;
    private byte[] _buffer;
    private int _filled;
    private long _position, _given;
    private bool _ended;

    /// <param name="length">The length of the file, or minus one for a pipe, which has none.</param>
    /// <param name="threads">How many take the pieces. One alone gets them in their order.</param>
    protected ReadOnceStream(SafeFileHandle file, long length, int pieceBytes, int waiting, int threads)
    {
        _file = file;
        _length = length;
        _pieceBytes = pieceBytes;
        _buffer = new byte[pieceBytes];
        _full = new BlockingCollection<(byte[], int, long)>(waiting);
        _threads = new Thread[threads];
    }

    /// <summary>Called when the class is ready to take pieces.</summary>
    protected void Start()
    {
        for (int i = 0; i < _threads.Length; i++)
        {
            _threads[i] = new Thread(TakePieces) { IsBackground = true };
            _threads[i].Start();
        }
    }

    /// <summary>One piece of the file. All are full but the last.</summary>
    protected abstract void Take(ReadOnlySpan<byte> piece, long at);

    private void TakePieces()
    {
        foreach ((byte[] bytes, int count, long at) in _full.GetConsumingEnumerable())
        {
            try
            {
                Take(bytes.AsSpan(0, count), at);
            }
            catch (Exception ex)
            {
                Interlocked.CompareExchange(ref _failure, ExceptionDispatchInfo.Capture(ex), null);
            }
            _empty.Add(bytes);
        }
    }

    /// <summary>Whether the reader read the file from its beginning to its end, once every piece was taken.</summary>
    protected bool AllTaken()
    {
        Dispose();
        foreach (Thread thread in _threads) thread.Join();
        _failure?.Throw();
        return _length < 0 ? _ended : _given == _length;
    }

    private void HandOver()
    {
        _full.Add((_buffer, _filled, _given - _filled));
        _buffer = _empty.TryTake(out byte[]? used) ? used : new byte[_pieceBytes];
        _filled = 0;
    }

    public override int Read(Span<byte> buffer)
    {
        // The reader looks at the end of the file first, to see how many terms there are.
        if (_length >= 0) buffer = buffer[..(int)Math.Clamp(_length - _position, 0, buffer.Length)];
        int read = RandomAccess.Read(_file, buffer, _position);
        _ended |= read == 0 && !buffer.IsEmpty;
        ReadOnlySpan<byte> given = buffer[..read];
        if (_position == _given)
        {
            _given += read;
            while (given.Length > 0)
            {
                int take = Math.Min(given.Length, _buffer.Length - _filled);
                given[..take].CopyTo(_buffer.AsSpan(_filled));
                given = given[take..];
                _filled += take;
                if (_filled == _buffer.Length)
                {
                    _given -= given.Length;
                    HandOver();
                    _given += given.Length;
                }
            }
        }
        _position += read;
        return read;
    }

    public override int Read(byte[] buffer, int offset, int count) => Read(buffer.AsSpan(offset, count));
    public override bool CanRead => true;
    public override bool CanSeek => _length >= 0;
    public override bool CanWrite => false;
    public override long Length => CanSeek ? _length : throw new NotSupportedException();

    public override long Position
    {
        get => _position;
        set
        {
            if (!CanSeek) throw new NotSupportedException();
            ArgumentOutOfRangeException.ThrowIfNegative(value);
            _position = value;
        }
    }

    public override long Seek(long offset, SeekOrigin origin) => Position = offset + origin switch
    {
        SeekOrigin.Current => _position,
        SeekOrigin.End => _length,
        _ => 0,
    };

    public override void Flush() { }
    public override void SetLength(long value) => throw new NotSupportedException();
    public override void Write(byte[] buffer, int offset, int count) => throw new NotSupportedException();

    protected override void Dispose(bool disposing)
    {
        if (disposing && !_full.IsAddingCompleted)
        {
            if (_filled > 0) HandOver();
            _full.CompleteAdding();
        }
        base.Dispose(disposing);
    }
}

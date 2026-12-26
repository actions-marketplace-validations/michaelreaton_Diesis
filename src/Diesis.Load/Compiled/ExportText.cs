// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Buffers.Text;
using System.Collections.Generic;
using System.IO;
using System.Text;

namespace Diesis.Load.Compiled;

/// <summary>Writes the text of an export, with the escapes Lean uses, to a stream.</summary>
internal sealed class ExportText(Stream output)
{
    private byte[] _buffer = new byte[1 << 16];
    private int _length;

    public ExportText Add(ReadOnlySpan<byte> text)
    {
        text.CopyTo(Room(text.Length));
        _length += text.Length;
        return this;
    }

    public ExportText Add(ulong number)
    {
        if (!Utf8Formatter.TryFormat(number, Room(20), out int written)) throw new InvalidOperationException("A number has at most twenty digits.");
        _length += written;
        return this;
    }

    public ExportText Add(int number) => Add((ulong)number);

    public ExportText Add(bool value) => Add(value ? "true"u8 : "false"u8);

    /// <summary>A list of numbers in brackets.</summary>
    public ExportText Add(List<int> numbers)
    {
        Add("["u8);
        for (int i = 0; i < numbers.Count; i++)
        {
            if (i > 0) Add(","u8);
            Add(numbers[i]);
        }
        return Add("]"u8);
    }

    /// <summary>A string in quotes. Lean escapes the quote, the backslash and what is below the space, and nothing else.</summary>
    public ExportText AddString(string text)
    {
        Add("\""u8);
        ReadOnlySpan<char> rest = text;
        while (true)
        {
            int plain = 0;
            while (plain < rest.Length && rest[plain] is >= ' ' and not ('"' or '\\')) plain++;
            // Making room can empty the buffer, so the length is read after it.
            int written = Encoding.UTF8.GetBytes(rest[..plain], Room(Encoding.UTF8.GetMaxByteCount(plain)));
            _length += written;
            if (plain == rest.Length) return Add("\""u8);
            char escaped = rest[plain];
            switch (escaped)
            {
                case '"': Add("\\\""u8); break;
                case '\\': Add("\\\\"u8); break;
                case '\n': Add("\\n"u8); break;
                case '\r': Add("\\r"u8); break;
                default: Add("\\u00"u8).AddHex((byte)escaped); break;
            }
            rest = rest[(plain + 1)..];
        }
    }

    /// <summary>Two hexadecimal digits.</summary>
    public ExportText AddHex(byte value)
        => Add([Digit(value >> 4), Digit(value & 15)]);

    private static byte Digit(int value) => (byte)(value < 10 ? '0' + value : 'a' + value - 10);

    private Span<byte> Room(int bytes)
    {
        if (bytes > _buffer.Length - _length)
        {
            Flush();
            if (bytes > _buffer.Length) _buffer = new byte[bytes];
        }
        return _buffer.AsSpan(_length);
    }

    public void Flush()
    {
        output.Write(_buffer.AsSpan(0, _length));
        _length = 0;
    }
}

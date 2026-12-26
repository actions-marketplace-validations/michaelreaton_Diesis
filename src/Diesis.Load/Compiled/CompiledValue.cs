// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Numerics;
using System.Text;

namespace Diesis.Load.Compiled;

/// <summary>
/// A value of Lean in a compiled module: a small number that is written in place of a pointer, or
/// an object at a place in one of the module's files.
/// </summary>
/// <remarks>
/// Whoever holds one knows that the object's header lies in the file. Everything else is checked
/// when it is asked for: that the object has the shape the caller expects, that it ends within
/// the file, and that what it points to stands before it. Lean writes an object after everything
/// it points to, so a chain of pointers ends, and no walk along them can go round.
/// </remarks>
internal readonly struct CompiledValue
{
    private const int ArrayTag = 246, BytesTag = 248, StringTag = 249, BigNumberTag = 250;
    private const int HeaderBytes = 8;

    private static readonly UTF8Encoding StrictUtf8 = new(encoderShouldEmitUTF8Identifier: false, throwOnInvalidBytes: true);

    private readonly CompiledModule _module;
    private readonly CompiledFile? _file;
    private readonly long _at;
    private readonly ulong _word;

    private CompiledValue(CompiledModule module, CompiledFile? file, long at, ulong word)
    {
        _module = module;
        _file = file;
        _at = at;
        _word = word;
    }

    public static CompiledValue OfNumber(CompiledModule module, ulong number) => new(module, null, 0, number);

    public static CompiledValue At(CompiledModule module, CompiledFile file, long at) => new(module, file, at, file.Word(at));

    public bool IsNumber => _file is null;

    /// <summary>The file and the place in it, which together say which object it is.</summary>
    public (CompiledFile File, long At) Place => (Object, _at);

    private CompiledFile Object => _file ?? throw _module.Damaged($"the number {_word} stands where an object is expected");

    /// <summary>Which constructor of its type made it.</summary>
    public int Tag => IsNumber ? (int)ulong.Min(_word, int.MaxValue) : (int)(_word >> 56);

    // The header is a reference count of 0 in 4 bytes, a size in 2, a count in 1 and the tag.
    private int CountByte => (byte)(_word >> 48);

    // Arrays, byte arrays and strings can carry a mark there that only matters to a running program.
    private int CountByteWithoutMark => CountByte & 0x7F;

    private int SizeField => (ushort)(_word >> 32);

    /// <summary>Checks that it is an object with this many pointers and then this many bytes.</summary>
    public void Expect(string what, int pointers, int bytes)
    {
        CompiledFile file = Object;
        int size = HeaderBytes + 8 * pointers + ((bytes + 7) & ~7);
        if ((uint)_word != 0 || CountByte != pointers || SizeField != size || Tag >= ArrayTag - 1)
            throw file.Damaged($"the object at byte {_at} is no {what}");
        if (size > file.Length - _at) throw file.Damaged($"the {what} at byte {_at} goes past the end");
    }

    /// <summary>The same, and that it was made by the constructor with this number.</summary>
    public void Expect(string what, int tag, int pointers, int bytes)
    {
        Expect(what, pointers, bytes);
        if (Tag != tag) throw Object.Damaged($"the object at byte {_at} is no {what}");
    }

    /// <summary>One of the values it points to. Its shape must have been checked.</summary>
    public CompiledValue Pointer(int number)
    {
        CompiledFile file = Object;
        return _module.Follow(file, _at, file.Word(_at + HeaderBytes + 8L * number));
    }

    /// <summary>The bytes after its pointers, as a word.</summary>
    public ulong Data() => Object.Word(_at + HeaderBytes + 8L * CountByte);

    /// <summary>One of the bytes after its pointers.</summary>
    public int DataByte(int number)
        => (byte)(Object.Word(_at + HeaderBytes + 8L * CountByte + (number & ~7)) >> (8 * (number & 7)));

    /// <summary>One of the bytes after its pointers, which must be a truth value.</summary>
    public bool Flag(int number) => DataByte(number) switch
    {
        0 => false,
        1 => true,
        int other => throw Object.Damaged($"the object at byte {_at} has the truth value {other}"),
    };

    /// <summary>The number that stands in place of a pointer.</summary>
    public ulong Number() => IsNumber ? _word : throw Object.Damaged($"the object at byte {_at} stands where a number is expected");

    /// <summary>A natural number that Lean keeps in place of a pointer, and that fits 32 bits.</summary>
    public uint Small(string what)
    {
        if (!IsNumber) throw Object.Damaged($"the object at byte {_at} stands where the {what} is expected");
        return _word <= uint.MaxValue ? (uint)_word : throw _module.Damaged($"{_word} is impossible as {what}");
    }

    /// <summary>A natural number of any size.</summary>
    public BigInteger Natural()
    {
        if (IsNumber) return _word;
        CompiledFile file = Object;
        if (file.Format == 5)
        {
            byte[] digits = ByteArray();
            return Checked(digits.Length > 0 && digits.Length % 8 == 0 ? digits : throw file.Damaged($"the natural number at byte {_at} has {digits.Length} bytes"));
        }
        // GMP's own record, after the header: limbs allocated, limbs used, and a pointer to them.
        if ((uint)_word != 0 || Tag != BigNumberTag || CountByte != 0 || file.Length - _at < 24)
            throw file.Damaged($"the object at byte {_at} is no natural number");
        int limbs = (int)(uint)(file.Word(_at + 8) >> 32);
        if (limbs <= 0 || file.Word(_at + 16) != file.BaseAddress + (ulong)_at + 24)
            throw file.Damaged($"the natural number at byte {_at} is not where its record says");
        return Checked(file.Bytes(_at + 24, 8L * limbs));
    }

    // Lean keeps anything smaller in place of a pointer, and writes no word too many.
    private BigInteger Checked(byte[] words)
    {
        var number = new BigInteger(words, isUnsigned: true);
        return number > long.MaxValue && words.AsSpan(words.Length - 8).ContainsAnyExcept((byte)0)
            ? number
            : throw Object.Damaged($"the natural number at byte {_at} is not written as Lean writes it");
    }

    /// <summary>The bytes of a string, without the zero that ends it.</summary>
    public byte[] Utf8(out string text)
    {
        CompiledFile file = Object;
        if ((uint)_word != 0 || Tag != StringTag || CountByteWithoutMark != 0 || file.Length - _at < 32)
            throw file.Damaged($"the object at byte {_at} is no string");
        ulong size = file.Word(_at + 8);
        if (size == 0 || size > (ulong)(file.Length - _at - 32) || file.Word(_at + 16) != size)
            throw file.Damaged($"the string at byte {_at} has an impossible size");
        byte[] bytes = file.Bytes(_at + 32, (long)size);
        if (bytes[^1] != 0) throw file.Damaged($"the string at byte {_at} does not end where it should");
        Array.Resize(ref bytes, bytes.Length - 1);
        try
        {
            text = StrictUtf8.GetString(bytes);
        }
        catch (DecoderFallbackException)
        {
            throw file.Damaged($"the string at byte {_at} is not UTF-8");
        }
        ulong characters = 0;
        foreach (byte b in bytes)
            if ((b & 0xC0) != 0x80) characters++;
        if (characters != file.Word(_at + 24)) throw file.Damaged($"the string at byte {_at} has another number of characters than it says");
        return bytes;
    }

    /// <summary>The bytes of an array of bytes.</summary>
    public byte[] ByteArray()
    {
        CompiledFile file = Object;
        if ((uint)_word != 0 || Tag != BytesTag || CountByteWithoutMark != 1 || file.Length - _at < 24)
            throw file.Damaged($"the object at byte {_at} is no array of bytes");
        ulong size = file.Word(_at + 8);
        if (size > (ulong)(file.Length - _at - 24)) throw file.Damaged($"the array of bytes at byte {_at} goes past the end");
        return file.Bytes(_at + 24, (long)size);
    }

    /// <summary>How many elements it has, for an array.</summary>
    public int ArrayLength()
    {
        CompiledFile file = Object;
        if ((uint)_word != 0 || Tag != ArrayTag || CountByteWithoutMark != 0 || file.Length - _at < 24)
            throw file.Damaged($"the object at byte {_at} is no array");
        ulong count = file.Word(_at + 8);
        return count <= (ulong)((file.Length - _at - 24) / 8)
            ? checked((int)count)
            : throw file.Damaged($"the array at byte {_at} goes past the end");
    }

    /// <summary>An element of an array whose length was asked for.</summary>
    public CompiledValue Element(int number)
    {
        CompiledFile file = Object;
        return _module.Follow(file, _at, file.Word(_at + 24 + 8L * number));
    }

    /// <summary>The elements of a list.</summary>
    public List<CompiledValue> List()
    {
        var elements = new List<CompiledValue>();
        CompiledValue rest = this;
        while (!rest.IsNumber)
        {
            rest.Expect("list", 1, 2, 0);
            elements.Add(rest.Pointer(0));
            rest = rest.Pointer(1);
        }
        return rest.Tag == 0 ? elements : throw _module.Damaged("a list does not end as a list does");
    }
}

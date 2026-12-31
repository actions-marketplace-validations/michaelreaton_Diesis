// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.Numerics;
using System.Runtime.CompilerServices;
using System.Text;

namespace Diesis.Second;

/// <summary>
/// Reads one line of JSON as Lean does: Lean/Data/Json/Parser.lean up to 4.37, and from 4.38 on
/// LeanExport/Scan/Scanner.lean, which knows whole numbers only. A value is an <see cref="Members"/>, a
/// List of values, a string, a BigInteger, a bool, null, or <see cref="NotNatural"/>.
/// </summary>
/// <param name="text">The line without its end.</param>
/// <param name="rules">The version of Lean whose rules apply: 36, 37 or 38.</param>
internal sealed class Json(byte[] text, int rules)
{
    /// <summary>Parser.lean, maxDepth, new in 4.37: how many lists and objects may lie in each other.</summary>
    private const int Deepest = 10_000;

    /// <summary>Parser.lean, exponent: a larger one makes the whole line unreadable.</summary>
    private const int LargestExponent = 100_000;

    private static readonly UTF8Encoding Utf8 = new(false, true);
    [ThreadStatic]
    private static object?[]? s_numbers;

    private readonly object?[] _small = s_numbers ??= new object?[1 << 16];
    private int _at;
    private int _depth;

    /// <summary>A number that is negative or has a part behind the point. The format has none where it matters.</summary>
    public static readonly object NotNatural = new();

    /// <summary>An object: its members in the order of the text.</summary>
    public sealed class Members : Dictionary<string, object?>
    {
        /// <summary>A key that is there more than once. Lean 4.38 minds that only where it reads the object.</summary>
        public string? Twice { get; set; }
    }

    /// <summary>The one value the line consists of.</summary>
    public object? Read()
    {
        object? value = Value();
        Space();
        return _at == text.Length ? value : throw Bad("text after the end of the value");
    }

    private RefusedException Bad(string what) => new($"not valid JSON at byte {_at}: {what}");

    private void Space()
    {
        while (_at < text.Length && text[_at] is (byte)' ' or (byte)'\t' or (byte)'\r' or (byte)'\n')
        {
            _at++;
        }
    }

    /// <summary>Takes the next byte that is not space if it is <paramref name="c"/>.</summary>
    private bool Take(char c)
    {
        Space();
        if (_at < text.Length && text[_at] == c)
        {
            _at++;
            return true;
        }

        return false;
    }

    private void Expect(char c)
    {
        if (!Take(c))
        {
            throw Bad($"'{c}' expected");
        }
    }

    private object? Value()
    {
        RuntimeHelpers.EnsureSufficientExecutionStack();
        Space();
        if (_at == text.Length)
        {
            throw Bad("a value expected");
        }

        switch ((char)text[_at])
        {
            case '{' or '[' when rules == 37 && _depth == Deepest:
                throw Bad($"nested deeper than {Deepest}");
            case char open and ('{' or '['):
                _depth++;
                object inner = open == '{' ? Object() : List();
                _depth--;
                return inner;
            case '"':
                return String();
            case 't':
                return Word("true", true);
            case 'f':
                return Word("false", false);
            case 'n':
                return Word("null", null);
            default:
                return Number();
        }
    }

    private object? Word(string word, object? value)
    {
        if (!text.AsSpan(_at).StartsWith(Encoding.ASCII.GetBytes(word)))
        {
            throw Bad("unknown word");
        }

        _at += word.Length;
        return value;
    }

    private Members Object()
    {
        Members members = [];
        Expect('{');
        if (Take('}'))
        {
            return members;
        }

        do
        {
            Space();
            string key = String();
            Expect(':');
            if (!members.TryAdd(key, Value()))
            {
                members.Twice = rules >= 38 ? key : throw Bad($"the key '{key}' occurs twice");
            }
        }
        while (Take(','));
        Expect('}');
        return members;
    }

    private List<object?> List()
    {
        List<object?> items = [];
        Expect('[');
        if (Take(']'))
        {
            return items;
        }

        do
        {
            items.Add(Value());
        }
        while (Take(','));
        Expect(']');
        return items;
    }

    private int Digits()
    {
        int from = _at;
        while (_at < text.Length && text[_at] is >= (byte)'0' and <= (byte)'9')
        {
            _at++;
        }

        return _at > from ? _at - from : throw Bad("a digit expected");
    }

    private BigInteger Digits(out int count)
    {
        int from = _at;
        count = Digits();
        return BigInteger.Parse(Encoding.ASCII.GetString(text, from, count), NumberStyles.None, CultureInfo.InvariantCulture);
    }

    /// <summary>
    /// Parser.lean, num: digits and how many of them stand behind the point, moved by the exponent. It is a natural number if
    /// none is left behind the point, whatever it is: <c>0.1e1</c> is 1, but <c>1.0</c> and <c>10e-1</c> are not.
    /// </summary>
    private object Number()
    {
        bool minus = text[_at] == '-';
        if (minus)
        {
            _at++;
        }

        int first = _at, length = Digits();
        if (length > 1 && text[first] == '0')
        {
            throw Bad("a number begins with 0");
        }

        bool plain = _at == text.Length || text[_at] is not ((byte)'.' or (byte)'e' or (byte)'E');
        if (!plain && rules >= 38)
        {
            throw Bad("a number with a point or an exponent");
        }

        if (plain && !minus && length <= 18)
        {
            // Nearly every number is an index. This is the same value without the general parser.
            long small = 0;
            foreach (byte digit in text.AsSpan(first, length))
            {
                small = (small * 10) + (digit - '0');
            }

            // The same numbers come again and again, and a new object for each is most of the reader's work for the collector.
            return small < _small.Length ? _small[small] ??= (BigInteger)small : (BigInteger)small;
        }

        _at = first;
        BigInteger value = Digits(out _), behind = 0;
        if (_at < text.Length && text[_at] == '.')
        {
            _at++;
            BigInteger part = Digits(out int count);
            value = (value * BigInteger.Pow(10, count)) + part;
            behind = count;
        }

        if (_at < text.Length && text[_at] is (byte)'e' or (byte)'E')
        {
            _at++;
            bool down = _at < text.Length && text[_at] == '-';
            if (down || (_at < text.Length && text[_at] == '+'))
            {
                _at++;
            }

            BigInteger places = Digits(out _);
            if (down)
            {
                behind += places;
            }
            else if (places > LargestExponent)
            {
                throw Bad($"an exponent above {LargestExponent}");
            }
            else
            {
                value *= BigInteger.Pow(10, (int)BigInteger.Max(places - behind, 0));
                behind = BigInteger.Max(behind - places, 0);
            }
        }

        return behind.IsZero && (!minus || value.IsZero) ? value : NotNatural;
    }

    private string String()
    {
        if (_at == text.Length || text[_at] != '"')
        {
            throw Bad("a string expected");
        }

        _at++;
        StringBuilder? result = null;
        while (true)
        {
            int from = _at;
            while (_at < text.Length && text[_at] >= 0x20 && text[_at] != '"' && text[_at] != '\\')
            {
                _at++;
            }

            string part;
            try
            {
                part = Utf8.GetString(text, from, _at - from);
            }
            catch (DecoderFallbackException)
            {
                throw Bad("a string is not UTF-8");
            }

            if (_at == text.Length || text[_at] < 0x20)
            {
                throw Bad("a string does not end or has a control character");
            }

            // Nearly every string has no escape, and is this one part.
            bool ends = text[_at++] == '"';
            if (ends && result is null)
            {
                return part;
            }

            (result ??= new()).Append(part);
            if (ends)
            {
                return result.ToString();
            }

            Escape(result);
        }
    }

    private void Escape(StringBuilder result)
    {
        char c = _at < text.Length ? (char)text[_at++] : throw Bad("an escape is cut off");
        int plain = "\"\\/bfnrt".IndexOf(c, StringComparison.Ordinal);
        if (plain >= 0)
        {
            result.Append("\"\\/\b\f\n\r\t"[plain]);
            return;
        }

        if (c != 'u')
        {
            throw Bad("unknown escape");
        }

        char first = Hex();
        if (!char.IsSurrogate(first))
        {
            result.Append(first);
            return;
        }

        int next = _at;
        if (char.IsHighSurrogate(first) && text.AsSpan(_at).StartsWith("\\u"u8))
        {
            _at += 2;
            char second = Hex();
            if (char.IsLowSurrogate(second))
            {
                result.Append(first).Append(second);
                return;
            }
        }

        // Parser.lean, escapedChar, puts this character there and goes on behind the half.
        _at = next;
        result.Append(rules < 38 ? '\uFFFD' : throw Bad("half of a surrogate pair"));
    }

    private char Hex()
    {
        int value = 0;
        for (int i = 0; i < 4; i++)
        {
            char c = _at < text.Length ? (char)text[_at++] : throw Bad("an escape is cut off");
            value = (value * 16) + (char.IsAsciiHexDigit(c) ? Convert.ToInt32(c.ToString(), 16) : throw Bad("four hexadecimal digits expected"));
        }

        return (char)value;
    }
}

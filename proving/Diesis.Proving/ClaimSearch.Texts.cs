// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;

namespace Diesis.Proving;

/// <summary>Texts for a search. By chance alone two of them are never equal, and none is one that the code asks for.</summary>
internal sealed partial class ClaimSearch
{
    /// <summary>The texts that stand in the code.</summary>
    private readonly List<string> _texts = [];

    /// <summary>Those that the inputs of this try have already.</summary>
    private readonly List<string> _made = [];

    /// <returns>A text, or <see cref="ModelRunner.NoText"/> for null.</returns>
    private object AnyText(int size)
    {
        if (_random.Next(10) == 0) return ModelRunner.NoText;
        List<string> known = _made.Count > 0 && (_texts.Count == 0 || _random.Next(2) == 0) ? _made : _texts;
        string text = _random.Next(8) switch
        {
            0 => "",
            <= 4 when known.Count > 0 => known[_random.Next(known.Count)],
            5 when known.Count > 0 => Neighbour(known[_random.Next(known.Count)]),
            _ => string.Concat(Enumerable.Range(0, _random.Next(size + 1)).Select(_ => AnyLetter())),
        };
        _made.Add(text);
        return text;
    }

    /// <summary>A text that differs from this one in one character, or has one more or one less.</summary>
    private string Neighbour(string text)
    {
        if (text.Length == 0) return AnyLetter().ToString();
        int at = _random.Next(text.Length);
        return _random.Next(4) switch
        {
            0 => text[..^1],
            1 => text + AnyLetter(),
            // A small letter for a capital one and the other way round.
            2 when char.IsAsciiLetter(text[at]) => string.Concat(text.AsSpan(0, at), ((char)(text[at] ^ ' ')).ToString(), text.AsSpan(at + 1)),
            _ => string.Concat(text.AsSpan(0, at), AnyLetter().ToString(), text.AsSpan(at + 1)),
        };
    }

    /// <summary>One character of 16 bits. Some of them are half of a letter, as in .NET.</summary>
    private char AnyLetter() => _random.Next(8) switch
    {
        0 when _numbers.Count > 0 && _numbers[_random.Next(_numbers.Count)] is var number && number <= char.MaxValue => (char)((int)number + _random.Next(-1, 2)),
        1 => (char)_random.Next(char.MaxValue + 1),
        2 => (char)_random.Next('0', '9' + 1),
        3 => " -./"[_random.Next(4)],
        4 or 5 => (char)_random.Next('A', 'Z' + 1),
        _ => (char)_random.Next('a', 'z' + 1),
    };

    private static IEnumerable<string> SimplerTexts(string text)
    {
        for (int count = text.Length; count > 0; count /= 2)
            for (int from = 0; from + count <= text.Length; from += count)
                yield return text.Remove(from, count);
        for (int i = 0; i < text.Length; i++)
            if (text[i] != 'a') yield return string.Concat(text.AsSpan(0, i), "a", text.AsSpan(i + 1));
    }
}

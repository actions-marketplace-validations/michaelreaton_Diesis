// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.Text;

namespace Diesis.Load.Compiled;

/// <summary>
/// The names read from compiled modules, one number for each. Two values have the same number
/// exactly when they are the same name, part by part.
/// </summary>
/// <remarks>
/// Lean keeps a hash with every name. It is computed again here for each name that is read, so
/// that a name with a damaged letter is noticed and a search by hash finds every name there is.
/// </remarks>
internal sealed class CompiledNames
{
    /// <summary>The number of the name without parts.</summary>
    public const int Anonymous = 0;

    private readonly List<(int Prefix, string? Text, ulong Number, ulong Hash)> _names = [(-1, null, 0, LeanHash.Nil)];
    private readonly Dictionary<(int Prefix, string Text), int> _byText = [];
    private readonly Dictionary<(int Prefix, ulong Number), int> _byNumber = [];
    private readonly ObjectNumbers _known = new();
    private readonly Stack<CompiledValue> _waiting = new();

    public int Count => _names.Count;

    public ulong HashOf(int name) => _names[name].Hash;

    /// <summary>The name without its last part, and that part: a text, or a number when the text is null.</summary>
    public (int Prefix, string? Text, ulong Number) Parts(int name)
    {
        (int prefix, string? text, ulong number, _) = _names[name];
        return (prefix, text, number);
    }

    /// <summary>The number of the name that a value of a compiled module is.</summary>
    public int Of(CompiledValue value)
    {
        int name;
        while (true)
        {
            if (value.IsNumber)
            {
                if (value.Tag != 0) value.Expect("name", 2, 8);
                name = Anonymous;
                break;
            }
            name = _known.Of(value) - 1;
            if (name >= 0) break;
            value.Expect("name", 2, 8);
            _waiting.Push(value);
            value = value.Pointer(0);
        }

        while (_waiting.TryPop(out value))
        {
            CompiledValue last = value.Pointer(1);
            switch (value.Tag)
            {
                case 1:
                    byte[] utf8 = last.Utf8(out string text);
                    name = Add(name, text, utf8);
                    break;
                case 2 when last.IsNumber:
                    name = Add(name, last.Number());
                    break;
                default:
                    value.Expect("name", 1, 2, 8);
                    throw new InvalidOperationException("A name has no such part.");
            }
            if (value.Data() != HashOf(name))
            {
                _waiting.Clear();
                throw value.Place.File.Damaged($"the name at byte {value.Place.At} has the hash of another name");
            }
            _known.Set(value, name + 1);
        }
        return name;
    }

    /// <summary>The number of a name whose parts are texts.</summary>
    public int Of(params ReadOnlySpan<string> parts)
    {
        int name = Anonymous;
        foreach (string part in parts) name = Add(name, part, Encoding.UTF8.GetBytes(part));
        return name;
    }

    private int Add(int prefix, string text, byte[] utf8)
    {
        if (_byText.TryGetValue((prefix, text), out int name)) return name;
        _names.Add((prefix, text, 0, LeanHash.Mix(HashOf(prefix), LeanHash.OfBytes(utf8))));
        return _byText[(prefix, text)] = _names.Count - 1;
    }

    private int Add(int prefix, ulong number)
    {
        if (_byNumber.TryGetValue((prefix, number), out int name)) return name;
        _names.Add((prefix, null, number, LeanHash.Mix(HashOf(prefix), number)));
        return _byNumber[(prefix, number)] = _names.Count - 1;
    }

    /// <summary>The parts of a name joined by dots, for a file path or a message. It does not say which name it is.</summary>
    public string Joined(int name, char separator)
    {
        var parts = new Stack<string>();
        for (; name != Anonymous; name = _names[name].Prefix)
            parts.Push(_names[name].Text ?? _names[name].Number.ToString(CultureInfo.InvariantCulture));
        return string.Join(separator, parts);
    }
}

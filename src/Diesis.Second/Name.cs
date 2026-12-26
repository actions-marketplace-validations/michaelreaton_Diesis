// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.Numerics;

namespace Diesis.Second;

/// <summary>A name (Init/Prelude.lean, Lean.Name). Equal names are the same object.</summary>
internal sealed class Name(Name? prefix, string? text, BigInteger number, int id)
{
    public Name? Prefix { get; } = prefix;
    public string? Text { get; } = text;
    public BigInteger Number { get; } = number;
    public int Id { get; } = id;

    public override int GetHashCode() => Id;

    public override string ToString()
    {
        if (Prefix is null)
        {
            return "[anonymous]";
        }

        string last = Text ?? Number.ToString(CultureInfo.InvariantCulture);
        return Prefix.Prefix is null ? last : Prefix + "." + last;
    }

    /// <summary>Whether this name begins with <paramref name="start"/> (util/name.cpp, is_prefix_of).</summary>
    public bool StartsWith(Name start)
    {
        for (Name? n = this; n is not null; n = n.Prefix)
        {
            if (n == start)
            {
                return true;
            }
        }

        return false;
    }
}

/// <summary>All names of one run.</summary>
internal sealed class Names
{
    private readonly Dictionary<(Name, string), Name> _texts = [];
    private readonly Dictionary<(Name, BigInteger), Name> _numbers = [];
    private int _count;

    public Names()
    {
        Anonymous = new Name(null, null, default, _count++);
    }

    public Name Anonymous { get; }

    public Name Str(Name prefix, string text)
    {
        if (!_texts.TryGetValue((prefix, text), out Name? n))
        {
            n = new Name(prefix, text, default, _count++);
            _texts.Add((prefix, text), n);
        }

        return n;
    }

    public Name Num(Name prefix, BigInteger number)
    {
        if (!_numbers.TryGetValue((prefix, number), out Name? n))
        {
            n = new Name(prefix, null, number, _count++);
            _numbers.Add((prefix, number), n);
        }

        return n;
    }

    /// <summary>The name a literal such as <c>Nat.succ</c> stands for.</summary>
    public Name Of(string dotted)
    {
        Name n = Anonymous;
        foreach (string part in dotted.Split('.'))
        {
            n = Str(n, part);
        }

        return n;
    }

    /// <summary>Init/Meta/Defs.lean, Name.appendIndexAfter: <c>rec</c> becomes <c>rec_1</c>.</summary>
    public Name AppendIndex(Name n, int index)
    {
        string suffix = "_" + index.ToString(CultureInfo.InvariantCulture);
        return n.Text is null ? Str(n, suffix) : Str(n.Prefix!, n.Text + suffix);
    }

    /// <summary>Init/Meta/Defs.lean, Name.replacePrefix.</summary>
    public Name ReplacePrefix(Name n, Name old, Name replacement)
    {
        if (n == old)
        {
            return replacement;
        }

        if (n.Prefix is null)
        {
            return n;
        }

        Name prefix = ReplacePrefix(n.Prefix, old, replacement);
        return n.Text is null ? Num(prefix, n.Number) : Str(prefix, n.Text);
    }

    /// <summary>All of <paramref name="names"/> with commas, for messages.</summary>
    public static string List(IEnumerable<Name> names) => string.Join(", ", names);
}

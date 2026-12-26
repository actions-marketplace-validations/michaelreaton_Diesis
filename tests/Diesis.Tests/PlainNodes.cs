// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;

namespace Diesis.Tests;

/// <summary>Terms made by hand, with the loose variables that the terms before them give.</summary>
internal static class PlainNodes
{
    /// <summary>In <see cref="Node.Reads"/>: a variable past the 63rd.</summary>
    internal const ulong Far = 1UL << 63;

    internal static Node Leaf(ExprKind kind, uint a, uint b = 0, uint c = 0) => new(kind, BinderInfo.Default, default, 0, 0, a, b, c);

    internal static Node Variable(uint index) => new(ExprKind.BVar, BinderInfo.Default, default, index + 1, index < 63 ? 1UL << (int)index : Far, index, 0, 0);

    /// <summary>A term over those in the list, which is not added to it.</summary>
    internal static Node Of(List<Node> terms, ExprKind kind, uint a, uint b = 0, uint c = 0, BinderInfo binder = BinderInfo.Default)
    {
        uint Loose(uint part) => terms[(int)part].LooseBVars;
        ulong Reads(uint part) => terms[(int)part].Reads;
        uint LooseUnder(uint part) => Math.Max(Loose(part), 1) - 1;
        // What a body reads besides its own variable, each one less. The last bit stays.
        ulong ReadsUnder(uint part) => LooseUnder(part) == 0 ? 0 : ((Reads(part) & ~Far) >> 1) | (Reads(part) & Far);
        return kind switch
        {
            ExprKind.BVar => Variable(a),
            ExprKind.App => new Node(kind, binder, default, Math.Max(Loose(a), Loose(b)), Reads(a) | Reads(b), a, b, c),
            ExprKind.Lam or ExprKind.ForallE => new Node(kind, binder, default, Math.Max(Loose(a), LooseUnder(b)), Reads(a) | ReadsUnder(b), a, b, c),
            ExprKind.LetE => new Node(kind, binder, default, Math.Max(Math.Max(Loose(a), Loose(b)), LooseUnder(c)), Reads(a) | Reads(b) | ReadsUnder(c), a, b, c),
            ExprKind.Proj => new Node(kind, binder, default, Loose(c), Reads(c), a, b, c),
            _ => new Node(kind, binder, default, 0, 0, a, b, c),
        };
    }

    internal static uint Add(List<Node> terms, ExprKind kind, uint a, uint b = 0, uint c = 0, BinderInfo binder = BinderInfo.Default)
    {
        terms.Add(Of(terms, kind, a, b, c, binder));
        return (uint)terms.Count - 1;
    }
}

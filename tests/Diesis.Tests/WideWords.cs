// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_V5
using System;
using System.Collections.Generic;
using System.Linq;
using System.Numerics;
using System.Reflection;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// A plain account of which loaded terms are copies of each other, with sets of any size and a
/// dictionary, and what the names of the terms past the thirtieth variable say beside it.
/// </summary>
internal sealed class WideWords
{
    private readonly record struct Key(uint Kind, uint X, uint Y, int First, BigInteger FirstRanks, int Second, BigInteger SecondRanks);

    private readonly Node[] _terms;

    /// <summary>The loose variables of each term, by the words of the terms alone.</summary>
    internal BigInteger[] Sets { get; }

    /// <summary>The first term of which each one is a copy.</summary>
    internal int[] First { get; }

    /// <summary>After <see cref="Near"/>: wide terms named by another one, those that could have been, those without a name, and those for whose set there was no room.</summary>
    internal int Copies, Missed, Unnamed, Wide, Full;

    internal WideWords(ReadOnlySpan<Node> terms)
    {
        _terms = terms.ToArray();
        Sets = new BigInteger[terms.Length];
        First = new int[terms.Length];
        var known = new Dictionary<Key, int>();
        for (int id = 0; id < _terms.Length; id++)
        {
            Node n = _terms[id];
            BigInteger own = n.Tag switch
            {
                ExprKind.BVar => BigInteger.One << (int)n.A,
                ExprKind.App => Sets[n.A] | Sets[n.B],
                ExprKind.Lam or ExprKind.ForallE => Sets[n.A] | (Sets[n.B] >> 1),
                ExprKind.LetE => Sets[n.A] | Sets[n.B] | (Sets[n.C] >> 1),
                ExprKind.Proj => Sets[n.C],
                _ => BigInteger.Zero,
            };
            Sets[id] = own;
            First[id] = id;
            uint kind = (uint)n.Tag | ((uint)n.Binder << 8);
            Key key;
            switch (n.Tag)
            {
                case ExprKind.App: key = new((uint)n.Tag, 0, 0, First[n.A], Ranks(Sets[n.A], own), First[n.B], Ranks(Sets[n.B], own)); break;
                case ExprKind.Lam or ExprKind.ForallE:
                    key = new(kind, 0, 0, First[n.A], Ranks(Sets[n.A], own), First[n.B], (Ranks(Sets[n.B] >> 1, own) << 1) | (Sets[n.B] & 1));
                    break;
                case ExprKind.Proj: key = new(kind, n.A, n.B, First[n.C], Ranks(Sets[n.C], own), 0, default); break;
                // Its ranks tell one variable from another, not its name.
                case ExprKind.BVar: First[id] = int.MaxValue; continue;
                default: continue;
            }
            if (!known.TryAdd(key, id)) First[id] = known[key];
        }
    }

    private static BigInteger Ranks(BigInteger part, BigInteger own)
    {
        if (part.IsZero) return part;
        BigInteger ranks = BigInteger.Zero, bit = BigInteger.One;
        if (own < ulong.MaxValue)
        {
            ulong all = (ulong)own, its = (ulong)part, small = 0;
            for (int rank = 0; all != 0; all &= all - 1, rank++)
                if ((its & all & (0 - all)) != 0) small |= 1UL << rank;
            return small;
        }
        for (long v = 0, end = own.GetBitLength(); v < end; v++)
        {
            if (((own >> (int)v) & 1).IsZero) continue;
            if (!((part >> (int)v) & 1).IsZero) ranks |= bit;
            bit <<= 1;
        }
        return ranks;
    }

    private static int Size(BigInteger set)
    {
        int count = 0;
        foreach (byte b in set.ToByteArray(isUnsigned: true)) count += BitOperations.PopCount((uint)b);
        return count;
    }

    /// <summary>
    /// Compares all that is said about the terms past the thirtieth variable, and returns the words
    /// as they would be if nothing were: such a term has its own id there, and only the others repeat.
    /// </summary>
    internal ulong[] Near(ulong[] words, ShapeNumbers.WideNames wide, bool named)
    {
        Copies = Missed = Unnamed = Wide = Full = 0;
        var near = words.AsSpan(0, _terms.Length).ToArray();
        var names = new uint[_terms.Length];
        // The sets past the 64th variable have as many words as the terms, and two each at least.
        long room = words.Length - 1;
        bool[] some = new bool[_terms.Length], byNear = new bool[_terms.Length], none = new bool[_terms.Length];
        for (int id = 0; id < near.Length; id++)
        {
            ulong word = near[id];
            uint low = (uint)word;
            Node n = _terms[id];
            if ((long)word >= 0)
            {
                names[id] = low & ShapeNumbers.Name;
                if (n.Tag != ExprKind.BVar && names[id] != id) some[names[id]] = byNear[names[id]] = true;
                continue;
            }
            Wide++;
            near[id] = ((word >> 32) << 32) | (uint)id;
            if (!named)
            {
                Assert.True(low == (uint)id, $"{id}, {n.Tag}: {word:x}");
                continue;
            }
            uint place = low & (ShapeNumbers.Named - 1);
            if ((low & ShapeNumbers.Named) == 0 || place >= (uint)wide.Count) Assert.Fail($"{id}, {n.Tag}: {word:x} is no place of {wide.Count}");
            // No name exactly where a part has none or where the ranks do not fit.
            bool open = n.Tag switch
            {
                ExprKind.App or ExprKind.Lam or ExprKind.ForallE => none[n.A] || none[n.B],
                ExprKind.LetE => none[n.A] || none[n.B] || none[n.C],
                ExprKind.Proj => none[n.C],
                _ => false,
            };
            if (!open && n.Tag is not (ExprKind.BVar or ExprKind.LetE)) open = Size(Sets[id]) > 63;
            none[id] = place == 0;
            bool far = n.LooseBVars > 64 || Sets[id] == ulong.MaxValue;
            long size = Math.Max((n.LooseBVars + 63) >> 6, 2);
            // Without room for a set there is no name. An application or a binder in one word needs none.
            bool full = size > room && (far || n.Tag is ExprKind.BVar or ExprKind.LetE or ExprKind.Proj || (n.Tag != ExprKind.App && _terms[n.B].LooseBVars > 64));
            if (full && none[id]) Full++;
            else if (open != none[id]) Assert.Fail($"{id}, {n.Tag}: {(open ? "no name" : "a name")} is expected, with {Size(Sets[id])} variables, and {word:x} found");
            if (none[id])
            {
                Unnamed++;
                if ((int)low < 0) Assert.Fail($"{id}, {n.Tag}: a term without a name is repeated");
                continue;
            }
            ShapeNumbers.WideName entry = wide.Entries[place];
            BigInteger set = entry.Support;
            if (entry.Support == ulong.MaxValue)
            {
                Assert.True(entry.Far != 0 || Sets[id].GetBitLength() <= 128, $"{id}, {n.Tag}: no set");
                set = BigInteger.Zero;
                int count = (int)((n.LooseBVars + 63) >> 6);
                for (int i = 0; i < count; i++) set |= (BigInteger)wide.Far[entry.Far + i] << (64 * i);
            }
            if (far) room -= size;
            if (set != Sets[id]) Assert.Fail($"{id}, {n.Tag}: {Sets[id]:x} is expected and {set:x} found");
            names[id] = entry.Name;
            if (n.Tag == ExprKind.BVar)
            {
                Assert.Equal(ShapeNumbers.Name, entry.Name);
                continue;
            }
            if (entry.Name != id)
            {
                Copies++;
                some[entry.Name] = true;
            }
            else if (First[id] != id) Missed++;
        }
        for (int id = 0; id < near.Length; id++)
        {
            Node n = _terms[id];
            bool wideOne = (long)near[id] < 0;
            if (n.Tag == ExprKind.BVar || (wideOne && (!named || none[id]))) continue;
            uint name = names[id];
            // A name is an earlier term, or this one, that has its own name, and of which it is a copy.
            if (name > (uint)id || First[name] != First[id] || names[name] != name)
                Assert.Fail($"{id}, {n.Tag}: named {name}, which is a copy of {(name < near.Length ? First[name] : -1)}, not of {First[id]}");
            bool repeated = (int)(uint)words[id] < 0;
            if (repeated != (some[id] || (wideOne && name != id))) Assert.Fail($"{id}, {n.Tag}: {words[id]:x}, repeated: {some[id]}");
            if (!wideOne) near[id] = (near[id] & ~(ulong)ShapeNumbers.Repeated) | (byNear[id] ? ShapeNumbers.Repeated : 0);
        }
        return near;
    }

    /// <summary>
    /// Gives the terms of an arena their words, whatever their number, and the wide ones their names, or
    /// not, as in the largest files, where there are fewer slots than terms.
    /// </summary>
    internal static void Give(ExprArena arena, bool named = true)
    {
        const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic;
        ReadOnlySpan<Node> terms = arena.LoadedNodes;
        ulong[] words = ShapeNumbers.Number(terms, [], 0, ShapeNumbers.SlotsFor(terms.Length) / (named ? 1 : 2), out ShapeNumbers.WideNames wide);
        typeof(ExprArena).GetField("_shapeNumbers", Hidden)!.SetValue(arena, words);
        typeof(ExprArena).GetField("_wideNames", Hidden)!.SetValue(arena, wide);
    }
}
#endif

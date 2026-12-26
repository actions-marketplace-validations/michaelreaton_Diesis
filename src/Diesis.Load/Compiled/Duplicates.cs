// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;

namespace Diesis.Load.Compiled;

/// <summary>
/// Whether two modules that declare the same name state the same theorem. Lean makes some
/// theorems about a definition where they are first needed, so two modules can each have one, and
/// then it does not matter whose proof is taken. Anything else with two declarations is ambiguous.
/// </summary>
internal static class Duplicates
{
    /// <exception cref="CompiledClashException">They do not.</exception>
    public static void Require(CompiledLibrary library, int name, CompiledModule one, int inOne, CompiledModule other, int inOther)
    {
        var x = new CompiledConstant(one.Constant(inOne));
        var y = new CompiledConstant(other.Constant(inOther));
        if (x.Kind == CompiledKind.Theorem && y.Kind == CompiledKind.Theorem
            && SameNames(library.Names, x.LevelParameters, y.LevelParameters) && SameNames(library.Names, x.All, y.All)
            && SameTerm(library.Names, x.Type, y.Type))
            return;
        throw new CompiledClashException(one, other, library.Names.Joined(name, '.'));
    }

    private static bool SameNames(CompiledNames names, List<CompiledValue> xs, List<CompiledValue> ys)
    {
        if (xs.Count != ys.Count) return false;
        for (int i = 0; i < xs.Count; i++)
            if (names.Of(xs[i]) != names.Of(ys[i])) return false;
        return true;
    }

    private static bool SameTerm(CompiledNames names, CompiledValue one, CompiledValue other)
    {
        var seen = new HashSet<((CompiledFile, long), (CompiledFile, long))>();
        var waiting = new Stack<(CompiledValue, CompiledValue)>();
        waiting.Push((one, other));
        while (waiting.TryPop(out (CompiledValue, CompiledValue) pair))
        {
            CompiledValue x = CompiledTerm.Bare(pair.Item1, out int kind), y = CompiledTerm.Bare(pair.Item2, out int otherKind);
            if (kind != otherKind) return false;
            if (!seen.Add((x.Place, y.Place))) continue;
            (int first, int count) = CompiledTerm.Subterms(kind);
            for (int i = 0; i < count; i++) waiting.Push((x.Pointer(first + i), y.Pointer(first + i)));
            bool same = kind switch
            {
                CompiledTerm.BoundVariable => x.Pointer(0).Natural() == y.Pointer(0).Natural(),
                CompiledTerm.Sort => SameLevel(names, x.Pointer(0), y.Pointer(0)),
                CompiledTerm.Constant => names.Of(x.Pointer(0)) == names.Of(y.Pointer(0)) && SameLevels(names, x.Pointer(1).List(), y.Pointer(1).List()),
                CompiledTerm.Literal => SameLiteral(x.Pointer(0), y.Pointer(0)),
                CompiledTerm.Projection => names.Of(x.Pointer(0)) == names.Of(y.Pointer(0)) && x.Pointer(1).Natural() == y.Pointer(1).Natural(),
                _ => true,
            };
            if (!same) return false;
        }
        return true;
    }

    private static bool SameLiteral(CompiledValue x, CompiledValue y)
    {
        x.Expect("literal", 1, 0);
        y.Expect("literal", 1, 0);
        return x.Tag == y.Tag && x.Tag switch
        {
            0 => x.Pointer(0).Natural() == y.Pointer(0).Natural(),
            1 => x.Pointer(0).Utf8(out _).AsSpan().SequenceEqual(y.Pointer(0).Utf8(out _)),
            _ => x.Pointer(0).ByteArray().AsSpan().SequenceEqual(y.Pointer(0).ByteArray()),
        };
    }

    private static bool SameLevels(CompiledNames names, List<CompiledValue> xs, List<CompiledValue> ys)
    {
        if (xs.Count != ys.Count) return false;
        for (int i = 0; i < xs.Count; i++)
            if (!SameLevel(names, xs[i], ys[i])) return false;
        return true;
    }

    private static bool SameLevel(CompiledNames names, CompiledValue one, CompiledValue other)
    {
        var seen = new HashSet<((CompiledFile, long), (CompiledFile, long))>();
        var waiting = new Stack<(CompiledValue, CompiledValue)>();
        waiting.Push((one, other));
        while (waiting.TryPop(out (CompiledValue X, CompiledValue Y) pair))
        {
            int kind = CompiledLevel.KindOf(pair.X);
            if (kind != CompiledLevel.KindOf(pair.Y)) return false;
            if (kind == CompiledLevel.Zero || !seen.Add((pair.X.Place, pair.Y.Place))) continue;
            if (kind == CompiledLevel.Parameter)
            {
                if (names.Of(pair.X.Pointer(0)) != names.Of(pair.Y.Pointer(0))) return false;
                continue;
            }
            for (int i = 0; i < CompiledLevel.Sublevels(kind); i++) waiting.Push((pair.X.Pointer(i), pair.Y.Pointer(i)));
        }
        return true;
    }
}

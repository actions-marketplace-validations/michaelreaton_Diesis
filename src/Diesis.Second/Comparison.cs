// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;

namespace Diesis.Second;

/// <summary>Whether the file states a constant as the kernel makes it (Lean/Replay.lean, the comparisons with ==).</summary>
internal static class Comparison
{
    /// <param name="unsure">Whether the kernel made it under an assumption, so that a difference proves nothing.</param>
    /// <param name="levelsUnsure">
    /// Whether levels in it come from a substitution. Lean compares levels as they are written, and that is
    /// not always known here (<see cref="Levels.Spellings"/>).
    /// </param>
    public static void MustMatch(Levels levels, Constant stated, Constant made, bool unsure, bool levelsUnsure)
    {
        if (Differs(stated, made) is not string what)
        {
            return;
        }

        if (unsure)
        {
            throw new CannotFinishException($"'{made.Name}' differs in {what}, perhaps because of names of binders, which are not kept here");
        }

        if (levelsUnsure && made is Recursor && Same(levels, stated.Type, made.Type) && RulesMatch(levels, stated, made))
        {
            throw new CannotFinishException($"'{made.Name}' differs only in how universe levels are written, and Lean may write them so");
        }

        throw new RefusedException($"'{made.Name}' differs in {what} from what its declaration gives");
    }

    /// <summary>In what a constant differs from another, or null.</summary>
    public static string? Differs(Constant a, Constant b)
    {
        if (a.GetType() != b.GetType())
        {
            return "kind";
        }

        if (!a.Params.SequenceEqual(b.Params))
        {
            return "universe parameters";
        }

        if (a.Type != b.Type)
        {
            return "type";
        }

        return (a, b) switch
        {
            (Quotient x, Quotient y) => x.Role != y.Role ? "role" : null,
            (Constructor x, Constructor y) =>
                (x.Inductive, x.Index, x.NumParams, x.NumFields) != (y.Inductive, y.Index, y.NumParams, y.NumFields) ? "numbers" : null,
            (Inductive x, Inductive y) => Differs(x, y),
            (Recursor x, Recursor y) => Numbers(x, y) ?? (x.Rules.SequenceEqual(y.Rules) ? null : "rules"),
            _ => null,
        };
    }

    private static string? Differs(Inductive x, Inductive y)
    {
        if (!x.All.SequenceEqual(y.All) || !x.Constructors.SequenceEqual(y.Constructors))
        {
            return "mutual types or constructors";
        }

        if ((x.NumParams, x.NumIndices, x.NumNested) != (y.NumParams, y.NumIndices, y.NumNested))
        {
            return "numbers";
        }

        return (x.IsRecursive, x.IsReflexive, x.IsImpredicative, x.IsK, x.HasProjections, x.HasEta, x.HasLargeElim)
            != (y.IsRecursive, y.IsReflexive, y.IsImpredicative, y.IsK, y.HasProjections, y.HasEta, y.HasLargeElim) ? "flags" : null;
    }

    private static string? Numbers(Recursor x, Recursor y) =>
        !x.All.SequenceEqual(y.All)
        || (x.NumParams, x.NumIndices, x.NumMotives, x.NumMinors, x.IsK) != (y.NumParams, y.NumIndices, y.NumMotives, y.NumMinors, y.IsK)
            ? "numbers" : null;

    private static bool RulesMatch(Levels levels, Constant a, Constant b) =>
        a is Recursor x && b is Recursor y && x.Params.SequenceEqual(y.Params) && Numbers(x, y) is null && x.Rules.Length == y.Rules.Length
        && x.Rules.Zip(y.Rules).All(p => p.First.Constructor == p.Second.Constructor && p.First.NumFields == p.Second.NumFields
            && Same(levels, p.First.Value, p.Second.Value));

    /// <summary>Whether two terms are the same but for levels that Lean may have written as in the first one.</summary>
    private static bool Same(Levels levels, Expr a, Expr b)
    {
        Dictionary<Level, Level[]> spellings = [];
        bool MayBe(Level stated, Level made) => stated == made || levels.Spellings(made, spellings).Contains(stated);
        HashSet<(Expr, Expr)> seen = [];
        Stack<(Expr?, Expr?)> open = new([(a, b)]);
        while (open.TryPop(out (Expr? X, Expr? Y) next))
        {
            (Expr? x, Expr? y) = next;
            if (x == y || (x is not null && y is not null && !seen.Add((x, y))))
            {
                continue;
            }

            if (x is null || y is null || x.Kind != y.Kind || x.Name != y.Name || x.Index != y.Index || !Equals(x.Data, y.Data)
                || x.Levels.Length != y.Levels.Length || !x.Levels.Zip(y.Levels).All(p => MayBe(p.First, p.Second))
                || (x.Level is not null && !MayBe(x.Level, y.Level)))
            {
                return false;
            }

            open.Push((x.A, y.A));
            open.Push((x.B, y.B));
            open.Push((x.C, y.C));
        }

        return true;
    }
}

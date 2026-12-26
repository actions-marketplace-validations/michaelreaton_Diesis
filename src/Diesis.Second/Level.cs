// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;

namespace Diesis.Second;

/// <summary>The kinds of a universe level, in the order of kernel/level.h.</summary>
internal enum LevelKind
{
    Zero,
    Succ,
    Max,
    IMax,
    Param,
}

/// <summary>A universe level (kernel/level.h). Equal levels are the same object.</summary>
internal sealed class Level(LevelKind kind, Level? a, Level? b, Name? param, int id)
{
    public LevelKind Kind { get; } = kind;

    /// <summary>The argument of a successor, or the left side of a maximum.</summary>
    public Level A => a!;

    /// <summary>The right side of a maximum.</summary>
    public Level B => b!;

    public Name Param => param!;

    public int Id { get; } = id;

    public int Depth { get; } = Math.Max(a?.Depth ?? -1, b?.Depth ?? -1) + 1;

    public bool HasParam { get; } = param is not null || (a?.HasParam ?? false) || (b?.HasParam ?? false);

    public override int GetHashCode() => Id;

    public override string ToString() => Kind switch
    {
        LevelKind.Zero => "0",
        LevelKind.Succ => "(" + A + "+1)",
        LevelKind.Max => "(max " + A + " " + B + ")",
        LevelKind.IMax => "(imax " + A + " " + B + ")",
        _ => Param.ToString(),
    };
}

/// <summary>All levels of one run, with the operations of kernel/level.cpp and Lean/Level.lean.</summary>
internal sealed class Levels
{
    private readonly Dictionary<(LevelKind, Level?, Level?, Name?), Level> _all = [];
    private readonly Dictionary<Level, Dictionary<string, Node>> _canonical = [];
    private readonly Dictionary<Level, Level> _normal = [];
    private readonly HashSet<Level> _kept = [];
    private readonly bool _complete;
    private readonly Action _pause;

    /// <param name="complete">
    /// Whether levels are compared as from Lean 4.38 on, by a canonical form that decides every
    /// case. Earlier versions compare a normal form that misses some equations.
    /// </param>
    /// <param name="pause">Called now and then, because comparing levels can take very long.</param>
    public Levels(bool complete, Action pause)
    {
        _complete = complete;
        _pause = pause;
        Zero = Make(LevelKind.Zero, null, null, null);
        One = Succ(Zero);
    }

    public Level Zero { get; }

    public Level One { get; }

    private Level Make(LevelKind kind, Level? a, Level? b, Name? param)
    {
        if (!_all.TryGetValue((kind, a, b, param), out Level? l))
        {
            l = new Level(kind, a, b, param, _all.Count);
            _all.Add((kind, a, b, param), l);
        }

        return l;
    }

    public Level Succ(Level l) => Make(LevelKind.Succ, l, null, null);

    public Level Param(Name name) => Make(LevelKind.Param, null, null, name);

    /// <summary>A maximum exactly as written in the file.</summary>
    public Level RawMax(Level a, Level b) => Make(LevelKind.Max, a, b, null);

    /// <summary>An impredicative maximum exactly as written in the file.</summary>
    public Level RawIMax(Level a, Level b) => Make(LevelKind.IMax, a, b, null);

    /// <summary>level.cpp, is_explicit.</summary>
    private static bool IsExplicit(Level l) => Base(l).Kind == LevelKind.Zero;

    /// <summary>level.cpp, to_offset: the level under all successors.</summary>
    private static Level Base(Level l)
    {
        while (l.Kind == LevelKind.Succ)
        {
            l = l.A;
        }

        return l;
    }

    private static int Offset(Level l) => l.Depth - Base(l).Depth;

    /// <summary>level.cpp, mk_max. The simplifications are visible in generated recursors.</summary>
    public Level Max(Level a, Level b)
    {
        if (IsExplicit(a) && IsExplicit(b))
        {
            return a.Depth >= b.Depth ? a : b;
        }

        if (a == b || b.Kind == LevelKind.Zero)
        {
            return a;
        }

        if (a.Kind == LevelKind.Zero || (b.Kind == LevelKind.Max && (b.A == a || b.B == a)))
        {
            return b;
        }

        if (a.Kind == LevelKind.Max && (a.A == b || a.B == b))
        {
            return a;
        }

        return Base(a) == Base(b) ? (Offset(a) > Offset(b) ? a : b) : RawMax(a, b);
    }

    /// <summary>level.cpp, mk_imax.</summary>
    public Level IMax(Level a, Level b)
    {
        if (IsNotZero(b))
        {
            return Max(a, b);
        }

        if (b.Kind == LevelKind.Zero || a.Kind == LevelKind.Zero || a == One || a == b)
        {
            return b;
        }

        return RawIMax(a, b);
    }

    /// <summary>level.cpp, is_not_zero: no assignment of the parameters makes it zero.</summary>
    public static bool IsNotZero(Level l) => l.Kind switch
    {
        LevelKind.Succ => true,
        LevelKind.Max => IsNotZero(l.A) || IsNotZero(l.B),
        LevelKind.IMax => IsNotZero(l.B),
        _ => false,
    };

    /// <summary>level.cpp, normalizes_to_zero: every assignment of the parameters makes it zero.</summary>
    public static bool IsZero(Level l) => l.Kind switch
    {
        LevelKind.Zero => true,
        LevelKind.Max => IsZero(l.A) && IsZero(l.B),
        LevelKind.IMax => IsZero(l.B),
        _ => false,
    };

    /// <summary>level.cpp, get_undef_param: a parameter that is not declared, or null.</summary>
    public static Name? UndeclaredParam(Level l, Name[] declared)
    {
        if (!l.HasParam)
        {
            return null;
        }

        return l.Kind switch
        {
            LevelKind.Param => Array.IndexOf(declared, l.Param) < 0 ? l.Param : null,
            LevelKind.Succ => UndeclaredParam(l.A, declared),
            _ => UndeclaredParam(l.A, declared) ?? UndeclaredParam(l.B, declared),
        };
    }

    /// <summary>level.cpp, instantiate: values for parameters.</summary>
    public Level Substitute(Level l, Name[] names, Level[] values)
    {
        if (!l.HasParam)
        {
            return l;
        }

        switch (l.Kind)
        {
            case LevelKind.Param:
                int at = Array.IndexOf(names, l.Param);
                return at < 0 ? l : values[at];
            case LevelKind.Succ:
                return Succ(Substitute(l.A, names, values));
            default:
                Level a = Substitute(l.A, names, values);
                Level b = Substitute(l.B, names, values);
                Level made = l.Kind == LevelKind.Max ? Max(a, b) : IMax(a, b);
                if (a != l.A || b != l.B)
                {
                    return made;
                }

                if (made != l)
                {
                    _kept.Add(l);
                }

                return l;
        }
    }

    /// <summary>
    /// All that Lean may have written where <see cref="Substitute"/> gave a level. level.cpp, update_max,
    /// simplifies a maximum unless both sides are the same objects in memory as before, and that is not known here.
    /// </summary>
    public Level[] Spellings(Level l, Dictionary<Level, Level[]> known)
    {
        if (known.TryGetValue(l, out Level[]? all))
        {
            return all;
        }

        _pause();
        all = l.Kind switch
        {
            LevelKind.Succ => Array.ConvertAll(Spellings(l.A, known), Succ),
            LevelKind.Max or LevelKind.IMax =>
            [
                .. (from a in Spellings(l.A, known)
                    from b in Spellings(l.B, known)
                    let made = l.Kind == LevelKind.Max ? Max(a, b) : IMax(a, b)
                    from x in a != l.A || b != l.B ? new[] { made } : _kept.Contains(l) ? [l, made] : [l]
                    select x).Distinct(),
            ],
            _ => [l],
        };
        known.Add(l, all);
        return all;
    }

    /// <summary>Whether two levels are equal for every assignment (level.cpp, is_equivalent).</summary>
    public bool Equal(Level a, Level b)
    {
        if (a == b)
        {
            return true;
        }

        // The canonical form takes exponential time on some levels, so 4.38 asks for it last too.
        if (Normalize(a) == Normalize(b) || !_complete)
        {
            return Normalize(a) == Normalize(b);
        }

        Dictionary<string, Node> x = Canonical(a), y = Canonical(b);
        return x.Count == y.Count && x.All(p => y.TryGetValue(p.Key, out Node? n) && p.Value.Equals(n));
    }

    public bool Equal(Level[] a, Level[] b)
    {
        for (int i = 0; i < a.Length && i < b.Length; i++)
        {
            if (!Equal(a[i], b[i]))
            {
                return false;
            }
        }

        return a.Length == b.Length;
    }

    /// <summary>Whether a is at least b for every assignment (level.cpp, is_geq).</summary>
    public bool AtLeast(Level a, Level b) =>
        IsAbove(a, b) || (_complete && LessOrEqual(Canonical(b), Canonical(a)));

    // The comparison up to Lean 4.37: level.cpp of that version, is_norm_lt, normalize, is_geq_core.
    private bool IsAbove(Level a, Level b) => AtLeastNormal(Normalize(a), Normalize(b));

    private static int CompareNormal(Level a, Level b)
    {
        if (a == b)
        {
            return 0;
        }

        Level x = Base(a), y = Base(b);
        if (x == y)
        {
            return Offset(a).CompareTo(Offset(b));
        }

        if (x.Kind != y.Kind)
        {
            return x.Kind.CompareTo(y.Kind);
        }

        if (x.Kind == LevelKind.Param)
        {
            // Lean orders by name. Any fixed order puts equal arguments side by side.
            return x.Param.Id.CompareTo(y.Param.Id);
        }

        return x.A != y.A ? CompareNormal(x.A, y.A) : CompareNormal(x.B, y.B);
    }

    private static void MaxArguments(Level l, List<Level> into)
    {
        if (l.Kind == LevelKind.Max)
        {
            MaxArguments(l.A, into);
            MaxArguments(l.B, into);
        }
        else
        {
            into.Add(l);
        }
    }

    private Level Raise(Level l, int by)
    {
        for (; by > 0; by--)
        {
            l = Succ(l);
        }

        return l;
    }

    private Level Normalize(Level l)
    {
        if (!_normal.TryGetValue(l, out Level? n))
        {
            _pause();
            n = NormalizeNew(l);
            _normal.Add(l, n);
        }

        return n;
    }

    private Level NormalizeNew(Level l)
    {
        Level r = Base(l);
        int offset = Offset(l);
        if (r.Kind == LevelKind.IMax)
        {
            return Raise(IMax(Normalize(r.A), Normalize(r.B)), offset);
        }

        if (r.Kind != LevelKind.Max)
        {
            return l;
        }

        List<Level> parts = [], sorted = [], kept = [];
        MaxArguments(r, parts);
        foreach (Level part in parts)
        {
            MaxArguments(Normalize(part), sorted);
        }

        sorted.Sort(CompareNormal);
        int first = 0;
        if (IsExplicit(sorted[0]))
        {
            // Only the largest numeral counts, and none if another argument is at least as large.
            while (first + 1 < sorted.Count && IsExplicit(sorted[first + 1]))
            {
                first++;
            }

            int numeral = Offset(sorted[first]);
            if (sorted.Skip(first + 1).Any(x => Offset(x) >= numeral))
            {
                first++;
            }
        }

        foreach (Level part in sorted.Skip(first))
        {
            if (kept.Count > 0 && Base(kept[^1]) == Base(part))
            {
                kept[^1] = part;
            }
            else
            {
                kept.Add(part);
            }
        }

        Level result = Raise(kept[^1], offset);
        for (int i = kept.Count - 2; i >= 0; i--)
        {
            result = Max(Raise(kept[i], offset), result);
        }

        return result;
    }

    private bool AtLeastNormal(Level a, Level b)
    {
        if (a == b || b.Kind == LevelKind.Zero)
        {
            return true;
        }

        if (b.Kind == LevelKind.Max)
        {
            return IsAbove(a, b.A) && IsAbove(a, b.B);
        }

        if (a.Kind == LevelKind.Max && (IsAbove(a.A, b) || IsAbove(a.B, b)))
        {
            return true;
        }

        if (b.Kind == LevelKind.IMax)
        {
            return IsAbove(a, b.A) && IsAbove(a, b.B);
        }

        if (a.Kind == LevelKind.IMax)
        {
            return IsAbove(a.B, b);
        }

        Level x = Base(a), y = Base(b);
        if (x == y || y.Kind == LevelKind.Zero)
        {
            return Offset(a) >= Offset(b);
        }

        return Offset(a) == Offset(b) && Offset(a) > 0 && IsAbove(x, y);
    }

    /// <summary>
    /// Lean/Level.lean, Canonical.Node: what a level is at least once all parameters of
    /// <paramref name="path"/> are positive, a constant and parameters with offsets.
    /// </summary>
    private sealed class Node(int[] path) : IEquatable<Node>
    {
        public int[] Path { get; } = path;
        public int Constant { get; set; }
        public SortedDictionary<int, int> Offsets { get; init; } = [];

        public bool IsEmpty => Constant == 0 && Offsets.Count == 0;

        public Node Copy() => new(Path) { Constant = Constant, Offsets = new(Offsets) };

        public bool Equals(Node? other) =>
            other is not null && Constant == other.Constant && Offsets.SequenceEqual(other.Offsets);

        public override bool Equals(object? obj) => Equals(obj as Node);

        public override int GetHashCode() => HashCode.Combine(Constant, Offsets.Count);

        /// <summary>Canonical.Node.subsumeBy: takes away what <paramref name="other"/> already gives.</summary>
        public void RemoveCoveredBy(Node other, bool same)
        {
            int largest = other.Offsets.Count == 0 ? -1 : other.Offsets.Values.Max();
            bool keep = Constant == 0 || ((same || Constant > other.Constant) && Constant > largest + 1);
            if (!keep)
            {
                Constant = 0;
            }

            if (!same)
            {
                foreach ((int variable, int offset) in other.Offsets)
                {
                    if (Offsets.TryGetValue(variable, out int own) && own <= offset)
                    {
                        Offsets.Remove(variable);
                    }
                }
            }
        }
    }

    private static string Key(int[] path) =>
        string.Join(',', path.Select(i => i.ToString(CultureInfo.InvariantCulture)));

    private static Node At(Dictionary<string, Node> map, int[] path)
    {
        string key = Key(path);
        if (!map.TryGetValue(key, out Node? n))
        {
            map.Add(key, n = new Node(path));
        }

        return n;
    }

    private static void AddConstant(Dictionary<string, Node> map, int k, int[] path)
    {
        if (k > 1 || (k == 1 && path.Length == 0))
        {
            Node n = At(map, path);
            n.Constant = Math.Max(k, n.Constant);
        }
    }

    private static void AddVariable(Dictionary<string, Node> map, int variable, int k, int[] path)
    {
        Node n = At(map, path);
        n.Offsets[variable] = n.Offsets.TryGetValue(variable, out int old) ? Math.Max(old, k) : k;
    }

    /// <summary>Canonical.normalizeAux.</summary>
    private void Split(Level l, int[] path, int k, Dictionary<string, Node> map)
    {
        _pause();
        switch (l.Kind)
        {
            case LevelKind.Zero:
                AddConstant(map, k, path);
                return;
            case LevelKind.Succ:
                Split(l.A, path, k + 1, map);
                return;
            case LevelKind.Max:
                Split(l.A, path, k, map);
                Split(l.B, path, k, map);
                return;
            case LevelKind.Param:
                SplitParam(null, l.Param.Id, path, k, map);
                return;
        }

        Level u = l.A, v = l.B;
        switch (v.Kind)
        {
            case LevelKind.Zero:
                AddConstant(map, k, path);
                return;
            case LevelKind.Succ:
                Split(u, path, k, map);
                Split(v.A, path, k + 1, map);
                return;
            case LevelKind.Max:
                Split(RawIMax(u, v.A), path, k, map);
                Split(RawIMax(u, v.B), path, k, map);
                return;
            case LevelKind.IMax:
                // Lean takes max (imax u w) (imax v w) for imax u (imax v w), which visits w twice and
                // so takes exponential time on a chain. This is the same level.
                Split(RawIMax(RawMax(u, v.A), v.B), path, k, map);
                return;
            default:
                SplitParam(u, v.Param.Id, path, k, map);
                return;
        }
    }

    private void SplitParam(Level? guarded, int variable, int[] path, int k, Dictionary<string, Node> map)
    {
        if (Array.BinarySearch(path, variable) < 0)
        {
            int[] longer = [.. path, variable];
            Array.Sort(longer);
            AddConstant(map, k, path);
            AddVariable(map, variable, k, longer);
            path = longer;
        }
        else if (k != 0)
        {
            AddVariable(map, variable, k, path);
        }

        if (guarded is not null)
        {
            Split(guarded, path, k, map);
        }
    }

    private static bool IsSubset(int[] a, int[] b) => a.All(x => Array.BinarySearch(b, x) >= 0);

    /// <summary>Canonical.normalize, with Canonical.NormLevel.subsumption.</summary>
    private Dictionary<string, Node> Canonical(Level l)
    {
        if (_canonical.TryGetValue(l, out Dictionary<string, Node>? map))
        {
            return map;
        }

        map = [];
        Split(l, [], 0, map);
        foreach ((string key, Node n) in map.ToArray())
        {
            Node left = n.Copy();
            foreach (Node other in map.Values)
            {
                if (IsSubset(other.Path, n.Path))
                {
                    left.RemoveCoveredBy(other, other.Path.Length == n.Path.Length);
                }
            }

            if (left.IsEmpty)
            {
                map.Remove(key);
            }
            else
            {
                map[key] = left;
            }
        }

        _canonical.Add(l, map);
        return map;
    }

    /// <summary>Canonical.NormLevel.le.</summary>
    private static bool LessOrEqual(Dictionary<string, Node> a, Dictionary<string, Node> b)
    {
        foreach (Node n in a.Values)
        {
            Node left = n.Copy();
            foreach (Node other in b.Values)
            {
                if (IsSubset(other.Path, n.Path))
                {
                    left.RemoveCoveredBy(other, false);
                }
            }

            if (!left.IsEmpty)
            {
                return false;
            }
        }

        return true;
    }
}

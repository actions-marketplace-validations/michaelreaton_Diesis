// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Numerics;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;

namespace Diesis.Second;

/// <summary>
/// All terms of one run, and the operations on them (kernel/instantiate.cpp, abstract.cpp,
/// local_ctx.cpp, replace_fn.cpp).
/// </summary>
/// <param name="names">The names.</param>
/// <param name="levels">The levels.</param>
/// <param name="pause">Called for each part that is rewritten, because a term can be very large.</param>
internal sealed class Terms(Names names, Levels levels, Action pause)
{
    private readonly HashSet<Expr> _kept = new(new SameParts());
    private readonly HashSet<Expr> _passing = new(new SameParts());
    private HashSet<Expr>.AlternateLookup<Application>? _keptApplications, _passingApplications;
    private int _variables;

    public Names Names { get; } = names;

    public Levels Levels { get; } = levels;

    /// <summary>
    /// Whether new terms last for the whole run or until <see cref="Forget"/>. A lasting term has
    /// only lasting parts, so this may be true only while terms are read or copied by <see cref="Keep"/>.
    /// </summary>
    public bool Keeping { get; set; } = true;

    /// <summary>Drops the terms that only the last declaration needed.</summary>
    public void Forget()
    {
        _passing.Clear();
        _passing.TrimExcess();
    }

    private Expr Unique(Expr e)
    {
        e.Finish();

        // A term with a part that does not last is not among those that do.
        bool mayLast = (e.A is null || e.A.Lasts) && (e.B is null || e.B.Lasts) && (e.C is null || e.C.Lasts);
        if ((mayLast && _kept.TryGetValue(e, out Expr? old)) || (!Keeping && _passing.TryGetValue(e, out old)))
        {
            return old;
        }

        e.Lasts = Keeping;
        (Keeping ? _kept : _passing).Add(e);
        return e;
    }

    public Expr BVar(int index) => Unique(new Expr { Kind = ExprKind.BVar, Index = index });

    /// <summary>A new free variable, with a value if it stands for a let (local_ctx.cpp, mk_local_decl).</summary>
    public Expr FVar(Expr type, Expr? value = null) =>
        new Expr { Kind = ExprKind.FVar, A = type, B = value!, Index = ++_variables }.Finish();

    public Expr Sort(Level level) => Unique(new Expr { Kind = ExprKind.Sort, Level = level });

    public Expr Const(Name name, params Level[] at) =>
        Unique(new Expr { Kind = ExprKind.Const, Name = name, Levels = at });

    public Expr Const(string name, params Level[] at) => Const(Names.Of(name), at);

    /// <summary>An application. Most terms are one, and half of those that are asked for are there already, so that is looked up before a new one is made.</summary>
    public Expr App(Expr f, Expr a)
    {
        Application parts = new(f, a);
        if ((f.Lasts && a.Lasts && (_keptApplications ??= _kept.GetAlternateLookup<Application>()).TryGetValue(parts, out Expr? old))
            || (!Keeping && (_passingApplications ??= _passing.GetAlternateLookup<Application>()).TryGetValue(parts, out old)))
        {
            return old;
        }

        Expr made = new Expr { Kind = ExprKind.App, A = f, B = a }.Finish();
        made.Lasts = Keeping;
        (Keeping ? _kept : _passing).Add(made);
        return made;
    }

    public Expr App(Expr f, params ReadOnlySpan<Expr> arguments)
    {
        foreach (Expr a in arguments)
        {
            f = App(f, a);
        }

        return f;
    }

    public Expr Bind(ExprKind kind, Expr type, Expr body) => Unique(new Expr { Kind = kind, A = type, B = body });

    public Expr Pi(Expr type, Expr body) => Bind(ExprKind.Pi, type, body);

    public Expr Lambda(Expr type, Expr body) => Bind(ExprKind.Lambda, type, body);

    public Expr Let(Expr type, Expr value, Expr body, int nonDependent) =>
        Unique(new Expr { Kind = ExprKind.Let, A = type, B = value, C = body, Index = nonDependent });

    public Expr Nat(BigInteger number) => Unique(new Expr { Kind = ExprKind.Nat, Data = number });

    public Expr String(string text) => Unique(new Expr { Kind = ExprKind.String, Data = text });

    public Expr Bytes(byte[] bytes) => Unique(new Expr { Kind = ExprKind.Bytes, Data = bytes });

    public Expr MData(Expr inside) => Unique(new Expr { Kind = ExprKind.MData, A = inside });

    public Expr Proj(Name structure, int field, Expr of) =>
        Unique(new Expr { Kind = ExprKind.Proj, Name = structure, Index = field, A = of });

    /// <summary>expr.cpp, get_app_fn.</summary>
    public static Expr Head(Expr e)
    {
        while (e.Kind == ExprKind.App)
        {
            e = e.A;
        }

        return e;
    }

    /// <summary>expr.cpp, get_app_args.</summary>
    public static Expr[] Arguments(Expr e)
    {
        int n = 0;
        for (Expr f = e; f.Kind == ExprKind.App; f = f.A)
        {
            n++;
        }

        Expr[] all = n == 0 ? [] : new Expr[n];
        for (; e.Kind == ExprKind.App; e = e.A)
        {
            all[--n] = e.B;
        }

        return all;
    }

    /// <summary>
    /// replace_fn.cpp: what <paramref name="rule"/> gives for a part takes its place, and a part for
    /// which it gives null is entered. The number is that of the binders around the part.
    /// </summary>
    public Expr Replace(Expr e, Func<Expr, int, Expr?> rule) => new Replacement(this, rule, pause).Apply(e, 0);

    private sealed class Replacement(Terms t, Func<Expr, int, Expr?> rule, Action pause)
    {
        private Dictionary<(Expr, int), Expr>? _done;
        private int _visits;

        public Expr Apply(Expr e, int depth)
        {
            if (rule(e, depth) is Expr given)
            {
                return given;
            }

            if (e.A is null || e.Kind == ExprKind.FVar)
            {
                return e;
            }

            // Shared parts are done once. Small terms are not worth a table.
            if (_done is null && ++_visits > 32)
            {
                _done = new(SamePlace.Only);
            }

            if (_done is not null && _done.TryGetValue((e, depth), out Expr? known))
            {
                return known;
            }

            RuntimeHelpers.EnsureSufficientExecutionStack();
            pause();
            Expr a = Apply(e.A, depth);
            Expr result;
            switch (e.Kind)
            {
                case ExprKind.App:
                    Expr argument = Apply(e.B, depth);
                    result = a == e.A && argument == e.B ? e : t.App(a, argument);
                    break;
                case ExprKind.Let:
                    Expr value = Apply(e.B, depth), rest = Apply(e.C, depth + 1);
                    result = a == e.A && value == e.B && rest == e.C ? e : t.Let(a, value, rest, e.Index);
                    break;
                case ExprKind.MData:
                    result = a == e.A ? e : t.MData(a);
                    break;
                case ExprKind.Proj:
                    result = a == e.A ? e : t.Proj(e.Name, e.Index, a);
                    break;
                default:
                    Expr body = Apply(e.B, depth + 1);
                    result = a == e.A && body == e.B ? e : t.Bind(e.Kind, a, body);
                    break;
            }

            _done?.Add((e, depth), result);
            return result;
        }
    }

    /// <summary>Whether a part of <paramref name="e"/> satisfies <paramref name="test"/> (find_fn.h).</summary>
    public static bool Exists(Expr e, Func<Expr, bool> test)
    {
        HashSet<Expr> seen = [];
        Stack<Expr> open = new([e]);
        while (open.TryPop(out Expr? x))
        {
            if (!seen.Add(x))
            {
                continue;
            }

            if (test(x))
            {
                return true;
            }

            if (x.Kind != ExprKind.FVar)
            {
                Push(x.C);
                Push(x.B);
                Push(x.A);
            }
        }

        return false;

        void Push(Expr? part)
        {
            if (part is not null)
            {
                open.Push(part);
            }
        }
    }

    /// <summary>
    /// instantiate.cpp, instantiate_rev: the loose bound variables become <paramref name="values"/>,
    /// the last value for the innermost. Values have no loose bound variables themselves.
    /// </summary>
    public Expr Instantiate(Expr e, List<Expr> values) => Instantiate(e, CollectionsMarshal.AsSpan(values));

    /// <inheritdoc cref="Instantiate(Expr, List{Expr})"/>
    public Expr Instantiate(Expr e, params ReadOnlySpan<Expr> values)
    {
        if (e.Loose == 0 || values.Length == 0)
        {
            return e;
        }

        // Below many binders most terms use few of the variables, and only those are looked at.
        int count = values.Length;
        Expr[] by = values[^Math.Min(count, e.Loose)..].ToArray();
        foreach (Expr value in by)
        {
            if (value.Loose != 0)
            {
                throw new CannotFinishException("a value with a loose bound variable was to be put into a term");
            }
        }

        return new Instantiation(this, by, count, pause).Apply(e, 0);
    }

    /// <summary>What <see cref="Replacement"/> does, for the most frequent rule. A part without a variable to replace is left at once.</summary>
    private sealed class Instantiation(Terms t, Expr[] by, int count, Action pause)
    {
        private Dictionary<(Expr, int), Expr>? _done;
        private int _visits;

        public Expr Apply(Expr e, int depth)
        {
            if (e.Loose <= depth)
            {
                return e;
            }

            if (e.Kind == ExprKind.BVar)
            {
                int at = e.Index - depth;
                return at < by.Length ? by[by.Length - 1 - at] : t.BVar(e.Index - count);
            }

            // Shared parts are done once. Small terms are not worth a table.
            if (_done is null && ++_visits > 32)
            {
                _done = new(SamePlace.Only);
            }

            if (_done is not null && _done.TryGetValue((e, depth), out Expr? known))
            {
                return known;
            }

            RuntimeHelpers.EnsureSufficientExecutionStack();
            pause();
            Expr a = Apply(e.A, depth);
            Expr result = e.Kind switch
            {
                ExprKind.App => t.App(a, Apply(e.B, depth)),
                ExprKind.Let => t.Let(a, Apply(e.B, depth), Apply(e.C, depth + 1), e.Index),
                ExprKind.MData => t.MData(a),
                ExprKind.Proj => t.Proj(e.Name, e.Index, a),
                _ => t.Bind(e.Kind, a, Apply(e.B, depth + 1)),
            };
            _done?.Add((e, depth), result);
            return result;
        }
    }

    /// <summary>A part of a term below a number of binders. Terms are unique objects.</summary>
    private sealed class SamePlace : IEqualityComparer<(Expr Part, int Depth)>
    {
        public static readonly SamePlace Only = new();

        public bool Equals((Expr Part, int Depth) x, (Expr Part, int Depth) y) => ReferenceEquals(x.Part, y.Part) && x.Depth == y.Depth;

        public int GetHashCode((Expr Part, int Depth) place) => (place.Part.Hash * 31) + place.Depth;
    }

    /// <summary>abstract.cpp: the first <paramref name="count"/> of the variables become bound ones.</summary>
    public Expr Abstract(Expr e, IReadOnlyList<Expr> variables, int count)
    {
        if (!e.HasFVar || count == 0)
        {
            return e;
        }

        return Replace(e, (x, depth) =>
        {
            if (!x.HasFVar)
            {
                return x;
            }

            if (x.Kind != ExprKind.FVar)
            {
                return null;
            }

            for (int i = count - 1; i >= 0; i--)
            {
                if (variables[i] == x)
                {
                    return BVar(depth + count - 1 - i);
                }
            }

            return x;
        });
    }

    /// <summary>
    /// local_ctx.cpp, mk_binding: a lambda or Pi over variables. A variable with a value becomes a let,
    /// or nothing if <paramref name="dropUnusedLets"/> and it does not occur.
    /// </summary>
    public Expr Close(ExprKind kind, IReadOnlyList<Expr> variables, Expr body, bool dropUnusedLets = false)
    {
        Expr r = Abstract(body, variables, variables.Count);
        for (int i = variables.Count - 1; i >= 0; i--)
        {
            pause();
            Expr x = variables[i];
            if (x.B is null)
            {
                r = Bind(kind, Abstract(x.A, variables, i), r);
            }
            else if (dropUnusedLets && !HasLoose(r, 0))
            {
                r = Lower(r);
            }
            else
            {
                r = Let(Abstract(x.A, variables, i), Abstract(x.B, variables, i), r, 0);
            }
        }

        return r;
    }

    public Expr Pi(IReadOnlyList<Expr> variables, Expr body) => Close(ExprKind.Pi, variables, body);

    public Expr Lambda(IReadOnlyList<Expr> variables, Expr body) => Close(ExprKind.Lambda, variables, body);

    /// <summary>instantiate.cpp, has_loose_bvar.</summary>
    private bool HasLoose(Expr e, int index)
    {
        bool found = false;
        Replace(e, (x, depth) =>
        {
            found |= x.Kind == ExprKind.BVar && x.Index == index + depth;
            return found || x.Loose <= index + depth ? x : null;
        });
        return found;
    }

    /// <summary>instantiate.cpp, lower_loose_bvars by one, for a term that does not use variable 0.</summary>
    private Expr Lower(Expr e) =>
        Replace(e, (x, depth) => x.Loose <= depth ? x : x.Kind == ExprKind.BVar ? BVar(x.Index - 1) : null);

    /// <summary>instantiate.cpp, instantiate_lparams.</summary>
    public Expr Substitute(Expr e, Name[] parameters, Level[] values)
    {
        if (!e.HasParam || parameters.Length == 0)
        {
            return e;
        }

        return Replace(e, (x, _) =>
        {
            if (!x.HasParam)
            {
                return x;
            }

            if (x.Kind == ExprKind.Sort)
            {
                return Sort(Levels.Substitute(x.Level, parameters, values));
            }

            return x.Kind == ExprKind.Const
                ? Const(x.Name, Array.ConvertAll(x.Levels, l => Levels.Substitute(l, parameters, values)))
                : null;
        });
    }

    /// <summary>
    /// The same term among those that last for the whole run. It may be another object than
    /// <paramref name="e"/>, so this comes last, right before <see cref="Forget"/>.
    /// </summary>
    public Expr Keep(Expr e)
    {
        bool before = Keeping;
        Keeping = true;
        Dictionary<Expr, Expr> done = [];
        Expr kept = Copy(e);
        Keeping = before;
        return kept;

        Expr Copy(Expr x)
        {
            if (x is null || (_kept.TryGetValue(x, out Expr? same) && same == x))
            {
                return x!;
            }

            if (!done.TryGetValue(x, out Expr? copy))
            {
                RuntimeHelpers.EnsureSufficientExecutionStack();
                copy = Unique(new Expr
                {
                    Kind = x.Kind,
                    A = Copy(x.A),
                    B = Copy(x.B),
                    C = Copy(x.C),
                    Name = x.Name,
                    Level = x.Level,
                    Levels = x.Levels,
                    Data = x.Data,
                    Index = x.Index,
                });
                done.Add(x, copy);
            }

            return copy;
        }
    }
}

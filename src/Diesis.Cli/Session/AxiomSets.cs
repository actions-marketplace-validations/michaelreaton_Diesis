// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Runtime.InteropServices;
using Diesis.Load;

namespace Diesis.Cli.Session;

/// <summary>
/// The axioms each constant rests on, by the edges of <see cref="AxiomDependencies"/>, for every
/// constant of a file at once or for the few of a question on top of it.
/// </summary>
/// <remarks>
/// <para>
/// A library has hundreds of thousands of constants and a handful of different sets, so each
/// set is kept once and a constant keeps its number. The declarations are gone through in file
/// order: what a valid one names was declared before it, or is of its own family, whose members all rest on
/// the same axioms.
/// </para>
/// <para>
/// This is about declarations the kernel has accepted. A name that is not known here is
/// therefore a fault, and never left out in silence.
/// </para>
/// </remarks>
internal sealed class AxiomSets
{
    private readonly AxiomSets? _below;
    private readonly Env _env;
    private readonly ExprArena _terms;

    // The set of each constant, one more than its number, by name. Zero for no constant.
    private readonly int[] _ofName;
    private readonly Dictionary<int, int> _ofLaterName = [];

    // The sets by number, each sorted. The first is the empty one.
    private readonly List<int[]> _sets;
    private readonly Dictionary<(int, int), int> _unions = [];

    /// <summary>The sets of every constant of a whole file.</summary>
    internal AxiomSets(ExportFile file, Env env, Action throwIfStopped)
    {
        _env = env;
        _terms = file.Exprs;
        _ofName = new int[file.Names.Count];
        _sets = [[]];
        Add(file.Declarations, throwIfStopped);
    }

    /// <summary>The sets of what a question declares, over those of its base, which are only read.</summary>
    internal AxiomSets(AxiomSets below, IReadOnlyList<ExportedDeclaration> declarations, Env env, ExprArena terms, Action throwIfStopped)
    {
        _below = below;
        _env = env;
        _terms = terms;
        _ofName = [];
        _sets = [[]];
        Add(declarations, throwIfStopped);
    }

    /// <summary>The axioms the constant rests on, by name. An axiom rests on itself.</summary>
    internal IReadOnlyList<NameId> Of(NameId constant)
        => Array.ConvertAll(SetOf(constant.Value), static name => new NameId(name));

    private int[] SetOf(int name)
    {
        if (OwnNumber(name) is >= 0 and int own) return _sets[own];
        return _below?.SetOf(name) ?? throw new InvalidOperationException($"No axioms are known for #{name}.");
    }

    private int OwnNumber(int name)
        => (uint)name < (uint)_ofName.Length ? _ofName[name] - 1
            : _ofLaterName.TryGetValue(name, out int number) ? number : -1;

    // What a constant adds to the ones that name it, as a number of this table.
    private int NumberOf(int name)
        => OwnNumber(name) is >= 0 and int own ? own
            : _below is { } below ? NumberOfSet(below.SetOf(name))
            : throw new InvalidOperationException($"#{name} is named before it is declared.");

    private int NumberOfSet(int[] set)
    {
        // Few and short, and asked for only when a question names a constant of its base.
        for (int i = 0; i < _sets.Count; i++)
            if (_sets[i].AsSpan().SequenceEqual(set)) return i;
        _sets.Add(set);
        return _sets.Count - 1;
    }

    private int Union(int a, int b)
    {
        if (a == b || b == 0) return a;
        if (a == 0) return b;
        (int, int) key = a < b ? (a, b) : (b, a);
        if (_unions.TryGetValue(key, out int known)) return known;
        var both = new SortedSet<int>(_sets[a]);
        both.UnionWith(_sets[b]);
        int number = NumberOfSet([.. both]);
        _unions.Add(key, number);
        return number;
    }

    private void Add(IReadOnlyList<ExportedDeclaration> declarations, Action throwIfStopped)
    {
        var walk = new Walk(this);
        for (int d = 0; d < declarations.Count; d++)
        {
            if ((d & 1023) == 0) throwIfStopped();
            switch (declarations[d])
            {
                case ExportedAxiom axiom:
                    Enter(axiom.Name, Union(walk.Over([axiom.Type], []), NumberOfSet([axiom.Name.Value])));
                    break;
                case ExportedQuot quotient:
                    // Built in, and no axiom to Lean.
                    Enter(quotient.Name, 0);
                    break;
                case ExportedInductive family:
                {
                    var own = new HashSet<int>();
                    foreach (InductiveType type in family.Types) own.Add(type.Name.Value);
                    foreach (ConstructorInfo ctor in family.Ctors) own.Add(ctor.Name.Value);
                    var terms = new List<ExprId>();
                    foreach (InductiveType type in family.Types) terms.Add(type.Type);
                    foreach (ConstructorInfo ctor in family.Ctors) terms.Add(ctor.Type);
                    int set = walk.Over(CollectionsMarshal.AsSpan(terms), own);
                    foreach (InductiveType type in family.Types) Enter(type.Name, set);
                    foreach (ConstructorInfo ctor in family.Ctors) Enter(ctor.Name, set);
                    // The kernel's own type of a recursor, which the stated one equals.
                    foreach (RecursorInfo recursor in family.Recs)
                        Enter(recursor.Name, walk.Over([_env.Get(recursor.Name).Type], []));
                    break;
                }
                case ExportedDefinition definition:
                    Enter(definition.Name, walk.Over([definition.Type, definition.Value], []));
                    break;
                case ExportedTheorem theorem:
                    Enter(theorem.Name, walk.Over([theorem.Type, theorem.Value], []));
                    break;
                case ExportedOpaque opaque:
                    Enter(opaque.Name, walk.Over([opaque.Type, opaque.Value], []));
                    break;
                case var other:
                    throw new InvalidOperationException($"Unknown declaration kind {other.GetType().Name}.");
            }
        }
    }

    private void Enter(NameId name, int set)
    {
        if ((uint)name.Value < (uint)_ofName.Length) _ofName[name.Value] = set + 1;
        else _ofLaterName[name.Value] = set;
    }

    // Goes over the terms of one declaration after the other. A library's terms are shared
    // among its declarations, so what a term adds is remembered, in one byte: one more than
    // the number of its set, or Many when that does not fit.
    private sealed class Walk(AxiomSets sets)
    {
        private const byte Many = byte.MaxValue;
        // A question looks at few of the terms its arena holds, and has the dictionary alone.
        private readonly byte[] _known = sets._below is null ? new byte[sets._terms.Count] : [];
        private readonly Dictionary<uint, int> _larger = [];
        private readonly Stack<ExprId> _open = new();

        internal int Over(ReadOnlySpan<ExprId> roots, HashSet<int> family)
        {
            int all = 0;
            foreach (ExprId root in roots) all = sets.Union(all, family.Count == 0 ? Over(root) : OverFamily(root, family));
            return all;
        }

        private int Known(ExprId term)
            => ExprArena.IndexOf(term) is var at && (uint)at < (uint)_known.Length && _known[at] is var b && b != Many ? b - 1
                : _larger.TryGetValue(term.Value, out int set) ? set : -1;

        private void Remember(ExprId term, int set)
        {
            bool fits = set < Many - 1;
            int at = ExprArena.IndexOf(term);
            if ((uint)at < (uint)_known.Length) _known[at] = fits ? (byte)(set + 1) : Many;
            else fits = false;
            if (!fits) _larger[term.Value] = set;
        }

        private int Over(ExprId root)
        {
            if (Known(root) is >= 0 and int found) return found;
            _open.Push(root);
            while (_open.TryPeek(out ExprId e))
            {
                if (Known(e) >= 0)
                {
                    _open.Pop();
                    continue;
                }

                int set = 0;
                bool ready = true;
                foreach (ExprId part in new Parts(sets._terms, e))
                {
                    if (Known(part) is >= 0 and int known)
                    {
                        if (ready) set = sets.Union(set, known);
                        continue;
                    }

                    _open.Push(part);
                    ready = false;
                }

                if (!ready) continue;
                if (sets._terms.Kind(e) == ExprKind.Const) set = sets.NumberOf(sets._terms.ConstName(e).Value);
                _open.Pop();
                Remember(e, set);
            }

            return Known(root);
        }

        // The members of a family name one another before any of them has a set, so nothing is
        // remembered about a term here.
        private int OverFamily(ExprId root, HashSet<int> family)
        {
            int all = 0;
            foreach (NameId name in Env.ReferencedConstants(sets._terms, root))
                if (!family.Contains(name.Value)) all = sets.Union(all, sets.NumberOf(name.Value));
            return all;
        }
    }

    // The terms directly below a term.
    private ref struct Parts(ExprArena terms, ExprId of)
    {
        private readonly ExprKind _kind = terms.Kind(of);
        private int _at = -1;

        public readonly Parts GetEnumerator() => this;

        public bool MoveNext() => ++_at < _kind switch
        {
            ExprKind.App or ExprKind.Lam or ExprKind.ForallE => 2,
            ExprKind.LetE => 3,
            ExprKind.Proj => 1,
            _ => 0,
        };

        public readonly ExprId Current => (_kind, _at) switch
        {
            (ExprKind.App, 0) => terms.AppFn(of),
            (ExprKind.App, _) => terms.AppArg(of),
            (ExprKind.LetE, 0) => terms.LetType(of),
            (ExprKind.LetE, 1) => terms.LetValue(of),
            (ExprKind.LetE, _) => terms.LetBody(of),
            (ExprKind.Proj, _) => terms.ProjExpr(of),
            (_, 0) => terms.BindingDomain(of),
            _ => terms.BindingBody(of),
        };
    }
}

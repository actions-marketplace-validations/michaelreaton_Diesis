// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;

namespace Diesis.Second;

/// <summary>One type of a mutual declaration, with the names and types of its constructors.</summary>
/// <param name="Source">
/// The type itself for one of the declaration, and for the copy of a nested type the type it copies.
/// </param>
internal sealed record Member(Name Name, Expr Type, (Name Name, Expr Type)[] Constructors, Inductive Source);

/// <summary>
/// A declaration of mutual inductive types without nested occurrences: its checks, constructors and
/// recursors (kernel/inductive.cpp, add_inductive_fn).
/// </summary>
/// <param name="outer">The constants declared before.</param>
/// <param name="first">The record whose parameters and flags count for all types.</param>
/// <param name="numNested">How many of the types are copies made by <see cref="Nested"/>.</param>
internal sealed class Block(Run run, Environment outer, Inductive first, Member[] members, int numNested)
{
    private sealed class Motive
    {
        public required Expr Variable { get; init; }
        public required List<Expr> Indices { get; init; }
        public required Expr Major { get; init; }
        public List<Expr> Minors { get; } = [];
    }

    private readonly Terms _t = run.Terms;
    private readonly Name[] _parameters = first.Params;
    private readonly int _numParams = first.NumParams;
    private readonly Level[] _levels = Array.ConvertAll(first.Params, run.Terms.Levels.Param);
    private readonly List<Expr> _params = [];
    private readonly int[] _numIndices = new int[members.Length];
    private readonly List<Motive> _motives = [];
    private Environment _env = new(outer);
    private Level _result = null!;
    private Level _elim = null!;
    private bool _largeElim, _isK, _recursive;

    /// <summary>The declaration: types, constructors and recursors added to an environment of their own.</summary>
    public Environment Add()
    {
        CheckDistinct(_parameters);
        CheckTypes();
        _recursive = members.Any(m => m.Constructors.Any(c => Domains(c.Type).Any(Mentions)));
        if (run.Rules >= 38)
        {
            CheckFlags();
            _largeElim = first.HasLargeElim;
            _isK = members[0].Source.IsK;
        }

        // From 4.38 on the types are only axioms while the constructors are checked.
        Environment before = _env;
        _env = new Environment(before);
        foreach (Member m in members)
        {
            _env.Add(run.Rules >= 38 ? new Axiom { Name = m.Name, Params = _parameters, Type = m.Type } : Declared(m));
        }

        CheckConstructors();
        if (run.Rules < 38)
        {
            _largeElim = !OnlyToProp();
            _isK = MayBeK();
        }

        _env = before;
        foreach (Member m in members)
        {
            _env.Add(Declared(m));
        }

        foreach (Member m in members)
        {
            for (int i = 0; i < m.Constructors.Length; i++)
            {
                (Name name, Expr type) = m.Constructors[i];
                _env.Add(new Constructor
                {
                    Name = name,
                    Params = _parameters,
                    Type = type,
                    Inductive = m.Name,
                    Index = i,
                    NumParams = _numParams,
                    NumFields = Domains(type).Count() - _numParams,
                });
            }
        }

        SetElimLevel();
        MakeMotives();
        MakeMinors();
        List<Recursor> recursors = MakeRecursors();
        recursors.ForEach(_env.Add);
        CheckRecursors();
        return _env;
    }

    private static RefusedException Bad(string what) => new(what);

    private Checker NewChecker() => new(run, _env, _parameters);

    /// <summary>
    /// Whether a type had to be reduced to be read, so that parts of the recursors may come from a definition.
    /// </summary>
    public bool Reduced { get; private set; }

    private Expr Whnf(Expr e)
    {
        Expr reduced = NewChecker().Whnf(e);
        Reduced |= reduced != e;
        return reduced;
    }

    /// <summary>environment.cpp, check_duplicated_univ_params.</summary>
    public static void CheckDistinct(Name[] parameters)
    {
        if (parameters.Distinct().Count() != parameters.Length)
        {
            throw Bad("a universe parameter is declared twice");
        }
    }

    private static IEnumerable<Expr> Domains(Expr type)
    {
        for (; type.Kind == ExprKind.Pi; type = type.B)
        {
            yield return type.A;
        }
    }

    /// <summary>is_ind_occ and has_ind_occ: whether a type of the declaration occurs, also in what a literal stands for.</summary>
    private bool Mentions(Expr e) => Terms.Exists(e, x => x.Kind is ExprKind.Nat or ExprKind.String or ExprKind.Bytes
        ? run.Known.StandsFor(x).Any(Mentions)
        : x.Kind == ExprKind.Const && members.Any(m => m.Name == x.Name));

    /// <summary>mk_local_decl_for. Lean/Expr.lean, consumeTypeAnnotations: a default value is no part of the type.</summary>
    private Expr Variable(Expr domain)
    {
        Names n = _t.Names;
        while (true)
        {
            Expr f = Terms.Head(domain);
            Expr[] a = Terms.Arguments(domain);
            if (f.Kind == ExprKind.Const
                && ((a.Length == 1 && (f.Name == n.Of("outParam") || f.Name == n.Of("semiOutParam")))
                    || (a.Length == 2 && (f.Name == n.Of("optParam") || f.Name == n.Of("autoParam")))))
            {
                domain = a[0];
                continue;
            }

            return _t.FVar(domain);
        }
    }

    // ---------------------------------------------------------------- checks

    /// <summary>check_inductive_types.</summary>
    private void CheckTypes()
    {
        for (int k = 0; k < members.Length; k++)
        {
            Member m = members[k];
            _env.CheckNew(m.Name);
            _env.CheckNew(RecursorName(m.Name));
            NewChecker().Check(m.Type);
            Expr type = Whnf(m.Type);
            int i = 0;
            for (; type.Kind == ExprKind.Pi; i++)
            {
                Expr x;
                if (i >= _numParams)
                {
                    x = Variable(type.A);
                    _numIndices[k]++;
                }
                else if (k == 0)
                {
                    x = Variable(type.A);
                    _params.Add(x);
                }
                else
                {
                    x = _params[i];
                    if (!NewChecker().Equal(type.A, x.A))
                    {
                        throw Bad($"the parameters of '{m.Name}' differ from those of '{members[0].Name}'");
                    }
                }

                type = Whnf(_t.Instantiate(type.B, x));
            }

            if (i < _numParams)
            {
                throw Bad($"'{m.Name}' has fewer than {_numParams} parameters");
            }

            Level result = NewChecker().EnsureSort(type).Level;
            _result = k == 0 ? result : _result;
            if (!_t.Levels.Equal(result, _result))
            {
                throw Bad("mutual types live in different universes");
            }
        }
    }

    /// <summary>
    /// From 4.38 on: check_inductive_types on impredicativity, init_projs_eta, init_K_target, check_large_elim.
    /// </summary>
    private void CheckFlags()
    {
        bool impredicative = first.IsImpredicative, large = first.HasLargeElim, isK = members[0].Source.IsK;
        Require(!impredicative || Levels.IsZero(_result), "impredicative, but not in Prop");
        for (int k = 0; k < members.Length; k++)
        {
            Inductive s = members[k].Source;

            // The copy of a nested type takes these flags from the declaration it is copied into.
            bool copied = members[k].Name != s.Name;
            bool hasEta = !copied && s.HasEta;
            Require(copied || (s.IsImpredicative == impredicative && s.HasLargeElim == large), "flags that differ from the other types'");
            Require(s.IsK == isK, "a flag K that differs from the other types'");
            Require(s.HasProjections || !hasEta, "eta without projections");
            // 4.38.0-rc1 asks this of the copy of a container too, so no proposition can be nested in a structure.
            // Lean has changed that since (lean4#17366): the copy has no projections.
            Require(copied || !s.HasProjections || (members[k].Constructors.Length == 1 && _numIndices[k] == 0 && !impredicative),
                "projections, but not one constructor, no indices and a predicative type");
            Require(!hasEta || !_recursive, "eta, but it is recursive");
        }

        Require(!isK || MayBeK(), "K, but not one constructor without fields in Prop");
        bool one = members.Length == 1 && members[0].Constructors.Length == 1;
        Require(!large || (!impredicative && (Levels.IsNotZero(_result) || (members.Length == 1 && (members[0].Constructors.Length == 0
            || (one && ((members[0].Source.HasEta && members[0].Name == first.Name) || isK)))))), "large elimination, but it may only give proofs");

        void Require(bool holds, string what)
        {
            if (!holds)
            {
                throw Bad($"'{first.Name}' is marked as having {what}");
            }
        }
    }

    /// <summary>init_K_target.</summary>
    private bool MayBeK() => members.Length == 1 && Levels.IsZero(_result) && members[0].Constructors.Length == 1
        && Domains(members[0].Constructors[0].Type).Count() == _numParams;

    /// <summary>Up to 4.37: elim_only_at_universe_zero.</summary>
    private bool OnlyToProp()
    {
        if (Levels.IsNotZero(_result))
        {
            return false;
        }

        if (members.Length > 1 || members[0].Constructors.Length > 1)
        {
            return true;
        }

        if (members[0].Constructors.Length == 0)
        {
            return false;
        }

        // Every field is a proof or occurs in the result.
        List<Expr> data = [];
        Expr type = members[0].Constructors[0].Type;
        for (int i = 0; type.Kind == ExprKind.Pi; i++)
        {
            Expr x = Variable(type.A);
            if (i >= _numParams && !Levels.IsZero(SortOf(type.A)))
            {
                data.Add(x);
            }

            type = _t.Instantiate(type.B, x);
        }

        return data.Except(Terms.Arguments(type)).Any();
    }

    /// <summary>type_checker::ensure_type.</summary>
    private Level SortOf(Expr type)
    {
        Checker checker = NewChecker();
        return checker.EnsureSort(checker.Infer(type)).Level;
    }

    /// <summary>check_constructors.</summary>
    private void CheckConstructors()
    {
        for (int k = 0; k < members.Length; k++)
        {
            if (members[k].Constructors.Select(c => c.Name).Distinct().Count() != members[k].Constructors.Length)
            {
                throw Bad($"'{members[k].Name}' has a constructor twice");
            }

            foreach ((Name name, Expr constructor) in members[k].Constructors)
            {
                _env.CheckNew(name);
                NewChecker().Check(constructor);
                Expr type = constructor;
                for (int i = 0; type.Kind == ExprKind.Pi; i++)
                {
                    if (i < _numParams)
                    {
                        if (!NewChecker().Equal(type.A, _params[i].A))
                        {
                            throw Bad($"parameter {i + 1} of '{name}' has not the type it has in '{members[0].Name}'");
                        }

                        type = _t.Instantiate(type.B, _params[i]);
                        continue;
                    }

                    bool anySize = run.Rules >= 38 ? first.IsImpredicative : Levels.IsZero(_result);
                    if (!anySize && !_t.Levels.AtLeast(_result, SortOf(type.A)))
                    {
                        throw Bad($"argument {i + 1} of '{name}' lives in too large a universe");
                    }

                    CheckPositive(type.A, name, i);
                    type = _t.Instantiate(type.B, Variable(type.A));
                }

                if (!IsMember(type, k))
                {
                    throw Bad($"'{name}' does not construct an element of '{members[k].Name}'");
                }
            }
        }
    }

    /// <summary>check_positivity.</summary>
    private void CheckPositive(Expr type, Name constructor, int argument)
    {
        type = Whnf(type);
        if (!Mentions(type) || Index(type) >= 0)
        {
            return;
        }

        if (type.Kind != ExprKind.Pi || Mentions(type.A))
        {
            throw Bad($"argument {argument + 1} of '{constructor}' uses the declared types in a way that is not allowed");
        }

        CheckPositive(_t.Instantiate(type.B, Variable(type.A)), constructor, argument);
    }

    /// <summary>is_valid_ind_app for one type: the type applied to the parameters and to indices without the declared types.</summary>
    private bool IsMember(Expr e, int k)
    {
        Expr[] a = Terms.Arguments(e);
        return Terms.Head(e) == _t.Const(members[k].Name, _levels) && a.Length == _numParams + _numIndices[k]
            && a.Take(_numParams).SequenceEqual(_params) && !a.Skip(_numParams).Any(Mentions);
    }

    /// <summary>is_valid_ind_app for any type, or -1.</summary>
    private int Index(Expr e)
    {
        for (int k = 0; k < members.Length; k++)
        {
            if (IsMember(e, k))
            {
                return k;
            }
        }

        return -1;
    }

    // ---------------------------------------------------------------- what is declared

    /// <summary>declare_inductive_types.</summary>
    private Inductive Declared(Member m)
    {
        bool flags = run.Rules >= 38;
        return new Inductive
        {
            Name = m.Name,
            Params = _parameters,
            Type = m.Type,
            NumParams = _numParams,
            NumIndices = _numIndices[Array.IndexOf(members, m)],
            All = Array.ConvertAll(members, x => x.Name),
            Constructors = Array.ConvertAll(m.Constructors, c => c.Name),
            NumNested = numNested,
            IsRecursive = _recursive,
            IsReflexive = !flags && members.Any(x => x.Constructors.Any(c => Domains(c.Type).Any(d => d.Kind == ExprKind.Pi && Mentions(d)))),
            IsImpredicative = flags && first.IsImpredicative,
            IsK = flags && m.Source.IsK,
            HasProjections = flags && m.Source.HasProjections,
            HasEta = flags && m.Source.HasEta && m.Source.Name == m.Name,
            HasLargeElim = flags && first.HasLargeElim,
        };
    }

    /// <summary>inductive.h, mk_rec_name.</summary>
    private Name RecursorName(Name type) => _t.Names.Str(type, "rec");

    /// <summary>init_elim_level: the first of u, u_1, u_2 ... that is not a parameter.</summary>
    private void SetElimLevel()
    {
        if (!_largeElim)
        {
            _elim = _t.Levels.Zero;
            return;
        }

        Name u = _t.Names.Of("u"), free = u;
        for (int i = 1; _parameters.Contains(free); i++)
        {
            free = _t.Names.AppendIndex(u, i);
        }

        _elim = _t.Levels.Param(free);
    }

    private Expr Apply(Expr f, IEnumerable<Expr> arguments) => _t.App(f, arguments.ToArray());

    /// <summary>mk_rec_infos, first part: motives, indices and the element taken apart.</summary>
    private void MakeMotives()
    {
        foreach (Member m in members)
        {
            List<Expr> indices = [];
            Expr type = Whnf(m.Type);
            for (int i = 0; type.Kind == ExprKind.Pi; i++)
            {
                Expr x = i < _numParams ? _params[i] : Variable(type.A);
                if (i >= _numParams)
                {
                    indices.Add(x);
                }

                type = Whnf(_t.Instantiate(type.B, x));
            }

            Expr major = Variable(Apply(Apply(_t.Const(m.Name, _levels), _params), indices));
            Expr motive = _t.Pi([.. indices, major], _t.Sort(_elim));
            _motives.Add(new Motive { Variable = Variable(motive), Indices = indices, Major = major });
        }
    }

    /// <summary>The fields of a constructor as variables, those that are recursive, and its result.</summary>
    private (List<Expr> Fields, List<Expr> Recursive, Expr Result) Open(Expr type)
    {
        List<Expr> fields = [], recursive = [];
        for (int i = 0; type.Kind == ExprKind.Pi; i++)
        {
            if (i < _numParams)
            {
                type = _t.Instantiate(type.B, _params[i]);
                continue;
            }

            Expr x = Variable(type.A);
            fields.Add(x);

            // is_rec_argument
            Expr end = Whnf(type.A);
            while (end.Kind == ExprKind.Pi)
            {
                end = Whnf(_t.Instantiate(end.B, Variable(end.A)));
            }

            if (Index(end) >= 0)
            {
                recursive.Add(x);
            }

            type = _t.Instantiate(type.B, x);
        }

        return (fields, recursive, type);
    }

    /// <summary>For a recursive field: its arguments as variables and the type of the declaration it gives.</summary>
    private (List<Expr> Arguments, Expr Result) OpenField(Expr field)
    {
        List<Expr> arguments = [];
        Expr type = Whnf(NewChecker().Infer(field));
        while (type.Kind == ExprKind.Pi)
        {
            arguments.Add(Variable(type.A));
            type = Whnf(_t.Instantiate(type.B, arguments[^1]));
        }

        return (arguments, type);
    }

    /// <summary>get_I_indices: the number of the type and the indices given to it.</summary>
    private (int Type, IEnumerable<Expr> Indices) Target(Expr e) =>
        Index(e) is int k and >= 0
            ? (k, Terms.Arguments(e).Skip(_numParams))
            : throw new CannotFinishException($"'{first.Name}': a result that is none of the declared types");

    /// <summary>mk_rec_infos, second part: a minor premise for every constructor.</summary>
    private void MakeMinors()
    {
        for (int k = 0; k < members.Length; k++)
        {
            foreach ((Name name, Expr type) in members[k].Constructors)
            {
                (List<Expr> fields, List<Expr> recursive, Expr result) = Open(type);
                List<Expr> hypotheses = [];
                foreach (Expr field in recursive)
                {
                    (List<Expr> arguments, Expr given) = OpenField(field);
                    hypotheses.Add(Variable(_t.Pi(arguments, Conclusion(given, Apply(field, arguments)))));
                }

                Expr made = Apply(Apply(_t.Const(name, _levels), _params), fields);
                _motives[k].Minors.Add(Variable(_t.Pi(fields, _t.Pi(hypotheses, Conclusion(result, made)))));
            }
        }

        Expr Conclusion(Expr type, Expr element)
        {
            (int k, IEnumerable<Expr> indices) = Target(type);
            return _t.App(Apply(_motives[k].Variable, indices), element);
        }
    }

    private Expr[] MotiveVariables => _motives.Select(m => m.Variable).ToArray();

    private Expr[] MinorVariables => _motives.SelectMany(m => m.Minors).ToArray();

    private Level[] RecursorLevels => _largeElim ? [_elim, .. _levels] : _levels;

    private Name[] RecursorParams => _largeElim ? [_elim.Param, .. _parameters] : _parameters;

    /// <summary>declare_recursors.</summary>
    private List<Recursor> MakeRecursors()
    {
        Expr[] motives = MotiveVariables, minors = MinorVariables;
        List<Recursor> all = [];
        int minor = 0;
        for (int k = 0; k < members.Length; k++)
        {
            Motive m = _motives[k];
            Expr result = _t.App(Apply(m.Variable, m.Indices), m.Major);
            all.Add(new Recursor
            {
                Name = RecursorName(members[k].Name),
                Params = RecursorParams,
                Type = _t.Pi([.. _params, .. motives, .. minors, .. m.Indices, m.Major], result),
                All = Array.ConvertAll(members, x => x.Name),
                NumParams = _numParams,
                NumIndices = _numIndices[k],
                NumMotives = motives.Length,
                NumMinors = minors.Length,
                Rules = run.Rules >= 38 && !_largeElim ? [] : members[k].Constructors.Select(c => MakeRule(c, motives, minors, ref minor)).ToArray(),
                IsK = _isK,
            });
        }

        return all;
    }

    /// <summary>mk_rec_rules, for one constructor.</summary>
    private Rule MakeRule((Name Name, Expr Type) constructor, Expr[] motives, Expr[] minors, ref int minor)
    {
        (List<Expr> fields, List<Expr> recursive, _) = Open(constructor.Type);
        List<Expr> results = [];
        foreach (Expr field in recursive)
        {
            (List<Expr> arguments, Expr given) = OpenField(field);
            (int k, IEnumerable<Expr> indices) = Target(given);
            Expr call = Apply(_t.Const(RecursorName(members[k].Name), RecursorLevels), [.. _params, .. motives, .. minors, .. indices]);
            results.Add(_t.Lambda(arguments, _t.App(call, Apply(field, arguments))));
        }

        Expr body = Apply(Apply(minors[minor++], fields), results);
        return new Rule(constructor.Name, fields.Count, _t.Lambda([.. _params, .. motives, .. minors, .. fields], body));
    }

    /// <summary>check_recursors: the types are correct and every rule gives what the type says.</summary>
    private void CheckRecursors()
    {
        Expr[] motives = MotiveVariables, minors = MinorVariables;
        foreach (Member m in members)
        {
            Recursor r = (Recursor)_env.Get(RecursorName(m.Name));
            new Checker(run, _env, RecursorParams).Check(r.Type);
            foreach ((Name name, Expr type) in m.Constructors)
            {
                (List<Expr> fields, _, Expr result) = Open(type);
                Expr made = Apply(Apply(_t.Const(name, _levels), _params), fields);
                Expr call = _t.App(
                    Apply(_t.Const(r.Name, RecursorLevels), [.. _params, .. motives, .. minors, .. Target(result).Indices]), made);
                Checker checker = NewChecker();
                if (!checker.Equal(checker.Infer(checker.Whnf(call)), checker.Infer(call)))
                {
                    throw Bad($"the rule of '{r.Name}' for '{name}' does not preserve types");
                }
            }
        }
    }
}

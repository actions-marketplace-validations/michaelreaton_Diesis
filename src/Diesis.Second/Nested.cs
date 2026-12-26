// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;

namespace Diesis.Second;

/// <summary>
/// Adds a declaration of inductive types, also one with nested occurrences such as
/// <c>List Tree</c> in a constructor of <c>Tree</c> (kernel/inductive.cpp, environment::add_inductive
/// and elim_nested_inductive_fn).
/// </summary>
/// <remarks>
/// A nested occurrence is replaced by a copy of the outer type that belongs to the declaration, the
/// larger declaration is checked as a <see cref="Block"/>, and in the result the copies are replaced
/// by what they stand for.
/// </remarks>
internal sealed class Nested(Run run, Environment env, Inductive[] types, Constructor[][] constructors)
{
    private readonly Terms _t = run.Terms;
    private readonly Inductive _first = types[0];
    private readonly int _numParams = types[0].NumParams;
    private readonly Level[] _levels = Array.ConvertAll(types[0].Params, run.Terms.Levels.Param);
    private readonly Name _reserved = run.Terms.Names.Of("_nested");
    private readonly List<Member> _members = [];
    private readonly List<(Expr Occurrence, Name Copy)> _copies = [];
    private List<Expr> _params = [];
    private int _next = 1;

    /// <summary>
    /// Whether two occurrences were taken for one that Lean 4.38 tells apart if only the names of
    /// binders in them differ. This kernel does not keep those names.
    /// </summary>
    public bool TookBindersForEqual { get; private set; }

    /// <summary>
    /// Whether the recursors may contain levels in which universes were put in for parameters. All others
    /// are written exactly as in the file.
    /// </summary>
    public bool PutUniversesIn { get; private set; }

    /// <summary>The types, constructors and recursors, checked.</summary>
    public List<Constant> Add()
    {
        CheckNames();
        CheckUniform();
        Expand();
        Block block = new(run, env, _first, [.. _members], _copies.Count);
        Environment made = block.Add();
        PutUniversesIn = _copies.Count > 0 || block.Reduced;
        IEnumerable<Constant> plain = types.Select(t => made.Get(t.Name))
            .Concat(constructors.SelectMany(c => c).Select(c => made.Get(c.Name)));
        return _copies.Count == 0
            ? [.. plain, .. types.Select(t => made.Get(RecursorName(t.Name)))]
            : Restore(made);
    }

    private static RefusedException Bad(string what) => new(what);

    private Name RecursorName(Name type) => _t.Names.Str(type, "rec");

    /// <summary>check_no_nested_aux, and no loose bound variables.</summary>
    private void CheckNames()
    {
        foreach (Constant c in types.Concat<Constant>(constructors.SelectMany(c => c)))
        {
            if (c.Type.Loose != 0)
            {
                throw Bad($"a loose bound variable in '{c.Name}'");
            }

            if (Terms.Exists(c.Type, x => x.Kind is ExprKind.Const or ExprKind.Proj && x.Name.StartsWith(_reserved)))
            {
                throw Bad($"'{c.Name}' uses the reserved prefix '_nested'");
            }
        }
    }

    /// <summary>
    /// check_uniform_ind_occs: in constructors the declared types are always applied to the
    /// parameters and universes of the declaration.
    /// </summary>
    private void CheckUniform()
    {
        foreach (Constructor c in constructors.SelectMany(c => c))
        {
            _t.Replace(c.Type, (x, depth) =>
            {
                Expr f = Terms.Head(x);
                if (f.Kind != ExprKind.Const || !types.Any(t => t.Name == f.Name))
                {
                    return null;
                }

                Expr[] a = Terms.Arguments(x);
                if (a.Length > _numParams)
                {
                    return null;
                }

                bool uniform = a.Length == _numParams && depth >= _numParams && f.Levels.AsSpan().SequenceEqual(_levels);
                for (int i = 0; uniform && i < a.Length; i++)
                {
                    uniform = a[i].Kind == ExprKind.BVar && a[i].Index == depth - 1 - i;
                }

                return uniform ? x : throw Bad($"'{c.Name}' uses '{f.Name}' with other parameters or universes than declared");
            });
        }
    }

    /// <summary>get_params: the parameters as variables, and the rest of the type.</summary>
    private (List<Expr> Params, Expr Body) Open(Expr type)
    {
        List<Expr> variables = [];
        for (int i = 0; i < _numParams; i++)
        {
            if (type.Kind is not (ExprKind.Pi or ExprKind.Lambda))
            {
                throw Bad($"'{_first.Name}': fewer than {_numParams} parameters");
            }

            variables.Add(_t.FVar(type.A));
            type = _t.Instantiate(type.B, variables[i]);
        }

        return (variables, type);
    }

    private Expr Exchange(Expr e, List<Expr> variables, List<Expr> by) =>
        _t.Instantiate(_t.Abstract(e, variables, variables.Count), by);

    /// <summary>elim_nested_inductive_fn: fills the list of types, which grows while it is worked off.</summary>
    private void Expand()
    {
        (_params, _) = Open(_first.Type);
        for (int k = 0; k < types.Length; k++)
        {
            _members.Add(new Member(types[k].Name, types[k].Type, Array.ConvertAll(constructors[k], c => (c.Name, c.Type)), types[k]));
        }

        for (int k = 0; k < _members.Count; k++)
        {
            Member m = _members[k];
            _members[k] = m with
            {
                Constructors = Array.ConvertAll(m.Constructors, c =>
                {
                    (List<Expr> variables, Expr rest) = Open(c.Type);
                    return (c.Name, _t.Pi(variables, _t.Replace(rest, (x, _) => ReplaceOccurrence(variables, x))));
                }),
            };
        }
    }

    /// <summary>is_nested_inductive_app and replace_if_nested.</summary>
    private Expr? ReplaceOccurrence(List<Expr> variables, Expr e)
    {
        Expr f = Terms.Head(e);
        if (e.Kind != ExprKind.App || f.Kind != ExprKind.Const || env.Find(f.Name) is not Inductive outer)
        {
            return null;
        }

        Expr[] a = Terms.Arguments(e);
        if (outer.NumParams > a.Length)
        {
            return null;
        }

        Expr[] given = a[..outer.NumParams];
        if (!given.Any(x => Terms.Exists(x, y => y.Kind == ExprKind.Const && _members.Any(m => m.Name == y.Name))))
        {
            return null;
        }

        if (given.Any(x => x.Loose != 0))
        {
            throw Bad($"a nested occurrence of '{outer.Name}' whose parameters use local variables");
        }

        Expr occurrence = Exchange(_t.App(f, given), variables, _params);
        Name? copy = _copies.Find(c => c.Occurrence == occurrence).Copy;
        if (copy is null)
        {
            copy = Copy(variables, outer, f.Levels, given);
        }
        else if (run.Rules >= 38 && Terms.Exists(occurrence, x => x.Kind is ExprKind.Lambda or ExprKind.Pi or ExprKind.Let))
        {
            TookBindersForEqual = true;
        }

        return _t.App(_t.App(_t.Const(copy, _levels), variables.ToArray()), a.AsSpan(outer.NumParams));
    }

    /// <summary>replace_if_nested, for a new occurrence: copies all types declared together with the outer one.</summary>
    private Name Copy(List<Expr> variables, Inductive outer, Level[] levels, Expr[] given)
    {
        Name? result = null;
        foreach (Name name in outer.All)
        {
            Inductive source = (Inductive)env.Get(name);
            Name copy = NewName(name);
            _copies.Add((Exchange(_t.App(_t.Const(name, levels), given), variables, _params), copy));
            result = name == outer.Name ? copy : result;
            _members.Add(new Member(
                copy,
                Instance(source),
                Array.ConvertAll(source.Constructors, c => (_t.Names.ReplacePrefix(c, name, copy), Instance(env.Get(c)))),
                source));
        }

        return result ?? throw Bad($"'{outer.Name}' is not among its own mutual types");

        // instantiate_pi_params, closed again over the parameters of this declaration.
        Expr Instance(Constant c)
        {
            Expr type = _t.Substitute(c.Type, c.Params, levels);
            for (int i = 0; i < given.Length; i++)
            {
                type = type.Kind == ExprKind.Pi ? type.B : throw Bad($"'{c.Name}' has too few parameters");
            }

            return _t.Pi(variables, _t.Instantiate(type, given));
        }
    }

    /// <summary>mk_unique_name.</summary>
    private Name NewName(Name of)
    {
        while (true)
        {
            Name n = _t.Names.AppendIndex(_t.Names.ReplacePrefix(of, _t.Names.Anonymous, _reserved), _next++);
            if (env.Find(n) is null)
            {
                return n;
            }
        }
    }

    // ---------------------------------------------------------------- back to nested occurrences

    /// <summary>environment::add_inductive, the part after the larger declaration was added.</summary>
    private List<Constant> Restore(Environment made)
    {
        // mk_aux_rec_name_map: the recursors of the copies are called <first>.rec_1, <first>.rec_2, ...
        Dictionary<Name, Name> renamed = [];
        for (int k = 0; k < _copies.Count; k++)
        {
            renamed.Add(RecursorName(_copies[k].Copy), _t.Names.AppendIndex(RecursorName(_first.Name), k + 1));
        }

        Name[] all = Array.ConvertAll(types, t => t.Name);
        Environment result = new(env);
        List<Constant> added = [];
        foreach (Inductive t in types)
        {
            Inductive i = (Inductive)made.Get(t.Name);
            Put(new Inductive
            {
                Name = i.Name,
                Params = i.Params,
                Type = i.Type,
                NumParams = i.NumParams,
                NumIndices = i.NumIndices,
                All = all,
                Constructors = i.Constructors,
                NumNested = i.NumNested,
                IsRecursive = i.IsRecursive,
                IsReflexive = i.IsReflexive,
                IsImpredicative = i.IsImpredicative,
                IsK = i.IsK,
                HasProjections = i.HasProjections,
                HasEta = i.HasEta,
                HasLargeElim = i.HasLargeElim,
            });
        }

        // The parameters of the occurrences are not in the larger declaration, so they are checked here.
        if (run.Rules >= 38)
        {
            CheckOccurrences();
        }

        for (int k = 0; k < types.Length; k++)
        {
            foreach (Constructor c in constructors[k])
            {
                Constructor from = (Constructor)made.Get(c.Name);
                Put(new Constructor
                {
                    Name = from.Name,
                    Params = from.Params,
                    Type = RestoreTerm(from.Type, made, []),
                    Inductive = from.Inductive,
                    Index = from.Index,
                    NumParams = from.NumParams,
                    NumFields = from.NumFields,
                });
            }

            PutRecursor(RecursorName(types[k].Name));
        }

        foreach ((_, Name copy) in _copies)
        {
            PutRecursor(RecursorName(copy));
        }

        if (run.Rules < 38)
        {
            CheckOccurrences();
        }

        foreach (Constant c in added.Skip(types.Length))
        {
            Checker checker = new(run, result, c.Params);
            checker.Check(c.Type);
            if (c is Recursor r)
            {
                Array.ForEach(r.Rules, rule => checker.Check(rule.Value));
            }
        }

        return added;

        void Put(Constant c)
        {
            result.Add(c);
            added.Add(c);
        }

        void CheckOccurrences()
        {
            Checker checker = new(run, result, _first.Params);
            _copies.ForEach(c => checker.Check(c.Occurrence));
        }

        void PutRecursor(Name name)
        {
            Recursor r = (Recursor)made.Get(name);
            Put(new Recursor
            {
                Name = renamed.GetValueOrDefault(name, name),
                Params = r.Params,
                Type = RestoreTerm(r.Type, made, renamed),
                All = all,
                NumParams = r.NumParams,
                NumIndices = r.NumIndices,
                NumMotives = r.NumMotives,
                NumMinors = r.NumMinors,
                Rules = Array.ConvertAll(r.Rules, rule => new Rule(
                    Original(made, rule.Constructor)?.Constructor ?? rule.Constructor,
                    rule.NumFields,
                    RestoreTerm(rule.Value, made, renamed))),
                IsK = r.IsK,
            });
        }
    }

    /// <summary>get_nested_if_aux_constructor and restore_constructor_name.</summary>
    private (Expr Occurrence, Name Constructor)? Original(Environment made, Name constructor)
    {
        if (made.Find(constructor) is not Constructor c || _copies.Find(x => x.Copy == c.Inductive) is not ({ } occurrence, { } copy))
        {
            return null;
        }

        return (occurrence, _t.Names.ReplacePrefix(constructor, copy, Terms.Head(occurrence).Name));
    }

    /// <summary>restore_nested.</summary>
    private Expr RestoreTerm(Expr e, Environment made, Dictionary<Name, Name> renamed)
    {
        ExprKind kind = e.Kind;
        (List<Expr> variables, Expr rest) = Open(e);
        rest = _t.Replace(rest, (x, _) =>
        {
            if (x.Kind == ExprKind.Const && renamed.TryGetValue(x.Name, out Name? name))
            {
                return _t.Const(name, x.Levels);
            }

            Expr f = Terms.Head(x);
            if (f.Kind != ExprKind.Const)
            {
                return null;
            }

            if (_copies.Find(c => c.Copy == f.Name).Occurrence is Expr occurrence)
            {
                return _t.App(Exchange(occurrence, _params, variables), Rest(x));
            }

            if (Original(made, f.Name) is ({ } of, { } constructor))
            {
                Expr type = Exchange(of, _params, variables);
                Expr made = _t.App(_t.Const(constructor, Terms.Head(type).Levels), Terms.Arguments(type));
                return _t.App(made, Rest(x));
            }

            return null;
        });
        return _numParams == 0 ? rest : _t.Close(kind, variables, rest);

        ReadOnlySpan<Expr> Rest(Expr x)
        {
            Expr[] a = Terms.Arguments(x);
            return a.Length >= _numParams
                ? a.AsSpan(_numParams)
                : throw new CannotFinishException("a copy of a nested type without all its parameters");
        }
    }
}

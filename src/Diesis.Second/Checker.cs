// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Numerics;
using System.Runtime.CompilerServices;

namespace Diesis.Second;

/// <summary>
/// Types and definitional equality: kernel/type_checker.cpp, function by function and in its order
/// of questions. The caches are those of Lean's own type_checker::state.
/// </summary>
/// <param name="run">What does not change during a run.</param>
/// <param name="env">The constants that may be used.</param>
/// <param name="parameters">The declared universe parameters, or null if they are not looked at.</param>
/// <param name="native">Whether arithmetic on numerals is computed. Off while a definition is compared with it.</param>
internal sealed class Checker(Run run, Environment env, Name[]? parameters = null, bool native = true)
{
    private readonly Terms _t = run.Terms;
    private readonly Known _known = run.Known;
    private readonly int _rules = run.Rules;
    private readonly Dictionary<Expr, Expr> _inferred = [];
    private readonly Dictionary<Expr, Expr> _checked = [];
    private readonly Dictionary<Expr, Expr> _whnfCore = [];
    private readonly Dictionary<Expr, Expr> _whnf = [];
    private readonly Dictionary<Expr, Expr> _unfolded = [];
    private readonly Dictionary<Expr, bool> _unitLike = [];
    private readonly HashSet<(Expr, Expr)> _equal = [];
    private readonly HashSet<(Expr, Expr)> _different = [];
    private bool _eager;

    private static RefusedException Bad(string what) => new(what);

    private void Enter()
    {
        RuntimeHelpers.EnsureSufficientExecutionStack();
        run.Pause();
    }

    // ---------------------------------------------------------------- types

    /// <summary>The type of a term that is checked on the way (type_checker::check).</summary>
    public Expr Check(Expr e) => Infer(e, true);

    /// <summary>The type of a term known to be correct (type_checker::infer).</summary>
    public Expr Infer(Expr e) => Infer(e, false);

    /// <summary>infer_type_core.</summary>
    private Expr Infer(Expr e, bool check)
    {
        if (e.Loose != 0)
        {
            throw Bad("a loose bound variable");
        }

        Dictionary<Expr, Expr> cache = check ? _checked : _inferred;
        if (cache.TryGetValue(e, out Expr? type))
        {
            return type;
        }

        Enter();
        type = e.Kind switch
        {
            ExprKind.Nat => InferNat(e),
            ExprKind.String => _known.StringType(env, e),
            ExprKind.Bytes => _known.BytesType(env),
            ExprKind.MData => Infer(e.A, check),
            ExprKind.Proj => InferProj(e, check),
            ExprKind.FVar => e.A,
            ExprKind.Sort => InferSort(e, check),
            ExprKind.Const => InferConst(e, check),
            ExprKind.Lambda => InferLambda(e, check),
            ExprKind.Pi => InferPi(e, check),
            ExprKind.App => check ? CheckApp(e) : InferApp(e),
            ExprKind.Let => InferLet(e, check),
            _ => throw Bad("a loose bound variable"),
        };
        cache[e] = type;
        return type;
    }

    private Expr InferNat(Expr e)
    {
        Known.CheckSize(e.Number);
        return _known.NatType(env);
    }

    /// <summary>check_level.</summary>
    private void CheckLevel(Level l)
    {
        if (parameters is not null && Levels.UndeclaredParam(l, parameters) is Name unknown)
        {
            throw Bad($"undefined universe parameter '{unknown}'");
        }
    }

    private Expr InferSort(Expr e, bool check)
    {
        if (check)
        {
            CheckLevel(e.Level);
        }

        return _t.Sort(_t.Levels.Succ(e.Level));
    }

    /// <summary>infer_constant.</summary>
    private Expr InferConst(Expr e, bool check)
    {
        Constant c = env.Get(e.Name);
        if (c.Params.Length != e.Levels.Length)
        {
            throw Bad($"'{e.Name}' has {c.Params.Length} universe parameters, {e.Levels.Length} are given");
        }

        if (check)
        {
            Array.ForEach(e.Levels, CheckLevel);
        }

        return _t.Substitute(c.Type, c.Params, e.Levels);
    }

    /// <summary>infer_lambda.</summary>
    private Expr InferLambda(Expr e, bool check)
    {
        List<Expr> variables = [];
        for (; e.Kind == ExprKind.Lambda; e = e.B)
        {
            Expr domain = _t.Instantiate(e.A, variables);
            if (check)
            {
                EnsureSort(Infer(domain, true));
            }

            variables.Add(_t.FVar(domain));
        }

        Expr type = Infer(_t.Instantiate(e, variables), check);
        return _t.Pi(variables, CheapBeta(type));
    }

    /// <summary>infer_pi.</summary>
    private Expr InferPi(Expr e, bool check)
    {
        List<Expr> variables = [];
        List<Level> domains = [];
        for (; e.Kind == ExprKind.Pi; e = e.B)
        {
            Expr domain = _t.Instantiate(e.A, variables);
            domains.Add(EnsureSort(Infer(domain, check)).Level);
            variables.Add(_t.FVar(domain));
        }

        Level result = EnsureSort(Infer(_t.Instantiate(e, variables), check)).Level;
        for (int i = domains.Count - 1; i >= 0; i--)
        {
            result = _t.Levels.IMax(domains[i], result);
        }

        return _t.Sort(result);
    }

    /// <summary>infer_let.</summary>
    private Expr InferLet(Expr e, bool check)
    {
        List<Expr> variables = [];
        for (; e.Kind == ExprKind.Let; e = e.C)
        {
            Expr type = _t.Instantiate(e.A, variables);
            Expr value = _t.Instantiate(e.B, variables);
            if (check)
            {
                EnsureSort(Infer(type, true));
                if (!Equal(Infer(value, true), type))
                {
                    throw Bad("the value of a let has not the type given");
                }
            }

            variables.Add(_t.FVar(type, value));
        }

        Expr result = Infer(_t.Instantiate(e, variables), check);
        return _t.Close(ExprKind.Pi, variables, CheapBeta(result), dropUnusedLets: true);
    }

    /// <summary>infer_app with infer_only = false.</summary>
    private Expr CheckApp(Expr e)
    {
        Expr f = EnsurePi(Infer(e.A, true));
        Expr given = Infer(e.B, true);
        bool before = _eager;
        _eager |= Terms.Head(e.B) is { Kind: ExprKind.Const } head && head.Name == _known.EagerReduce
            && Terms.Arguments(e.B).Length == 2;
        bool fits = Equal(given, f.A);
        _eager = before;
        return fits ? _t.Instantiate(f.B, e.B) : throw Bad("an argument has not the type the function wants");
    }

    /// <summary>infer_app with infer_only = true.</summary>
    private Expr InferApp(Expr e)
    {
        Expr[] arguments = Terms.Arguments(e);
        Expr type = Infer(Terms.Head(e), false);
        int from = 0;
        for (int i = 0; i < arguments.Length; i++)
        {
            if (type.Kind != ExprKind.Pi)
            {
                type = EnsurePi(_t.Instantiate(type, arguments.AsSpan(from, i - from)));
                from = i;
            }

            type = type.B;
        }

        return _t.Instantiate(type, arguments.AsSpan(from));
    }

    /// <summary>infer_proj.</summary>
    private Expr InferProj(Expr e, bool check)
    {
        Expr type = Whnf(Infer(e.A, check));
        Expr head = Terms.Head(type);
        Expr[] arguments = Terms.Arguments(type);
        if (head.Kind != ExprKind.Const || head.Name != e.Name || env.Get(head.Name) is not Inductive s
            || (_rules >= 38 ? !s.HasProjections : s.Constructors.Length != 1)
            || arguments.Length != s.NumParams + s.NumIndices)
        {
            throw Bad($"a projection '{e.Name}' of something else");
        }

        Constant constructor = env.Get(s.Constructors[0]);
        Expr r = _t.Substitute(constructor.Type, constructor.Params, head.Levels);
        for (int i = 0; i < s.NumParams; i++)
        {
            r = _t.Instantiate(Field(r).B, arguments[i]);
        }

        // Up to 4.37 the fields of a proof must be proofs, for 4.38 no such type has projections.
        bool ofProof = _rules < 38 && IsProp(type);
        for (int i = 0; i < e.Index; i++)
        {
            r = Field(r);
            if (r.B.Loose == 0)
            {
                r = r.B;
                continue;
            }

            MustBeProof(r.A);
            r = _t.Instantiate(r.B, _t.Proj(e.Name, i, e.A));
        }

        r = Field(r).A;
        MustBeProof(r);
        return r;

        Expr Field(Expr t) => Whnf(t) is { Kind: ExprKind.Pi } pi ? pi : throw Bad($"'{e.Name}' has no field {e.Index}");

        void MustBeProof(Expr field)
        {
            if (ofProof && !IsProp(field))
            {
                throw Bad($"a projection of a proof of '{e.Name}' that is no proof");
            }
        }
    }

    /// <summary>instantiate.cpp, cheap_beta_reduce.</summary>
    private Expr CheapBeta(Expr e)
    {
        Expr f = Terms.Head(e);
        if (e.Kind != ExprKind.App || f.Kind != ExprKind.Lambda)
        {
            return e;
        }

        Expr[] arguments = Terms.Arguments(e);
        int i = 0;
        for (; f.Kind == ExprKind.Lambda && i < arguments.Length; i++)
        {
            f = f.B;
        }

        ReadOnlySpan<Expr> rest = arguments.AsSpan(i);
        return f.Loose == 0 ? _t.App(f, rest)
            : f.Kind == ExprKind.BVar ? _t.App(arguments[i - f.Index - 1], rest)
            : e;
    }

    /// <summary>ensure_sort_core.</summary>
    public Expr EnsureSort(Expr e) =>
        e.Kind == ExprKind.Sort || (e = Whnf(e)).Kind == ExprKind.Sort ? e : throw Bad("a type expected");

    /// <summary>ensure_pi_core.</summary>
    private Expr EnsurePi(Expr e) =>
        e.Kind == ExprKind.Pi || (e = Whnf(e)).Kind == ExprKind.Pi ? e : throw Bad("a function expected");

    /// <summary>is_prop: whether <paramref name="type"/> is a proposition.</summary>
    public bool IsProp(Expr type) => Levels.IsZero(EnsureSort(Infer(type)).Level);

    // ---------------------------------------------------------------- weak head normal form

    /// <summary>
    /// whnf. Its reduce_nat asks for the normal form of the first operand, which in <c>x + 100000</c> asks for that of
    /// <c>x + 99999</c>, and so on. Lean calls itself for each. Here the terms that wait for an operand are in a list,
    /// because the collector walks through all open calls each time. The order of the questions is the same.
    /// </summary>
    public Expr Whnf(Expr e)
    {
        if (Normal(ref e) is Expr known)
        {
            return known;
        }

        Enter();
        Stack<(Expr Asked, Expr Reached)>? waiting = null;
        Expr r = WhnfCore(e);
        while (true)
        {
            run.Pause();
            Expr? value = ReduceNative(r, out Expr? operand);
            if (operand is not null)
            {
                (waiting ??= []).Push((e, r));
                e = operand;
                r = WhnfCore(e);
                continue;
            }

            if (value is null && Unfold(r) is Expr next)
            {
                r = WhnfCore(next);
                continue;
            }

            r = value ?? r;
            _whnf[e] = r;
            if (waiting is null || !waiting.TryPop(out (Expr Asked, Expr Reached) last))
            {
                return r;
            }

            (e, r) = last;
        }
    }

    /// <summary>The easy cases of whnf and its cache: the normal form, or null if it is not known yet.</summary>
    private Expr? Normal(ref Expr e)
    {
        while (e.Kind == ExprKind.MData)
        {
            e = e.A;
        }

        return e.Kind is ExprKind.BVar or ExprKind.Sort or ExprKind.Pi or ExprKind.Nat or ExprKind.String or ExprKind.Bytes
            || (e.Kind == ExprKind.FVar && e.B is null) ? e : _whnf.GetValueOrDefault(e);
    }

    /// <summary>whnf_core: everything but unfolding definitions and arithmetic.</summary>
    private Expr WhnfCore(Expr e, bool cheapRec = false, bool cheapProj = false)
    {
        List<Expr>? begun = null;
        bool begin = true;
        while (true)
        {
            while (e.Kind == ExprKind.MData)
            {
                e = e.A;
            }

            if (e.Kind is not (ExprKind.App or ExprKind.Let or ExprKind.Proj) && (e.Kind != ExprKind.FVar || e.B is null))
            {
                break;
            }

            if (_whnfCore.TryGetValue(e, out Expr? known))
            {
                e = known;
                break;
            }

            // Lean keeps the result for the first term of a chain and for what a projection gives.
            if (begin)
            {
                Enter();
                (begun ??= []).Add(e);
            }

            begin = e.Kind == ExprKind.Proj;
            Expr? next = e.Kind switch
            {
                ExprKind.FVar => e.B,
                ExprKind.Let => _t.Instantiate(e.C, e.B),
                ExprKind.Proj => ReduceProj(e.Name, e.Index, cheapProj ? WhnfCore(e.A, cheapRec, true) : Whnf(e.A)),
                _ => StepApp(e, cheapRec, cheapProj),
            };
            if (next is null)
            {
                break;
            }

            run.Pause();
            e = next;
        }

        if (!cheapRec && !cheapProj)
        {
            begun?.ForEach(x => _whnfCore[x] = e);
        }

        return e;
    }

    /// <summary>whnf_core, the case of an application.</summary>
    private Expr? StepApp(Expr e, bool cheapRec, bool cheapProj)
    {
        Expr head = Terms.Head(e);
        Expr f = WhnfCore(head, cheapRec, cheapProj);
        if (f.Kind == ExprKind.Lambda)
        {
            Expr[] arguments = Terms.Arguments(e);
            int n = 0;
            for (; f.Kind == ExprKind.Lambda && n < arguments.Length; n++)
            {
                f = f.B;
            }

            return _t.App(_t.Instantiate(f, arguments.AsSpan(0, n)), arguments.AsSpan(n));
        }

        return f != head ? _t.App(f, Terms.Arguments(e)) : f.Kind == ExprKind.Const ? ReduceRecursor(e, f, cheapRec, cheapProj) : null;
    }

    /// <summary>reduce_recursor.</summary>
    private Expr? ReduceRecursor(Expr e, Expr head, bool cheapRec, bool cheapProj) =>
        (env.HasQuotients ? ReduceQuotient(e, head) : null) ?? (env.Find(head.Name) is Recursor r
            ? ReduceInductive(r, head, Terms.Arguments(e), x => cheapRec ? WhnfCore(x, cheapRec, cheapProj) : Whnf(x))
            : null);

    /// <summary>quot.h, quot_reduce_rec.</summary>
    private Expr? ReduceQuotient(Expr e, Expr head)
    {
        int major = head.Name == _known.QuotLift ? 5 : head.Name == _known.QuotInd ? 4 : -1;
        if (major < 0)
        {
            return null;
        }

        Expr[] arguments = Terms.Arguments(e);
        if (arguments.Length <= major)
        {
            return null;
        }

        Expr mk = Whnf(arguments[major]);
        Expr f = Terms.Head(mk);
        return f.Kind == ExprKind.Const && f.Name == _known.QuotMk && Terms.Arguments(mk).Length == 3
            ? _t.App(_t.App(arguments[3], mk.B), arguments.AsSpan(major + 1))
            : null;
    }

    /// <summary>inductive.h, inductive_reduce_rec.</summary>
    private Expr? ReduceInductive(Recursor r, Expr head, Expr[] arguments, Func<Expr, Expr> whnf)
    {
        if (arguments.Length <= r.MajorIndex || env.Get(r.Major) is not Inductive type
            || (_rules >= 38 && (r.Rules.Length == 0 || !type.HasLargeElim)))
        {
            return null;
        }

        Expr major = arguments[r.MajorIndex];
        if (r.IsK)
        {
            major = ToConstructorWhenK(type, r.NumParams, major, whnf);
        }

        if (_rules < 37 || !IsProp(Infer(major)))
        {
            major = whnf(major);
        }

        major = major.Kind switch
        {
            ExprKind.Nat => _known.NatToConstructor(env, major),
            ExprKind.String when _rules < 38 => whnf(_known.StringToList(env, major)),
            _ => ToConstructorWhenStructure(type, r, major, whnf),
        };
        Expr f = Terms.Head(major);
        Rule? rule = f.Kind == ExprKind.Const ? Array.Find(r.Rules, x => x.Constructor == f.Name) : null;
        Expr[] fields = Terms.Arguments(major);
        if (rule is null || rule.NumFields > fields.Length || head.Levels.Length != r.Params.Length)
        {
            return null;
        }

        Expr[] values =
            [.. arguments.AsSpan(0, r.NumParams + r.NumMotives + r.NumMinors), .. fields.AsSpan(fields.Length - rule.NumFields)];
        Expr body = rule.Value;
        for (int i = 0; i < values.Length; i++)
        {
            body = body.B;
        }

        return _t.App(
            _t.Instantiate(_t.Substitute(body, r.Params, head.Levels), values),
            arguments.AsSpan(r.MajorIndex + 1));
    }

    /// <summary>inductive.h, to_cnstr_when_K, and inductive.cpp, mk_nullary_cnstr.</summary>
    private Expr ToConstructorWhenK(Inductive type, int numParams, Expr e, Func<Expr, Expr> whnf)
    {
        Expr t = whnf(Infer(e));
        Expr head = Terms.Head(t);
        if (head.Kind != ExprKind.Const || head.Name != type.Name || type.Constructors.Length == 0)
        {
            return e;
        }

        Expr made = _t.App(_t.Const(type.Constructors[0], head.Levels), Terms.Arguments(t).AsSpan(0, numParams));
        return Equal(t, Infer(made)) ? made : e;
    }

    /// <summary>
    /// Whether every element is the constructor applied to its projections: inductive.cpp, has_eta,
    /// and up to 4.37 is_non_rec_structure.
    /// </summary>
    private bool HasEta(Constant? c) => c is Inductive s
        && (_rules >= 38 ? s.HasEta : s.Constructors.Length == 1 && s.NumIndices == 0 && !s.IsRecursive);

    /// <summary>inductive.h, to_cnstr_when_structure, and inductive.cpp, expand_eta_struct.</summary>
    private Expr ToConstructorWhenStructure(Inductive type, Recursor r, Expr e, Func<Expr, Expr> whnf)
    {
        if (!HasEta(type) || (Terms.Head(e) is { Kind: ExprKind.Const } f && env.Find(f.Name) is Constructor))
        {
            return e;
        }

        Expr t = whnf(Infer(e));
        Expr head = Terms.Head(t);
        if (head.Kind != ExprKind.Const || head.Name != type.Name)
        {
            return e;
        }

        // A structure in Prop whose recursor only gives proofs is left alone. How that is seen
        // differs: 4.36 asks for Prop, 4.37 counts universe parameters, 4.38 has a flag.
        if ((_rules == 36 && IsProp(t)) || (_rules == 37 && r.Params.Length == env.Get(r.All[0]).Params.Length))
        {
            return e;
        }

        Constructor c = (Constructor)env.Get(type.Constructors[0]);
        Expr made = _t.App(_t.Const(c.Name, head.Levels), Terms.Arguments(t).AsSpan(0, c.NumParams));
        for (int i = 0; i < c.NumFields; i++)
        {
            made = _t.App(made, _t.Proj(type.Name, i, e));
        }

        return made;
    }

    /// <summary>reduce_proj_core.</summary>
    private Expr? ReduceProj(Name structure, int field, Expr of)
    {
        if (of.Kind == ExprKind.String && _rules < 38)
        {
            of = Whnf(_known.StringToList(env, of));
        }

        if (of.Kind is ExprKind.String or ExprKind.Bytes)
        {
            return _known.LiteralField(env, structure, field, of);
        }

        Expr f = Terms.Head(of);
        if (f.Kind != ExprKind.Const || env.Get(f.Name) is not Constructor c || c.Inductive != structure)
        {
            return null;
        }

        Expr[] arguments = Terms.Arguments(of);
        return (long)c.NumParams + field < arguments.Length ? arguments[c.NumParams + field] : null;
    }

    /// <summary>is_delta: the definition a term begins with.</summary>
    private Definition? Unfoldable(Expr e) =>
        Terms.Head(e) is { Kind: ExprKind.Const } f && env.Find(f.Name) is Definition { IsOpaque: false } d
        && (!d.IsTheorem || _rules < 38) && f.Levels.Length == d.Params.Length ? d : null;

    /// <summary>unfold_definition.</summary>
    private Expr? Unfold(Expr e)
    {
        if (Unfoldable(e) is not Definition d)
        {
            return null;
        }

        Expr f = Terms.Head(e);
        if (!_unfolded.TryGetValue(f, out Expr? value))
        {
            value = _t.Substitute(d.Value, d.Params, f.Levels);
            _unfolded.Add(f, value);
        }

        return _t.App(value, Terms.Arguments(e));
    }

    /// <summary>reduce_nat, for the operations whose definition in the file is known to give the same.</summary>
    private Expr? ReduceNative(Expr e)
    {
        Expr? value = ReduceNative(e, out Expr? operand);
        if (operand is null)
        {
            return value;
        }

        Whnf(operand);
        return ReduceNative(e, out _);
    }

    /// <summary>The same, or in <paramref name="operand"/> the first operand if its normal form is not known yet.</summary>
    private Expr? ReduceNative(Expr e, out Expr? operand)
    {
        operand = null;
        if (e.Kind != ExprKind.App)
        {
            return null;
        }

        // Lean asks for one argument or two before it looks at anything else.
        (Expr head, Expr left, Expr? right) = e.A.Kind == ExprKind.App ? (e.A.A, e.A.B, e.B) : (e.A, e.B, null);
        if (head.Kind != ExprKind.Const || head.Levels.Length != 0)
        {
            return null;
        }

        if (head.Name == _known.Succ && right is null)
        {
            return First(out operand) is Expr f && Numeral(f) is BigInteger n ? Computed(n + 1) : null;
        }

        if (!native || _known.Operation(env, head.Name, right is null ? 1 : 2) is not Operation operation)
        {
            return null;
        }

        if (First(out operand) is not Expr a)
        {
            return null;
        }

        if (operation.OnBytes)
        {
            if (a.Kind != ExprKind.Bytes)
            {
                return null;
            }

            if (right is null)
            {
                return _t.Nat(a.Bytes.Length);
            }

            return Numeral(Whnf(right)) is BigInteger at ? _t.Nat(at < a.Bytes.Length ? a.Bytes[(int)at] : 0) : null;
        }

        if (Numeral(a) is not BigInteger x || Numeral(Whnf(right!)) is not BigInteger y)
        {
            return null;
        }

        return operation.Test is not null
            ? _t.Const(operation.Test(x, y) ? _known.True : _known.False)
            : Computed(operation.Compute!(x, y));

        Expr? First(out Expr? unknown)
        {
            Expr first = left;
            Expr? normal = Normal(ref first);
            unknown = normal is null ? first : null;
            return normal;
        }

        Expr Computed(BigInteger value)
        {
            Known.CheckSize(value);
            return _t.Nat(value);
        }
    }

    /// <summary>get_nat_val: the number a term is written as, a literal or <c>Nat.zero</c>.</summary>
    private BigInteger? Numeral(Expr e) =>
        e.Kind == ExprKind.Nat ? e.Number : IsZeroConstant(e) ? BigInteger.Zero : null;

    private bool IsZeroConstant(Expr e) =>
        e.Kind == ExprKind.Const && e.Name == _known.Zero && e.Levels.Length == 0 && _known.HasNat(env);

    // ---------------------------------------------------------------- definitional equality

    /// <summary>is_def_eq.</summary>
    public bool Equal(Expr a, Expr b)
    {
        bool equal = EqualCore(a, b);
        if (equal)
        {
            _equal.Add(Ordered(a, b));
        }

        return equal;
    }

    private static (Expr, Expr) Ordered(Expr a, Expr b) => a.Hash <= b.Hash ? (a, b) : (b, a);

    /// <summary>quick_is_def_eq.</summary>
    private bool? Quick(Expr a, Expr b)
    {
        if (a == b || _equal.Contains(Ordered(a, b)))
        {
            return true;
        }

        if (a.Kind != b.Kind)
        {
            return null;
        }

        return a.Kind switch
        {
            ExprKind.Lambda or ExprKind.Pi => EqualBinders(a, b),
            ExprKind.Sort => _t.Levels.Equal(a.Level, b.Level),
            ExprKind.MData => Equal(a.A, b.A),
            ExprKind.Nat or ExprKind.String or ExprKind.Bytes => false,
            _ => null,
        };
    }

    /// <summary>is_def_eq_binding.</summary>
    private bool EqualBinders(Expr a, Expr b)
    {
        ExprKind kind = a.Kind;
        List<Expr> variables = [];
        do
        {
            Expr type = _t.Instantiate(b.A, variables);
            if (a.A != b.A && !Equal(_t.Instantiate(a.A, variables), type))
            {
                return false;
            }

            variables.Add(_t.FVar(type));
            (a, b) = (a.B, b.B);
        }
        while (a.Kind == kind && b.Kind == kind);
        return Equal(_t.Instantiate(a, variables), _t.Instantiate(b, variables));
    }

    /// <summary>is_def_eq_core.</summary>
    private bool EqualCore(Expr a, Expr b)
    {
        Enter();
        if (Quick(a, b) is bool quick)
        {
            return quick;
        }

        if ((!a.HasFVar || _eager) && IsTrue(b) && IsTrue(Whnf(a)))
        {
            return true;
        }

        // From 4.37 on two proofs are compared by their types before anything is reduced.
        if (_rules >= 37 && EqualProofs(a, b) is bool early)
        {
            return early;
        }

        Expr x = WhnfCore(a, cheapProj: true), y = WhnfCore(b, cheapProj: true);
        if ((x != a || y != b) && Quick(x, y) is bool again)
        {
            return again;
        }

        if (_rules < 37 && EqualProofs(x, y) is bool late)
        {
            return late;
        }

        if (LazyDelta(ref x, ref y) is bool unfolded)
        {
            return unfolded;
        }

        if (x.Kind == ExprKind.Const && y.Kind == ExprKind.Const && x.Name == y.Name && _t.Levels.Equal(x.Levels, y.Levels))
        {
            return true;
        }

        if (x.Kind == ExprKind.FVar && x == y)
        {
            return true;
        }

        if (x.Kind == ExprKind.Proj && y.Kind == ExprKind.Proj && x.Name == y.Name && x.Index == y.Index
            && LazyDeltaProj(x.A, y.A, x.Name, x.Index))
        {
            return true;
        }

        Expr x2 = WhnfCore(x), y2 = WhnfCore(y);
        if (x2 != x || y2 != y)
        {
            return EqualCore(x2, y2);
        }

        if (EqualApps(x, y) || EtaExpansion(x, y) || EtaExpansion(y, x) || EtaStruct(x, y) || EtaStruct(y, x))
        {
            return true;
        }

        return (_rules < 38 ? (StringExpansion(x, y) ?? StringExpansion(y, x)) : null) ?? EqualUnits(x, y);
    }

    private bool IsTrue(Expr e) => e.Kind == ExprKind.Const && e.Name == _known.True;

    /// <summary>is_def_eq_proof_irrel.</summary>
    private bool? EqualProofs(Expr a, Expr b)
    {
        Expr type = Infer(a);
        return IsProp(type) ? Equal(type, Infer(b)) : null;
    }

    /// <summary>is_def_eq_app.</summary>
    private bool EqualApps(Expr a, Expr b)
    {
        if (a.Kind != ExprKind.App || b.Kind != ExprKind.App)
        {
            return false;
        }

        Expr[] x = Terms.Arguments(a), y = Terms.Arguments(b);
        return Equal(Terms.Head(a), Terms.Head(b)) && x.Length == y.Length && x.Zip(y).All(p => Equal(p.First, p.Second));
    }

    /// <summary>is_def_eq_args, from the last argument to the first.</summary>
    private bool EqualArguments(Expr a, Expr b)
    {
        for (; a.Kind == ExprKind.App && b.Kind == ExprKind.App; a = a.A, b = b.A)
        {
            if (!Equal(a.B, b.B))
            {
                return false;
            }
        }

        return a.Kind != ExprKind.App && b.Kind != ExprKind.App;
    }

    /// <summary>try_eta_expansion_core.</summary>
    private bool EtaExpansion(Expr a, Expr b)
    {
        if (a.Kind == ExprKind.Lambda && b.Kind != ExprKind.Lambda)
        {
            Expr type = Whnf(Infer(b));
            return type.Kind == ExprKind.Pi && Equal(a, _t.Lambda(type.A, _t.App(b, _t.BVar(0))));
        }

        return _rules >= 38 && ExpandRecursor(b) is Expr expanded && Equal(a, expanded);
    }

    /// <summary>eta_expand_iota_reduce_recursor.</summary>
    private Expr? ExpandRecursor(Expr e)
    {
        Expr head = Terms.Head(e);
        if (head.Kind != ExprKind.Const || env.Get(head.Name) is not Recursor r)
        {
            return null;
        }

        int missing = r.MajorIndex + 1 - Terms.Arguments(e).Length;
        if (missing <= 0 || (!r.IsK && !HasEta(env.Find(r.Major))))
        {
            return null;
        }

        Expr type = Whnf(Infer(e));
        List<Expr> variables = [];
        for (; missing > 0; missing--)
        {
            if (type.Kind != ExprKind.Pi)
            {
                return null;
            }

            variables.Add(_t.FVar(type.A));
            type = Whnf(_t.Instantiate(type.B, variables[^1]));
        }

        Expr full = _t.App(e, [.. variables]);
        return ReduceInductive(r, head, Terms.Arguments(full), Whnf) is Expr reduced ? _t.Lambda(variables, reduced) : null;
    }

    /// <summary>try_eta_struct_core: whether b is <c>mk a.1 ... a.n</c>.</summary>
    private bool EtaStruct(Expr a, Expr b)
    {
        Expr head = Terms.Head(b);
        if (head.Kind != ExprKind.Const || env.Get(head.Name) is not Constructor c || !HasEta(env.Find(c.Inductive)))
        {
            return false;
        }

        int missing = c.NumParams + c.NumFields - Terms.Arguments(b).Length;
        if (_rules < 37 && missing != 0)
        {
            return false;
        }

        Expr type = Infer(b);
        if (!Equal(Infer(a), type))
        {
            return false;
        }

        if (missing > 0)
        {
            for (; type.Kind == ExprKind.Pi; missing--)
            {
                Expr x = _t.FVar(type.A);
                (a, b) = (_t.App(a, x), _t.App(b, x));
                type = _t.Instantiate(type.B, x);
            }
        }

        if (missing != 0)
        {
            throw new CannotFinishException($"'{c.Name}' has an unexpected number of arguments");
        }

        Expr[] arguments = Terms.Arguments(b);
        for (int i = c.NumParams; i < arguments.Length; i++)
        {
            if (!Equal(_t.Proj(c.Inductive, i - c.NumParams, a), arguments[i]))
            {
                return false;
            }
        }

        return true;
    }

    /// <summary>try_string_lit_expansion_core, up to 4.37.</summary>
    private bool? StringExpansion(Expr a, Expr b) =>
        a.Kind == ExprKind.String && b.Kind == ExprKind.App && b.A.Kind == ExprKind.Const && b.A.Name == _known.StringOfList
            && b.A.Levels.Length == 0
            ? EqualCore(Whnf(_known.StringToList(env, a)), b)
            : null;

    /// <summary>is_def_eq_unit_like.</summary>
    private bool EqualUnits(Expr a, Expr b)
    {
        Expr type = Whnf(Infer(a));
        bool unit = _rules >= 38
            ? IsUnitLike(type)
            : Terms.Head(type) is { Kind: ExprKind.Const } f && env.Find(f.Name) is Inductive s && HasEta(s)
                && env.Get(s.Constructors[0]) is Constructor { NumFields: 0 };
        return unit && EqualCore(type, Infer(b));
    }

    /// <summary>is_unit_like, from 4.38 on: a structure whose fields are proofs or unit-like.</summary>
    private bool IsUnitLike(Expr type)
    {
        if (_unitLike.TryGetValue(type, out bool known))
        {
            return known;
        }

        Enter();
        bool unit = true;
        Expr t = Whnf(type);
        while (t.Kind == ExprKind.Pi)
        {
            t = Whnf(_t.Instantiate(t.B, _t.FVar(t.A)));
        }

        Expr head = Terms.Head(t);
        if (head.Kind != ExprKind.Const || env.Find(head.Name) is not Inductive s || !HasEta(s))
        {
            unit = false;
        }
        else
        {
            Constant c = env.Get(s.Constructors[0]);
            Expr fields = _t.Substitute(c.Type, c.Params, head.Levels);
            Expr[] arguments = Terms.Arguments(t);
            for (int i = 0; i < arguments.Length; i++)
            {
                fields = fields.B;
            }

            fields = _t.Instantiate(fields, arguments);
            while (unit && fields.Kind == ExprKind.Pi)
            {
                unit = IsProp(fields.A) || IsUnitLike(fields.A);
                fields = Whnf(_t.Instantiate(fields.B, _t.FVar(fields.A)));
            }
        }

        _unitLike[type] = unit;
        return unit;
    }

    /// <summary>is_def_eq_offset: <c>n + 1</c> against <c>m + 1</c>.</summary>
    private bool? EqualOffset(Expr a, Expr b)
    {
        if (Numeral(a) is { IsZero: true } && Numeral(b) is { IsZero: true })
        {
            return true;
        }

        return Predecessor(a) is Expr x && Predecessor(b) is Expr y ? EqualCore(x, y) : null;

        Expr? Predecessor(Expr e) =>
            e.Kind == ExprKind.Nat ? (e.Number.IsZero ? null : _t.Nat(e.Number - 1))
            : e.Kind == ExprKind.App && e.A.Kind == ExprKind.Const && e.A.Name == _known.Succ && e.A.Levels.Length == 0
                && _known.HasNat(env) ? e.B : null;
    }

    /// <summary>lazy_delta_reduction. True or false if it decides, otherwise null and both sides are updated.</summary>
    private bool? LazyDelta(ref Expr a, ref Expr b)
    {
        while (true)
        {
            run.Pause();
            if (EqualOffset(a, b) is bool offset)
            {
                return offset;
            }

            if ((!a.HasFVar && !b.HasFVar) || _eager)
            {
                if (ReduceNative(a) is Expr x)
                {
                    return EqualCore(x, b);
                }

                if (ReduceNative(b) is Expr y)
                {
                    return EqualCore(a, y);
                }
            }

            if (!DeltaStep(ref a, ref b, out bool? decided))
            {
                return null;
            }

            if (decided is not null)
            {
                return decided;
            }
        }
    }

    /// <summary>lazy_delta_reduction_step. False if neither side begins with a definition.</summary>
    private bool DeltaStep(ref Expr a, ref Expr b, out bool? decided)
    {
        decided = null;
        Definition? f = Unfoldable(a), g = Unfoldable(b);
        if (f is null && g is null)
        {
            return false;
        }

        if (g is null && ReduceHeadProj(b) is Expr b2)
        {
            b = b2;
        }
        else if (f is null && ReduceHeadProj(a) is Expr a2)
        {
            a = a2;
        }
        else if (g is null || (f is not null && f.Hint > g.Hint))
        {
            a = Next(a);
        }
        else if (f is null || g.Hint > f.Hint)
        {
            b = Next(b);
        }
        else
        {
            // The same definition on both sides: its arguments may already decide.
            if (f == g && a.Kind == ExprKind.App && b.Kind == ExprKind.App
                && f.Hint is not (Definition.Last or Definition.Abbreviation) && !_different.Contains(Ordered(a, b)))
            {
                if (_t.Levels.Equal(Terms.Head(a).Levels, Terms.Head(b).Levels) && EqualArguments(a, b))
                {
                    decided = true;
                    return true;
                }

                _different.Add(Ordered(a, b));
            }

            a = Next(a);
            b = Next(b);
        }

        decided = Quick(a, b);
        return true;

        Expr Next(Expr e) => WhnfCore(Unfold(e)!, cheapProj: true);
    }

    /// <summary>try_unfold_proj_app.</summary>
    private Expr? ReduceHeadProj(Expr e) =>
        Terms.Head(e).Kind == ExprKind.Proj && WhnfCore(e) is Expr r && r != e ? r : null;

    /// <summary>lazy_delta_proj_reduction.</summary>
    private bool LazyDeltaProj(Expr a, Expr b, Name structure, int field)
    {
        while (DeltaStep(ref a, ref b, out bool? decided))
        {
            if (decided == true)
            {
                return true;
            }

            if (decided == false)
            {
                break;
            }
        }

        return ReduceProj(structure, field, a) is Expr x && ReduceProj(structure, field, b) is Expr y
            ? EqualCore(x, y)
            : EqualCore(a, b);
    }
}

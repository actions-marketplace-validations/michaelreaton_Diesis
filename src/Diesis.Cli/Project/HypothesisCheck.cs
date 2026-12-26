// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Runtime.CompilerServices;
using Diesis.Load;

namespace Diesis.Cli.Project;

/// <summary>
/// Looks for theorems whose hypotheses contradict each other. Such a theorem is true and says nothing.
/// </summary>
/// <remarks>
/// <para>
/// A theorem <c>∀ hypotheses, C</c> of this kind is often proved by finding the contradiction. So its proof is taken apart, and where
/// the proof allows it, turned into one of <c>∀ hypotheses, False</c>. Only when the kernel has accepted
/// that as a theorem is anything said. The rules here can therefore be bold: a
/// wrong one gives a term the kernel refuses.
/// </para>
/// <para>
/// Nothing found means nothing. The hypotheses can contradict each other in a way the proof does not show.
/// </para>
/// </remarks>
internal sealed class HypothesisCheck
{
    /// <summary>
    /// Kernel steps for each question. Running out means that nothing is said about the theorem. It is what <c>--compare</c>
    /// takes for a question of the same kind.
    /// </summary>
    public const long Steps = Compare.CompareOptions.DefaultSteps;

    private readonly TypeChecker _checker;
    private readonly NameTable _names;
    private readonly LevelArena _levels;
    private readonly ExprArena _terms;
    private readonly NameId _false, _not, _absurd, _prefix;

    private readonly Dictionary<int, Eliminator?> _eliminators = [];
    private readonly Dictionary<int, IReadOnlyList<(int Argument, int Binders)>> _refutations = [];

    // By term: the proof of False made from it, or null when there is none. A term and its
    // proof stand under the same binders, so the place where the term occurs does not matter.
    private readonly Dictionary<uint, ExprId?> _made = [];
    private long _asked;

    public HypothesisCheck(ExportFile file, TypeChecker checker)
    {
        _checker = checker;
        _names = file.Names;
        _levels = file.Levels;
        _terms = file.Exprs;
        _false = _names.FromParts("False");
        _not = _names.FromParts("Not");
        _absurd = _names.FromParts("absurd");
        _prefix = _names.FromParts("diesis hypotheses");
    }

    /// <summary>A constant that gives a value of any type (its motive) when each of its minor premises gives one.</summary>
    /// <param name="Arity">How many arguments it takes.</param>
    /// <param name="Motive">Which argument the motive is, and how many arguments that has itself.</param>
    /// <param name="MotiveLevel">Which of the constant's universes the motive lives in, or -1 for propositions.</param>
    /// <param name="Minors">The minor premises: which argument each is, and for each of its own whether it is a value of the motive.</param>
    private sealed record Eliminator(int Arity, int Motive, int MotiveArity, int MotiveLevel, IReadOnlyList<(int Argument, bool[] Fields)> Minors);

    /// <summary>
    /// The places among the theorem's hypotheses of those the kernel has derived <c>False</c> from, or null when no contradiction was found.
    /// Places and no names: terms that differ in the names of their variables alone are one term here, with the names of the first.
    /// </summary>
    public IReadOnlyList<int>? ContradictionIn(ExportedTheorem theorem)
    {
        if (_checker.Environment.Find(_false) is null) return null;
        var binders = new List<ExprId>();
        ExprId conclusion = theorem.Type, proof = theorem.Value;
        while (_terms.Kind(conclusion) == ExprKind.ForallE && _terms.Kind(proof) == ExprKind.Lam)
        {
            binders.Add(conclusion);
            conclusion = _terms.BindingBody(conclusion);
            proof = _terms.BindingBody(proof);
        }
        if (binders.Count == 0 || IsForAnything(conclusion) || Falsehood(proof) is not { } made) return null;

        // A theorem that concludes False is a refutation, and says a lot.
        if (Accepts(theorem.LevelParams, binders, Arrow(conclusion, False()), Lambda(conclusion, _terms.BVar(0)))) return null;
        return Accepts(theorem.LevelParams, binders, False(), made) ? Used(binders, made) : null;
    }

    // `x ∈ [] → P` for a P that the caller chooses is there to be used with a contradiction.
    private bool IsForAnything(ExprId conclusion)
    {
        while (_terms.Kind(conclusion) == ExprKind.App) conclusion = _terms.AppFn(conclusion);
        return _terms.Kind(conclusion) == ExprKind.BVar;
    }

    private bool Accepts(NameId[] levelParams, List<ExprId> binders, ExprId statement, ExprId proof)
    {
        for (int i = binders.Count - 1; i >= 0; i--)
        {
            statement = _terms.Forall(_terms.BinderName(binders[i]), _terms.BindingDomain(binders[i]), statement);
            proof = _terms.Lam(_terms.BinderName(binders[i]), _terms.BindingDomain(binders[i]), proof);
        }
        long before = _checker.FuelPerDeclaration;
        _checker.FuelPerDeclaration = Math.Min(before, Steps);
        try
        {
            NameId name;
            do name = _names.Num(_prefix, _asked++);
            while (_checker.Environment.Find(name) is not null);
            _checker.AddDeclaration(ConstantKind.Theorem, name, levelParams, statement, proof);
            return true;
        }
        catch (Exception ex) when (ex is TypeCheckException or BudgetExceededException)
        {
            return false;
        }
        finally
        {
            _checker.FuelPerDeclaration = before;
        }
    }

    // ---- making a proof of False out of a proof

    private ExprId? Falsehood(ExprId proof)
    {
        ExprKind kind = _terms.Kind(proof);
        if (kind is not (ExprKind.App or ExprKind.Lam or ExprKind.LetE or ExprKind.Proj)) return null;
        if (_made.TryGetValue(proof.Value, out ExprId? known)) return known;
        // Too deep a proof is one nothing is said about.
        if (!RuntimeHelpers.TryEnsureSufficientExecutionStack()) return null;
        return _made[proof.Value] = kind switch
        {
            ExprKind.Proj => Falsehood(_terms.ProjExpr(proof)),
            ExprKind.Lam => Falsehood(_terms.BindingBody(proof)) is { } inner ? WithoutBinder(inner) : null,
            ExprKind.LetE => Falsehood(_terms.LetValue(proof)) ?? (Falsehood(_terms.LetBody(proof)) is { } body
                ? _terms.Let(_terms.BinderName(proof), _terms.LetType(proof), _terms.LetValue(proof), body) : null),
            _ => InApplication(proof),
        };
    }

    // What was derived under a binder holds without it if it does not use it.
    private ExprId? WithoutBinder(ExprId under)
    {
        if (_terms.LooseBVars(under) == 0) return under;
        ExprId without = Subst.Instantiate1(_terms, under, _terms.FVar(0));
        return _terms.HasFVar(without) ? null : without;
    }

    private ExprId? WithoutBinders(ExprId function, int binders)
    {
        if (binders == 0) return function;
        return _terms.Kind(function) == ExprKind.Lam && WithoutBinders(_terms.BindingBody(function), binders - 1) is { } inner ? WithoutBinder(inner) : null;
    }

    private ExprId? InApplication(ExprId application)
    {
        ExprId head = application;
        var arguments = new List<ExprId>();
        for (; _terms.Kind(head) == ExprKind.App; head = _terms.AppFn(head)) arguments.Add(_terms.AppArg(head));
        arguments.Reverse();

        // Something used in the proof can itself be, or contain, a proof of False.
        foreach (ExprId argument in arguments)
            if (Falsehood(argument) is { } made) return made;

        if (_terms.Kind(head) == ExprKind.Lam)
        {
            var binders = new List<ExprId>();
            ExprId body = head;
            for (; _terms.Kind(body) == ExprKind.Lam && binders.Count < arguments.Count; body = _terms.BindingBody(body)) binders.Add(body);
            if (binders.Count < arguments.Count || Falsehood(body) is not { } made) return null;
            for (int i = binders.Count - 1; i >= 0; i--) made = _terms.Lam(_terms.BinderName(binders[i]), _terms.BindingDomain(binders[i]), made);
            return Apply(made, arguments);
        }
        if (_terms.Kind(head) != ExprKind.Const) return null;
        NameId name = _terms.ConstName(head);
        // An argument that has to prove False, or A → False without use of the A, says it itself.
        if (!_refutations.TryGetValue(name.Value, out IReadOnlyList<(int, int)>? refutations)) _refutations[name.Value] = refutations = Refutations(name);
        foreach ((int argument, int binders) in refutations)
            if (argument < arguments.Count && WithoutBinders(arguments[argument], binders) is { } made) return made;
        // absurd {a b} (yes : a) (no : ¬a) : b
        if (name == _absurd && arguments.Count >= 4) return _terms.App(arguments[3], arguments[2]);

        if (!_eliminators.TryGetValue(name.Value, out Eliminator? eliminator)) _eliminators[name.Value] = eliminator = Shape(name);
        return eliminator is not null && arguments.Count >= eliminator.Arity ? Eliminate(head, arguments, eliminator) : null;
    }

    private ExprId Apply(ExprId function, List<ExprId> arguments)
    {
        foreach (ExprId argument in arguments) function = _terms.App(function, argument);
        return function;
    }

    // The same case distinction, with False as its motive and in each case a proof of False.
    private ExprId? Eliminate(ExprId head, List<ExprId> arguments, Eliminator eliminator)
    {
        int extra = arguments.Count - eliminator.Arity;
        if (FalseMotive(arguments[eliminator.Motive], eliminator.MotiveArity, extra) is not { } motive) return null;
        var changed = new List<ExprId>(arguments) { [eliminator.Motive] = motive };
        foreach ((int argument, bool[] fields) in eliminator.Minors)
        {
            if (InCase(arguments[argument], fields, 0, extra) is not { } made) return null;
            changed[argument] = made;
        }
        LevelId[] levels = _terms.ConstLevels(head).ToArray();
        if (eliminator.MotiveLevel >= 0) levels[eliminator.MotiveLevel] = LevelArena.Zero;
        return Apply(_terms.Const(_terms.ConstName(head), levels), changed);
    }

    // fun indices => A → B → C becomes fun indices => A → B → False, for as many as there are arguments beyond the last.
    private ExprId? FalseMotive(ExprId motive, int arity, int extra)
    {
        if (arity == 0) return FalseAfter(motive, extra);
        if (_terms.Kind(motive) != ExprKind.Lam || FalseMotive(_terms.BindingBody(motive), arity - 1, extra) is not { } body) return null;
        return _terms.Lam(_terms.BinderName(motive), _terms.BindingDomain(motive), body);
    }

    private ExprId? FalseAfter(ExprId type, int arrows)
    {
        if (arrows == 0) return False();
        if (_terms.Kind(type) != ExprKind.ForallE || FalseAfter(_terms.BindingBody(type), arrows - 1) is not { } body) return null;
        return _terms.Forall(_terms.BinderName(type), _terms.BindingDomain(type), body);
    }

    private ExprId? InCase(ExprId minor, bool[] fields, int at, int extra)
    {
        if (at == fields.Length + extra) return Falsehood(minor);
        if (_terms.Kind(minor) != ExprKind.Lam || InCase(_terms.BindingBody(minor), fields, at + 1, extra) is not { } body) return null;
        bool isOfMotive = at < fields.Length && fields[at];
        return _terms.Lam(_terms.BinderName(minor), isOfMotive ? False() : _terms.BindingDomain(minor), body);
    }

    // Which arguments of a constant prove False, or something → False, by the constant's type.
    private List<(int Argument, int Binders)> Refutations(NameId name)
    {
        var found = new List<(int, int)>();
        if (_checker.Environment.Find(name) is not { } constant) return found;
        int argument = 0;
        for (ExprId type = constant.Type; _terms.Kind(type) == ExprKind.ForallE; type = _terms.BindingBody(type), argument++)
        {
            ExprId domain = _terms.BindingDomain(type);
            int binders = 0;
            for (; _terms.Kind(domain) == ExprKind.ForallE; domain = _terms.BindingBody(domain)) binders++;
            if (IsConstant(domain, _false)) found.Add((argument, binders));
            else if (_terms.Kind(domain) == ExprKind.App && IsConstant(_terms.AppFn(domain), _not)) found.Add((argument, binders + 1));
        }
        return found;

        bool IsConstant(ExprId term, NameId constant) => _terms.Kind(term) == ExprKind.Const && _terms.ConstName(term) == constant;
    }

    // Read off the constant's type: its result is the motive, or what a noConfusion makes of it.
    private Eliminator? Shape(NameId name)
    {
        if (_checker.Environment.Find(name) is not { } constant) return null;
        var domains = new List<ExprId>();
        ExprId result = constant.Type;
        for (; _terms.Kind(result) == ExprKind.ForallE; result = _terms.BindingBody(result)) domains.Add(_terms.BindingDomain(result));
        ExprId head = Head(result);
        int motive = -1;
        if (_terms.Kind(head) == ExprKind.BVar) motive = domains.Count - 1 - (int)_terms.BVarIndex(head);
        else if (_terms.Kind(head) == ExprKind.Const && LeanName.Format(_names, _terms.ConstName(head)).EndsWith(".noConfusionType", StringComparison.Ordinal))
        {
            for (ExprId at = result; _terms.Kind(at) == ExprKind.App; at = _terms.AppFn(at))
                if (_terms.Kind(_terms.AppArg(at)) == ExprKind.BVar && domains.Count - 1 - (int)_terms.BVarIndex(_terms.AppArg(at)) is >= 0 and int place
                    && _terms.Kind(domains[place]) == ExprKind.Sort) motive = place;
        }
        if (motive < 0) return null;

        ExprId sort = domains[motive];
        int arity = 0;
        for (; _terms.Kind(sort) == ExprKind.ForallE; sort = _terms.BindingBody(sort)) arity++;
        if (_terms.Kind(sort) != ExprKind.Sort) return null;
        LevelId level = _terms.SortLevel(sort);
        int motiveLevel = -1;
        if (_levels.Kind(level) == LevelKind.Param) motiveLevel = Array.IndexOf(constant.LevelParams, _levels.ParamName(level));
        else if (!_levels.IsZero(level)) return null;

        var minors = new List<(int, bool[])>();
        for (int i = motive + 1; i < domains.Count; i++)
        {
            var fields = new List<bool>();
            ExprId domain = domains[i];
            for (; _terms.Kind(domain) == ExprKind.ForallE; domain = _terms.BindingBody(domain)) fields.Add(IsMotive(_terms.BindingDomain(domain), i + fields.Count));
            if (IsMotive(domain, i + fields.Count)) minors.Add((i, [.. fields]));
        }
        return new Eliminator(domains.Count, motive, arity, motiveLevel, minors);

        ExprId Head(ExprId term)
        {
            while (_terms.Kind(term) == ExprKind.App) term = _terms.AppFn(term);
            return term;
        }

        // Whether a type under so many binders is the motive, applied to something or not.
        bool IsMotive(ExprId type, int binders) => Head(type) is var h && _terms.Kind(h) == ExprKind.BVar && _terms.BVarIndex(h) == (uint)(binders - 1 - motive);
    }

    private ExprId False() => _terms.Const(_false, []);

    // Neither side of the arrow names what the other binds.
    private ExprId Arrow(ExprId from, ExprId to) => _terms.Forall(NameId.Anonymous, from, to);

    private ExprId Lambda(ExprId domain, ExprId body) => _terms.Lam(NameId.Anonymous, domain, body);

    // ---- which hypotheses

    // Those the proof of False names, without the ones that others among them only speak about.
    private List<int> Used(List<ExprId> binders, ExprId made)
    {
        ExprId[] variables = [.. Enumerable.Range(0, binders.Count).Select(i => _terms.FVar((uint)i))];
        HashSet<uint> used = Variables(Closed(made, binders.Count));
        var spokenOf = new HashSet<uint>();
        foreach (uint one in used) spokenOf.UnionWith(Variables(Closed(_terms.BindingDomain(binders[(int)one]), (int)one)));
        return [.. used.Where(one => !spokenOf.Contains(one)).Order().Select(one => (int)one)];

        // The innermost binder is variable 0.
        ExprId Closed(ExprId term, int under) => Subst.Instantiate(_terms, term, [.. variables.Take(under).Reverse()]);
    }

    private HashSet<uint> Variables(ExprId term)
    {
        var found = new HashSet<uint>();
        var seen = new HashSet<uint>();
        var waiting = new Stack<ExprId>([term]);
        while (waiting.TryPop(out ExprId next))
        {
            if (!_terms.HasFVar(next) || !seen.Add(next.Value)) continue;
            switch (_terms.Kind(next))
            {
                case ExprKind.FVar:
                    found.Add(_terms.FVarId(next));
                    break;
                case ExprKind.App:
                    waiting.Push(_terms.AppFn(next));
                    waiting.Push(_terms.AppArg(next));
                    break;
                case ExprKind.Lam or ExprKind.ForallE:
                    waiting.Push(_terms.BindingDomain(next));
                    waiting.Push(_terms.BindingBody(next));
                    break;
                case ExprKind.LetE:
                    waiting.Push(_terms.LetType(next));
                    waiting.Push(_terms.LetValue(next));
                    waiting.Push(_terms.LetBody(next));
                    break;
                case ExprKind.Proj:
                    waiting.Push(_terms.ProjExpr(next));
                    break;
            }
        }
        return found;
    }
}

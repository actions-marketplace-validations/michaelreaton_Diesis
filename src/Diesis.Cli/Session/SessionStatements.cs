// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using Diesis.Load;

namespace Diesis.Cli.Session;

/// <summary>
/// The fingerprints of statements (<see cref="Fingerprinter"/>) in a base that stays and in the
/// questions asked of it. What was hashed for one question is there for the next.
/// </summary>
/// <remarks>
/// They describe a statement to the caller. The kernel never sees one, and no verdict rests on them.
/// </remarks>
internal sealed class SessionStatements
{
    private readonly ExportFile _base;
    private readonly Env _env;
    private readonly Fingerprinter _fingerprints;
    private readonly HashSet<int> _recorded = [];
    private readonly KnownDeclarations _declarations;
    private readonly NameId[] _ofLiterals;
    private readonly bool _withProofs;

    /// <param name="withProofs">Whether the proof of a theorem that a statement leads to counts, as in <see cref="StatementFingerprints"/>.</param>
    internal SessionStatements(ExportFile file, KnownDeclarations declarations, Env env, bool withProofs = true)
    {
        _withProofs = withProofs;
        _base = file;
        _env = env;
        _fingerprints = new Fingerprinter(file, sparse: true);
        _ofLiterals = [.. _fingerprints.LiteralBuiltins];
        _declarations = declarations;
    }

    /// <summary>The fingerprint of what a constant of the base states.</summary>
    internal Fingerprint OfBase(NameId name, Action throwIfStopped)
    {
        ConstantInfo constant = _env.Get(name);
        lock (_fingerprints)
        {
            Record([name], throwIfStopped);
            return _fingerprints.OfStatement(constant.LevelParams, constant.Type);
        }
    }

    /// <summary>The fingerprint of all that the declaration of a constant of the base says.</summary>
    internal Fingerprint? OfBaseDeclaration(NameId name, Action throwIfStopped)
    {
        lock (_fingerprints)
        {
            Record([name], throwIfStopped);
            return _fingerprints.TryGetDeclaration(name, out Fingerprint fingerprint) ? fingerprint : null;
        }
    }

    private void RecordIn(Fingerprinter fingerprints, ExportedDeclaration declaration)
    {
        if (!_withProofs && declaration is ExportedTheorem theorem)
            fingerprints.Record(theorem.Name, theorem.Type, fingerprints.OfStatement(theorem.LevelParams, theorem.Type));
        else
            fingerprints.Record(declaration, fingerprints.OfDeclaration(declaration));
    }

    // Records the declarations of these constants and all that those name, each after what it
    // names. A declaration names earlier ones only, so that is file order.
    private void Record(IEnumerable<NameId> names, Action throwIfStopped)
    {
        var needed = new SortedSet<int>();
        var open = new Stack<int>();
        void Need(NameId name)
        {
            if (_declarations.NumberOf(name) is >= 0 and int d && !_recorded.Contains(d) && needed.Add(d)) open.Push(d);
        }

        foreach (NameId name in names) Need(name);
        while (open.TryPop(out int d))
        {
            throwIfStopped();
            foreach (NameId name in NamedBy(_base.Exprs, _base.Declarations[d])) Need(name);
        }

        foreach (int d in needed)
        {
            throwIfStopped();
            ExportedDeclaration declaration = _base.Declarations[d];
            RecordIn(_fingerprints, declaration);
            _recorded.Add(d);
        }
    }

    // Every constant that the fingerprint of the declaration covers directly: the ones its terms
    // name, a structure that is projected from too, and those a literal stands on.
    private HashSet<NameId> NamedBy(ExprArena terms, ExportedDeclaration declaration)
    {
        var names = new HashSet<NameId>();
        var seen = new HashSet<uint>();
        var open = new Stack<ExprId>();
        if (!_withProofs && declaration is ExportedTheorem theorem) open.Push(theorem.Type);
        else foreach (ExprId root in Fingerprinter.TermsOf(declaration)) open.Push(root);
        while (open.TryPop(out ExprId e))
        {
            if (!seen.Add(e.Value)) continue;
            switch (terms.Kind(e))
            {
                case ExprKind.Const:
                    names.Add(terms.ConstName(e));
                    break;
                case ExprKind.App:
                    open.Push(terms.AppFn(e));
                    open.Push(terms.AppArg(e));
                    break;
                case ExprKind.Lam:
                case ExprKind.ForallE:
                    open.Push(terms.BindingDomain(e));
                    open.Push(terms.BindingBody(e));
                    break;
                case ExprKind.LetE:
                    open.Push(terms.LetType(e));
                    open.Push(terms.LetValue(e));
                    open.Push(terms.LetBody(e));
                    break;
                case ExprKind.Proj:
                    names.Add(terms.ProjStruct(e));
                    open.Push(terms.ProjExpr(e));
                    break;
                case ExprKind.Lit:
                    names.UnionWith(_ofLiterals);
                    break;
            }
        }
        return names;
    }

    /// <summary>
    /// The fingerprints of the constants of a question, with every declaration of it recorded. The question is given as a
    /// file over the tables of its branch.
    /// </summary>
    internal Fingerprinter OfQuestion(ExportFile question, Action throwIfStopped)
    {
        // The names of both sides have the same numbers up to the last one of the base.
        var own = new Fingerprinter(question, sparse: true);
        var declared = new HashSet<int>();
        foreach (ExportedDeclaration declaration in question.Declarations)
        {
            HashSet<NameId> named = NamedBy(question.Exprs, declaration);
            // What a declaration of the base says about a literal is said with these.
            named.UnionWith(_ofLiterals);
            named.RemoveWhere(name => declared.Contains(name.Value));
            lock (_fingerprints)
            {
                Record(named, throwIfStopped);
                foreach (NameId name in named)
                    if (_fingerprints.RecordOf(name) is { } record) own.Assume(name, record);
            }
            RecordIn(own, declaration);
            foreach (int name in Fingerprinter.NamesOf(declaration)) declared.Add(name);
        }
        return own;
    }
}

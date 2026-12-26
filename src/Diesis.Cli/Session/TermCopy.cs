// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Globalization;
using System.Numerics;
using Diesis.Load;

namespace Diesis.Cli.Session;

/// <summary>
/// Writes the declarations of an export into other tables: the names, levels and terms of a
/// question into the branch of the base it is asked of.
/// </summary>
/// <remarks>
/// <para>
/// Two files number their names, levels and terms by themselves, so a number of one says nothing
/// in the other. Nothing of a question is looked up in the base by a number, by a hash or by the text of
/// a name: a name is entered component by component, a level and a term from the children that
/// were entered before it, and the tables of the branch give each its number there.
/// </para>
/// <para>
/// Each child was entered before its parent in both files, so one pass from the first to
/// the last is enough, however deep a term is.
/// </para>
/// </remarks>
internal sealed class TermCopy
{
    private readonly ExportFile _from;
    private readonly NameTable _names;
    private readonly LevelArena _levels;
    private readonly ExprArena _terms;
    private readonly NameId[] _nameOf;
    private readonly LevelId[] _levelOf;
    private readonly ExprId[] _termOf;

    internal TermCopy(ExportFile from, NameTable names, ExprArena terms, Action throwIfStopped)
    {
        _from = from;
        _names = names;
        _terms = terms;
        _levels = terms.Levels;
        _nameOf = new NameId[from.Names.Count];
        _levelOf = new LevelId[from.Levels.Count];
        _termOf = new ExprId[from.Exprs.Count];

        for (int i = 1; i < _nameOf.Length; i++) _nameOf[i] = Copied(new NameId(i));
        for (int i = 0; i < _levelOf.Length; i++) _levelOf[i] = Copied(new LevelId(i));
        for (int i = 0; i < _termOf.Length; i++)
        {
            if ((i & 4095) == 0) throwIfStopped();
            ExprId term = ExprArena.TermAt(i);
            ExprId copy = Copied(term);
            // What a term is besides its parts, as the mark of a byte array literal, has to come along.
            // Without it two terms that Lean tells apart would be one, so no answer is given.
            if (_terms.Kind(copy) != from.Exprs.Kind(term) || _terms.Binder(copy) != from.Exprs.Binder(term))
                throw new InvalidOperationException("The copy of a term is another term.");
            _termOf[i] = copy;
        }
    }

    private NameId Copied(NameId name)
    {
        _from.Names.TryDecompose(name, out NameId prefix, out string? text, out long number);
        Earlier(prefix.Value, name.Value);
        NameId under = _nameOf[prefix.Value];
        return text is not null ? _names.Str(under, text)
            : _from.Names.TryGetLargeNumber(name, out string digits) ? _names.Num(under, BigInteger.Parse(digits, NumberStyles.None, CultureInfo.InvariantCulture))
            : _names.Num(under, number);
    }

    private LevelId Copied(LevelId level)
    {
        LevelArena from = _from.Levels;
        LevelId A() => _levelOf[Earlier(from.ChildA(level).Value, level.Value)];
        LevelId B() => _levelOf[Earlier(from.ChildB(level).Value, level.Value)];
        return from.Kind(level) switch
        {
            LevelKind.Zero => LevelArena.Zero,
            LevelKind.Succ => _levels.Succ(A()),
            LevelKind.Max => _levels.MaxAsWritten(A(), B()),
            LevelKind.IMax => _levels.IMaxAsWritten(A(), B()),
            LevelKind.Param => _levels.Param(this[from.ParamName(level)]),
            _ => throw new InvalidOperationException($"A level of kind {from.Kind(level)} cannot be in an export."),
        };
    }

    private ExprId Copied(ExprId term)
    {
        ExprArena from = _from.Exprs;
        ExprId Child(ExprId child) => _termOf[Earlier(ExprArena.IndexOf(child), ExprArena.IndexOf(term))];
        switch (from.Kind(term))
        {
            case ExprKind.BVar: return _terms.BVar(from.BVarIndex(term));
            case ExprKind.Sort: return _terms.Sort(_levelOf[from.SortLevel(term).Value]);
            case ExprKind.Const:
            {
                ReadOnlySpan<LevelId> levels = from.ConstLevels(term);
                var copied = new LevelId[levels.Length];
                for (int i = 0; i < copied.Length; i++) copied[i] = _levelOf[levels[i].Value];
                return _terms.Const(this[from.ConstName(term)], copied);
            }
            case ExprKind.App: return _terms.App(Child(from.AppFn(term)), Child(from.AppArg(term)));
            case ExprKind.Lam:
                return _terms.Lam(this[from.BinderName(term)], Child(from.BindingDomain(term)),
                    Child(from.BindingBody(term)), from.Binder(term));
            case ExprKind.ForallE:
                return _terms.Forall(this[from.BinderName(term)], Child(from.BindingDomain(term)),
                    Child(from.BindingBody(term)), from.Binder(term));
            case ExprKind.LetE when from.IsByteArrayLit(term):
                return _terms.ByteArrayLit(Child(from.LetType(term)), Child(from.LetValue(term)));
            case ExprKind.LetE:
                return _terms.Let(this[from.BinderName(term)], Child(from.LetType(term)),
                    Child(from.LetValue(term)), Child(from.LetBody(term)));
            case ExprKind.Proj:
                return _terms.Proj(this[from.ProjStruct(term)], from.ProjIndex(term), Child(from.ProjExpr(term)));
            case ExprKind.Lit:
            {
                LiteralValue value = from.Literal(term);
                return value.Kind == LiteralKind.Str ? _terms.StrLit(value.Str!)
                    : value.IsBig ? _terms.NatLit(value.Big) : _terms.NatLit(value.Small);
            }
            default:
                throw new InvalidOperationException($"A term of kind {from.Kind(term)} cannot be in an export.");
        }
    }

    private static int Earlier(long child, long parent)
        => child < parent ? (int)child : throw new InvalidOperationException("A part of a term comes after the term.");

    private NameId this[NameId name] => _nameOf[name.Value];

    private ExprId this[ExprId term] => _termOf[ExprArena.IndexOf(term)];

    private NameId[] this[NameId[] names]
    {
        get
        {
            var copied = new NameId[names.Length];
            for (int i = 0; i < copied.Length; i++) copied[i] = _nameOf[names[i].Value];
            return copied;
        }
    }

    /// <summary>The declaration with everything it states, in the other tables.</summary>
    internal ExportedDeclaration Copied(ExportedDeclaration declaration) => declaration switch
    {
        ExportedAxiom d => new ExportedAxiom(this[d.Name], this[d.LevelParams], this[d.Type], d.IsUnsafe),
        ExportedDefinition d => new ExportedDefinition(
            this[d.Name], this[d.LevelParams], this[d.Type], this[d.Value], d.Hints, d.Safety, this[d.All]),
        ExportedTheorem d => new ExportedTheorem(this[d.Name], this[d.LevelParams], this[d.Type], this[d.Value], this[d.All]),
        ExportedOpaque d => new ExportedOpaque(
            this[d.Name], this[d.LevelParams], this[d.Type], this[d.Value], d.IsUnsafe, this[d.All]),
        ExportedQuot d => new ExportedQuot(this[d.Name], this[d.LevelParams], this[d.Type], d.Kind),
        ExportedInductive d => new ExportedInductive(
            Array.ConvertAll(d.Types, t => new InductiveType(
                this[t.Name], this[t.LevelParams], this[t.Type], t.NumParams, t.NumIndices, this[t.All], this[t.Ctors],
                t.NumNested, t.IsRec, t.IsUnsafe, t.IsReflexive, t.Features)),
            Array.ConvertAll(d.Ctors, c => new ConstructorInfo(
                this[c.Name], this[c.LevelParams], this[c.Type], this[c.Induct], c.Cidx, c.NumParams, c.NumFields, c.IsUnsafe)),
            Array.ConvertAll(d.Recs, r => new RecursorInfo(
                this[r.Name], this[r.LevelParams], this[r.Type], this[r.All],
                r.NumParams, r.NumIndices, r.NumMotives, r.NumMinors,
                Array.ConvertAll(r.Rules, rule => new RecursorRule(this[rule.Ctor], rule.NFields, this[rule.Rhs])),
                r.K, r.IsUnsafe))),
        _ => throw new InvalidOperationException($"Unknown declaration kind {declaration.GetType().Name}."),
    };
}

// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Diesis.Load;

namespace Diesis.Cli.Session;

/// <summary>
/// The declarations of a base by the constants they declare, and whether a question states one of them again.
/// </summary>
/// <remarks>
/// <c>leanexport</c> writes a theorem with everything it rests on, so an ordinary export repeats
/// what the base has. A declaration that is the same in every part, term by term, is not new:
/// the base has it, and the kernel accepted it there. The terms are compared as written, the
/// names and annotations of binders aside, and never by a hash. Two exports from one Lean can differ
/// in the annotations: <c>leanexport</c> writes terms that differ only there as one, the first it meets.
/// Any other declaration of a name the base has is refused.
/// </remarks>
internal sealed class KnownDeclarations
{
    private readonly ExportFile _file;

    // One more than the number of the declaration, by name, and zero for no constant.
    private readonly int[] _ofName;

    internal KnownDeclarations(ExportFile file)
    {
        _file = file;
        _ofName = new int[file.Names.Count];
        for (int d = 0; d < file.Declarations.Count; d++)
            foreach (int name in Fingerprinter.NamesOf(file.Declarations[d])) _ofName[name] = d + 1;
    }

    /// <summary>The number in the file of the declaration that declares the constant, or -1.</summary>
    internal int NumberOf(NameId name) => (uint)name.Value < (uint)_ofName.Length ? _ofName[name.Value] - 1 : -1;

    /// <summary>Whether the base has this declaration, the same in every part.</summary>
    /// <param name="stated">A declaration over the tables of a branch of the base.</param>
    /// <param name="terms">The terms of that branch, the ones of the base among them.</param>
    internal bool Has(ExportedDeclaration stated, ExprArena terms)
        => NumberOf(stated.Name) is >= 0 and int number && Same(stated, _file.Declarations[number], terms);

    private static bool Same(ExportedDeclaration one, ExportedDeclaration other, ExprArena terms)
    {
        if (!Same(one.LevelParams, other.LevelParams) || one.Name != other.Name) return false;
        return (one, other) switch
        {
            (ExportedAxiom a, ExportedAxiom b) => a.IsUnsafe == b.IsUnsafe && Terms(a.Type, b.Type),
            (ExportedDefinition a, ExportedDefinition b)
                => a.Hints == b.Hints && a.Safety == b.Safety && Same(a.All, b.AllUnkept) && Terms(a.Type, b.Type) && Terms(a.Value, b.Value),
            (ExportedTheorem a, ExportedTheorem b) => Same(a.All, b.AllUnkept) && Terms(a.Type, b.Type) && Terms(a.Value, b.Value),
            (ExportedOpaque a, ExportedOpaque b)
                => a.IsUnsafe == b.IsUnsafe && Same(a.All, b.All) && Terms(a.Type, b.Type) && Terms(a.Value, b.Value),
            (ExportedQuot a, ExportedQuot b) => a.Kind == b.Kind && Terms(a.Type, b.Type),
            (ExportedInductive a, ExportedInductive b)
                => All(a.Types, b.Types, Types) && All(a.Ctors, b.Ctors, Constructors) && All(a.Recs, b.Recs, Recursors),
            _ => false,
        };

        bool Terms(ExprId a, ExprId b) => terms.StructurallyEqualIgnoringBinderInfo(a, b);

        bool Types(InductiveType a, InductiveType b)
            => a.Name == b.Name && Same(a.LevelParams, b.LevelParams) && a.NumParams == b.NumParams && a.NumIndices == b.NumIndices
                && Same(a.All, b.All) && Same(a.Ctors, b.Ctors) && a.NumNested == b.NumNested && a.IsRec == b.IsRec
                && a.IsUnsafe == b.IsUnsafe && a.IsReflexive == b.IsReflexive && a.Features == b.Features && Terms(a.Type, b.Type);

        bool Constructors(ConstructorInfo a, ConstructorInfo b)
            => a.Name == b.Name && Same(a.LevelParams, b.LevelParams) && a.Induct == b.Induct && a.Cidx == b.Cidx
                && a.NumParams == b.NumParams && a.NumFields == b.NumFields && a.IsUnsafe == b.IsUnsafe && Terms(a.Type, b.Type);

        bool Recursors(RecursorInfo a, RecursorInfo b)
            => a.Name == b.Name && Same(a.LevelParams, b.LevelParams) && Same(a.All, b.All) && a.NumParams == b.NumParams
                && a.NumIndices == b.NumIndices && a.NumMotives == b.NumMotives && a.NumMinors == b.NumMinors && a.K == b.K
                && a.IsUnsafe == b.IsUnsafe && Terms(a.Type, b.Type)
                && All(a.Rules, b.Rules, (x, y) => x.Ctor == y.Ctor && x.NFields == y.NFields && Terms(x.Rhs, y.Rhs));
    }

    private static bool Same(NameId[] one, NameId[] other) => one.AsSpan().SequenceEqual(other);

    private static bool All<T>(T[] one, T[] other, Func<T, T, bool> same)
    {
        if (one.Length != other.Length) return false;
        for (int i = 0; i < one.Length; i++)
            if (!same(one[i], other[i])) return false;
        return true;
    }
}

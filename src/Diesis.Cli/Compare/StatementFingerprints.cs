// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Collections.Generic;
using Diesis.Load;

namespace Diesis.Cli.Compare;

/// <summary>
/// The statement fingerprints the gate would give to a few constants of a file, each computed
/// from the declarations it covers and not from the whole file.
/// </summary>
/// <param name="withProofs">
/// Whether the proof of a theorem that a statement leads to is part of the fingerprint, as it is for the gate. Without it a
/// new proof of the same theorem changes nothing, which is right for the question what a statement means.
/// </param>
internal sealed class StatementFingerprints(ExportSide side, bool withProofs = true)
{
    private readonly Fingerprinter _fingerprints = new(side.File, sparse: true);
    private readonly HashSet<int> _recorded = [];

    public StatementFingerprints(ExportFile file, bool withProofs = true) : this(new ExportSide(file, new StructuralNumbers()), withProofs)
    {
    }

    /// <summary>The fingerprint of a constant's statement, or null when the file has no such constant.</summary>
    public Fingerprint? Of(NameId name)
        => side.Find(side.NameNumber(name)) is >= 0 and int constant ? Of(constant) : null;

    /// <summary>The same for a constant by its place in <see cref="ExportSide.Constants"/>.</summary>
    public Fingerprint Of(int constant)
    {
        Record(constant);
        return _fingerprints.OfStatement(side.Constants[constant].LevelParams, side.Constants[constant].Type);
    }

    /// <summary>The fingerprint of all a constant's declaration says, or null when the file has no such constant.</summary>
    public Fingerprint? OfDeclaration(NameId name)
    {
        if (side.Find(side.NameNumber(name)) is not (>= 0 and int constant)) return null;
        Record(constant);
        return _fingerprints.TryGetDeclaration(name, out Fingerprint fingerprint) ? fingerprint : null;
    }

    private void Record(int constant)
    {
        // A declaration names earlier ones only, so file order records what each needs before it.
        var needed = new SortedSet<int>();
        var stack = new Stack<int>();
        stack.Push(side.Constants[constant].Declaration);
        while (stack.TryPop(out int d))
            if (!_recorded.Contains(d) && needed.Add(d))
                foreach (int name in withProofs ? side.EverythingNamedBy(d) : side.MeaningOf(d))
                    if (side.Find(name) is >= 0 and int at) stack.Push(side.Constants[at].Declaration);

        foreach (int d in needed)
        {
            ExportedDeclaration declaration = side.File.Declarations[d];
            if (!withProofs && declaration is ExportedTheorem theorem)
                _fingerprints.Record(theorem.Name, theorem.Type, _fingerprints.OfStatement(theorem.LevelParams, theorem.Type));
            else
                _fingerprints.Record(declaration, _fingerprints.OfDeclaration(declaration));
            _recorded.Add(d);
        }
    }
}

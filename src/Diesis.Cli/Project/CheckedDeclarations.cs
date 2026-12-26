// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using Diesis.Cli.Compare;
using Diesis.Load;

namespace Diesis.Cli.Project;

/// <summary>
/// Declarations that the kernel has just accepted, and what can be read off them: as a whole file, or as a question on top of
/// a base that is kept (<see cref="Session.CheckedBase"/>).
/// </summary>
/// <param name="File">The declarations. Those of the base are not among them.</param>
/// <param name="Checker">The checker that accepted them. It knows the base too.</param>
/// <param name="AxiomsOf">The axioms a constant rests on.</param>
/// <param name="StatementOf">The fingerprint of what a constant states, as the gate has it.</param>
/// <param name="MeaningOf">The same without the proofs of the theorems it leads to.</param>
/// <param name="MeaningOfDeclaration">The fingerprint of all that a constant's declaration says, without those proofs.</param>
internal sealed record CheckedDeclarations(
    ExportFile File,
    TypeChecker Checker,
    Func<NameId, IReadOnlyCollection<NameId>> AxiomsOf,
    Func<NameId, Fingerprint?> StatementOf,
    Func<NameId, Fingerprint?> MeaningOf,
    Func<NameId, Fingerprint?> MeaningOfDeclaration)
{
    public static CheckedDeclarations OfWhole(ExportFile file, TypeChecker checker)
    {
        var side = new ExportSide(file, new StructuralNumbers());
        var meanings = new StatementFingerprints(side, withProofs: false);
        return new CheckedDeclarations(file, checker, new AxiomDependencies(checker.Environment, file.Exprs, AxiomDependencies.ConstructorsOf(file)).Of,
            new StatementFingerprints(side).Of, meanings.Of, meanings.OfDeclaration);
    }
}

// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using Diesis.Load;

namespace Diesis.Cli;

/// <summary>
/// How the record of an inductive family is admitted: checked against itself, handed to the
/// kernel, and compared with the recursors the kernel derives. One place for every caller, so
/// that a family means the same in a file and in a question to a session.
/// </summary>
internal static class StatedFamily
{
    /// <summary>
    /// Has the kernel admit the family and leaves the admission open for the comparison with
    /// the record. Whoever ends it without a commit withdraws the family, as Lean keeps nothing
    /// of a declaration that fails.
    /// </summary>
    internal static (InductiveAdmission Admission, RecursorMeta[] Recursors) Admit(
        TypeChecker checker, CheckExport.GeneratedFamilyPlan plan, NameTable names)
    {
        InductiveAdmission family = checker.OpenAdmission();
        try
        {
            // A family that occurs inside another inductive, as `Tree` does in `List Tree`, has
            // further recursors, one for each such occurrence. The kernel finds the
            // occurrences; only the names are supplied here.
            NameId firstMember = plan.Declarations[0].Name;
            return (family, checker.AddInductiveFamily(
                plan.Declarations,
                plan.RecursorNames,
                k => names.Str(firstMember, "rec_" + k.ToString(CultureInfo.InvariantCulture)),
                CheckExport.StatedOf(plan)));
        }
        catch
        {
            family.Dispose();
            throw;
        }
    }

    /// <summary>
    /// The recursors the record states, in the order of the derived ones. The family is valid.
    /// Now the record must state its recursors, all of them and nothing else, and what the
    /// kernel derived about its types and constructors.
    /// </summary>
    internal static RecursorInfo[] RecursorsOf(
        ExportedInductive family, TypeChecker checker, RecursorMeta[] derived, NameTable names)
    {
        int nestedCount = derived.Length - family.Types.Length;
        CheckExport.RequireNamesOfContainers(derived.AsSpan(family.Types.Length), names);
        foreach (InductiveType type in family.Types)
            if (type.NumNested != (uint)nestedCount)
                throw new InductiveException(InductiveErrorCode.MalformedRecord,
                    $"the record states {type.NumNested} nested occurrence(s) and the family has {nestedCount}");
        if (CheckExport.DescribeMemberDifference(family, checker, derived, names) is { } memberDifference)
            throw new InductiveException(InductiveErrorCode.MalformedRecord, memberDifference);

        var statedByName = new Dictionary<int, RecursorInfo>();
        foreach (RecursorInfo stated in family.Recs) statedByName[stated.Name.Value] = stated;
        var recursors = new RecursorInfo[derived.Length];
        for (int i = 0; i < recursors.Length; i++)
            recursors[i] = statedByName.TryGetValue(derived[i].Name.Value, out RecursorInfo? found)
                ? found
                : throw new InductiveException(InductiveErrorCode.RecursorMismatch,
                    $"the record states no recursor named {names.Format(derived[i].Name)}");
        if (family.Recs.Length != recursors.Length)
            throw new InductiveException(InductiveErrorCode.RecursorMismatch,
                $"this family has {recursors.Length} recursor(s) and the record states {family.Recs.Length}");
        return recursors;
    }

    /// <summary>
    /// What, if anything, a stated recursor gets wrong about the one the kernel derived.
    /// </summary>
    /// <param name="checker">The checker that derived it, which holds its record.</param>
    /// <param name="terms">The terms of both.</param>
    /// <param name="names">The names of both.</param>
    /// <param name="stated">The recursor of the record.</param>
    /// <param name="identical">Whether the two types are the same term, apart from binder names.</param>
    /// <param name="equal">Whether they are the same term, apart from binder names and
    /// annotations. True also when they are identical.</param>
    /// <remarks>
    /// Binder annotations may differ: lean4export writes one term for terms that differ only in
    /// binder names and annotations, so a constructor or type former in the export can carry
    /// another term's annotations (docs/design.md, section 5). Nothing else may, even where the two
    /// types are definitionally equal: Lean compares the recursor a file states as it is written.
    /// </remarks>
    internal static string? Difference(
        TypeChecker checker, ExprArena terms, NameTable names, RecursorInfo stated, out bool identical, out bool equal)
    {
        RecursorMeta mine = checker.FindRecursor(stated.Name)
            ?? throw new System.InvalidOperationException("the kernel did not register a recursor it generated");
        ConstantInfo generated = checker.Environment.Get(stated.Name);
        string? difference = CheckExport.DescribeRecursorDifference(terms, stated, mine, generated);

        // The rules' right-hand sides must be the family's own as well, though reduction never
        // uses the stated ones.
        for (int r = 0; difference is null && r < stated.Rules.Length; r++)
        {
            bool sameRule;
            try { sameRule = checker.RuleMatches(mine, r, stated.Rules[r].Rhs); }
            catch (TypeCheckException) { sameRule = false; }
            if (!sameRule)
                difference = $"its rule for {names.Format(stated.Rules[r].Ctor)} is not the one the kernel derives";
        }

        // Exact alpha-equality including binder annotations and excluding binder names, working
        // whether or not loaded terms were interned.
        identical = terms.StructurallyEqual(generated.Type, stated.Type);
        equal = identical || terms.StructurallyEqualIgnoringBinderInfo(generated.Type, stated.Type);
        return equal ? difference : difference ?? "its type is not the one the kernel derives";
    }

    /// <summary>The rejection of a record because of what <see cref="Difference"/> found.</summary>
    internal static InductiveException Mismatch(NameTable names, RecursorInfo stated, string difference)
        => new(InductiveErrorCode.RecursorMismatch,
            $"the export states a recursor that is not the one this family has ({names.Format(stated.Name)}: {difference})");
}

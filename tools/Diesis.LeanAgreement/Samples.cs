// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;

namespace Diesis.LeanAgreement;

/// <summary>Valid declarations from Lean, and for each the smallest file it can stand in.</summary>
internal sealed class Samples
{
    public static readonly Name[] Quotients = [Name.Of("Quot"), Name.Of("Quot.mk"), Name.Of("Quot.lift"), Name.Of("Quot.ind")];

    private readonly ExportFile _all;
    private readonly Dictionary<Name, Declaration> _byName = [];
    private readonly Dictionary<Declaration, Name[]> _uses = new(ReferenceEqualityComparer.Instance);

    public Samples(ExportFile all)
    {
        _all = all;
        foreach (Declaration declaration in all.Declarations)
            foreach (Name name in declaration.Names) _byName.TryAdd(name, declaration);
    }

    public IReadOnlyList<Declaration> All => _all.Declarations;

    /// <summary>What Samples.lean declares itself.</summary>
    public IEnumerable<Declaration> Own => All.Where(static declaration => declaration.Name.ToString().Contains("Sample.", StringComparison.Ordinal));

    public Declaration? Find(Name name) => _byName.GetValueOrDefault(name);

    /// <summary>The declaration and everything it rests on, in the order of Lean's export.</summary>
    public ExportFile FileOf(params ReadOnlySpan<Declaration> last)
    {
        HashSet<Declaration> needed = new(ReferenceEqualityComparer.Instance);
        var open = new Stack<Declaration>(last.ToArray());
        while (open.TryPop(out Declaration? declaration))
            if (needed.Add(declaration))
                foreach (Name name in Uses(declaration)) if (Find(name) is { } used) open.Push(used);
        return _all.With(_all.Declarations.Where(needed.Contains));
    }

    /// <summary>The constants a declaration needs in front of it, in its text and by the rules of the format.</summary>
    public IReadOnlyList<Name> Uses(Declaration declaration)
    {
        if (!_uses.TryGetValue(declaration, out Name[]? names)) _uses[declaration] = names = declaration.Kind != "quot" ? NamedIn(declaration)
            // The four belong together, and Lean adds them only where Eq is.
            : [.. NamedIn(declaration).Concat(Quotients).Append(Name.Of("Eq")).Distinct().Where(name => name != declaration.Name)];
        return names;
    }

    /// <summary>The constants that stand in the text of a declaration, or that its literals are made of.</summary>
    public static Name[] NamedIn(Declaration declaration)
    {
        HashSet<Name> names = [];
        HashSet<Term> seen = [];
        foreach (Term term in declaration.Terms.SelectMany(term => term.Inside(seen)))
        {
            if (term.Kind is TermKind.Constant or TermKind.Projection) names.Add(term.Name!);
            if (term.Kind == TermKind.Number) names.Add(Name.Of("Nat"));
            if (term.Kind == TermKind.String) names.UnionWith([Name.Of("String.ofList"), Name.Of("Char.ofNat")]);
        }
        names.ExceptWith(declaration.Names);
        return [.. names];
    }
}

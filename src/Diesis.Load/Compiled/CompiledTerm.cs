// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

namespace Diesis.Load.Compiled;

/// <summary>How Lean lays out its terms: what each kind points to, and which of that are terms again.</summary>
internal static class CompiledTerm
{
    public const int BoundVariable = 0, Sort = 3, Constant = 4, Application = 5, Lambda = 6, ForAll = 7, Let = 8,
        Literal = 9, Annotation = 10, Projection = 11;

    private const int FreeVariable = 1, Metavariable = 2;

    /// <summary>The number of the byte that holds the binder kind of a lambda or a product.</summary>
    public const int BinderKindByte = 8;

    /// <summary>Checks the shape of a term and says of which kind it is.</summary>
    public static int KindOf(CompiledValue term)
    {
        // Eight bytes that Lean computes from the rest, and one for the binder kind or the flag of a let.
        (int pointers, int bytes) = term.Tag switch
        {
            BoundVariable or Sort or Literal => (1, 8),
            Constant or Application or Annotation => (2, 8),
            Lambda or ForAll => (3, 9),
            Let => (4, 9),
            Projection => (3, 8),
            FreeVariable or Metavariable => throw term.Place.File.Damaged($"the term at byte {term.Place.At} holds a variable that nothing binds"),
            _ => (1, 8),
        };
        term.Expect("term", pointers, bytes);
        return term.Tag <= Projection ? term.Tag : throw term.Place.File.Damaged($"the object at byte {term.Place.At} is no term");
    }

    /// <summary>The first of its pointers that leads to a term, and how many follow each other.</summary>
    public static (int First, int Count) Subterms(int kind) => kind switch
    {
        Application => (0, 2),
        Lambda or ForAll => (1, 2),
        Let => (1, 3),
        Annotation => (1, 1),
        Projection => (2, 1),
        _ => (0, 0),
    };

    /// <summary>The term under any annotations, which say nothing to the kernel.</summary>
    public static CompiledValue Bare(CompiledValue term, out int kind)
    {
        while ((kind = KindOf(term)) == Annotation) term = term.Pointer(1);
        return term;
    }
}

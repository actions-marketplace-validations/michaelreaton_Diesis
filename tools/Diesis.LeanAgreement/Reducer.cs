// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.Linq;

namespace Diesis.LeanAgreement;

/// <summary>Makes a file small, as long as the question about it has the same answer.</summary>
internal sealed class Reducer(Func<ExportFile, bool> isSame, TimeSpan limit)
{
    private readonly Stopwatch _clock = Stopwatch.StartNew();

    public ExportFile Reduce(ExportFile file)
    {
        while (_clock.Elapsed < limit)
        {
            int before = file.ToString().Length;
            file = LeaveOutDeclarations(file);
            for (int i = file.Declarations.Length - 1; i >= 0; i--) file = Shorten(file, i);
            if (file.ToString().Length >= before) break;
        }
        return file;
    }

    private bool Holds(ExportFile file) => _clock.Elapsed < limit && isSame(file);

    private ExportFile LeaveOutDeclarations(ExportFile file)
    {
        for (int count = Math.Max(1, file.Declarations.Length / 2); count > 0; count /= 2)
            for (int at = file.Declarations.Length - count; at >= 0; at -= count)
                if (file.With([.. file.Declarations[..at], .. file.Declarations[(at + count)..]]) is var shorter && Holds(shorter))
                {
                    file = shorter;
                    at = Math.Min(at, file.Declarations.Length - count + 1);
                }
        return file;
    }

    /// <summary>Takes the first of the shorter forms that holds, and starts again with it.</summary>
    private ExportFile Shorten(ExportFile file, int i)
    {
        for (bool again = true; again;)
        {
            again = false;
            foreach (Fields shorter in Shorter(file.Declarations[i].Body).Cast<Fields>())
            {
                if (_clock.Elapsed > limit) return file;
                ExportFile other = file.With(i, file.Declarations[i] with { Body = shorter });
                if (!Holds(other)) continue;
                file = other;
                again = true;
                break;
            }
        }
        return file;
    }

    private static IEnumerable<Value> Shorter(Fields body)
    {
        foreach ((_, Value here, Func<Value, Value> put) in body.Places())
        {
            switch (here)
            {
                case NameList { Names: var names }:
                    for (int i = 0; i < names.Length; i++) yield return put(new NameList([.. names[..i], .. names[(i + 1)..]]));
                    break;
                case Items { All: var items }:
                    for (int i = 0; i < items.Length; i++) yield return put(new Items([.. items[..i], .. items[(i + 1)..]]));
                    break;
                case TermValue { Term: var term }:
                    foreach ((Term part, _, Func<Term, Term> putTerm) in term.Places().Where(static place => place.Here.Size > 1).Take(200))
                    {
                        yield return put(new TermValue(putTerm(Term.Prop)));
                        for (int i = 0; i < part.Parts.Length; i++)
                            yield return put(new TermValue(putTerm(part.Binds(i) ? part.Parts[i].Instantiate(Term.Prop) : part.Parts[i])));
                    }
                    break;
            }
        }
    }
}

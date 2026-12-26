// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Collections.Generic;

namespace Diesis.Load.Compiled;

/// <summary>Finds the constants that terms of compiled modules name.</summary>
internal sealed class UsedConstants(CompiledNames names)
{
    private readonly ObjectNumbers _visited = new();
    private int _visit;

    /// <summary>The constants in a term by the numbers of their names, each once, where it is first met from left to right.</summary>
    public List<int> In(CompiledValue term)
    {
        int visit = ++_visit;
        var used = new List<int>();
        var met = new HashSet<int>();
        var waiting = new Stack<CompiledValue>();
        waiting.Push(term);
        while (waiting.TryPop(out CompiledValue next))
        {
            if (_visited.Of(next) == visit) continue;
            _visited.Set(next, visit);
            int kind = CompiledTerm.KindOf(next);
            if (kind is CompiledTerm.Constant or CompiledTerm.Projection)
            {
                int name = names.Of(next.Pointer(0));
                if (met.Add(name)) used.Add(name);
            }
            (int first, int count) = CompiledTerm.Subterms(kind);
            while (count-- > 0) waiting.Push(next.Pointer(first + count));
        }
        return used;
    }
}

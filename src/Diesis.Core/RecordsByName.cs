// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Collections.Generic;
using System.Diagnostics.CodeAnalysis;

namespace Diesis;

/// <summary>
/// What is kept about constants of one kind, by the number of their names. On a branch of a
/// checker (<see cref="TypeChecker.Branch"/>) it lies over the table of the base, which is read
/// and never written: what the branch enters or removes is its own.
/// </summary>
internal sealed class RecordsByName<T>(RecordsByName<T>? below = null)
{
    private readonly Dictionary<int, T> _own = [];

    /// <summary>The records entered here. Those of the base are not among them.</summary>
    internal Dictionary<int, T> Own => _own;

    /// <summary>
    /// The table this one lies over, if any. Whoever wants all records goes through <see cref="Own"/>
    /// of each, and not through its Values, which a dictionary makes when first asked and keeps:
    /// that would be a write to the base by a question.
    /// </summary>
    internal RecordsByName<T>? Below => below;

    internal int Count => _own.Count + (below?.Count ?? 0);

    internal T this[int name]
    {
        get => TryGetValue(name, out T? record) ? record : throw new KeyNotFoundException($"Nothing is kept about #{name}.");
        set => _own[name] = value;
    }

    internal bool TryGetValue(int name, [MaybeNullWhen(false)] out T record)
        => _own.TryGetValue(name, out record) || (below is not null && below.TryGetValue(name, out record));

    /// <summary>Removes a record entered here.</summary>
    internal void Remove(int name) => _own.Remove(name);
}

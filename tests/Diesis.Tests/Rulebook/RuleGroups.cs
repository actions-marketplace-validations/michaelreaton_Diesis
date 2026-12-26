// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;

namespace Diesis.Tests.Rulebook;

/// <summary>
/// The rows of the rule book, group by group. Every test that goes through the rule book takes
/// them from here, so that none leaves a group out.
/// </summary>
internal static class RuleGroups
{
    public static IReadOnlyDictionary<string, Func<IEnumerable<Row>>> All { get; } = new Dictionary<string, Func<IEnumerable<Row>>>
    {
        ["inductive"] = InductiveRows.All,
        ["quotient"] = QuotientRows.All,
        ["written"] = WrittenRows.All,
        ["kernel"] = KernelRows.All,
        ["builtin"] = BuiltinRows.All,
        ["limits"] = BuiltinRows.Limits,
        ["texts"] = BuiltinRows.Texts,
    };
}

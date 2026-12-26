// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Reflection;

namespace Diesis.Tests;

/// <summary>
/// A private field or property of the checker by its name. The count of steps and its limit are
/// fields in one build and follow from two others in the other.
/// </summary>
internal readonly struct CheckerMember(string name)
{
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic | BindingFlags.Public;
    private readonly MemberInfo _member = (MemberInfo?)typeof(ValueChecker).GetField(name, Hidden)
        ?? typeof(ValueChecker).GetProperty(name, Hidden) ?? throw new MissingMemberException(nameof(ValueChecker), name);

    internal object? GetValue(object checker)
        => _member is FieldInfo field ? field.GetValue(checker) : ((PropertyInfo)_member).GetValue(checker);

    internal void SetValue(object checker, object? value)
    {
        if (_member is FieldInfo field) field.SetValue(checker, value);
        else ((PropertyInfo)_member).SetValue(checker, value);
    }
}

/// <summary>Ways the checker goes that a test takes itself, with everything that hangs on them.</summary>
internal static class CheckerWays
{
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic;

    /// <summary>As work on a scratch store begins (1) and ends (-1).</summary>
    internal static void EnterScratch(ValueChecker checker, int levels)
        => typeof(ValueChecker).GetMethod("EnterScratch", Hidden)!.CreateDelegate<Action<int>>(checker)(levels);

    /// <summary>
    /// What a check does before it reports success. Steps that only walk a term are counted at once,
    /// and compared with the ceiling here or at the next step that applies a function.
    /// </summary>
    internal static void CompareTraverseCeiling(ValueChecker checker)
        => typeof(ValueChecker).GetMethod("CompareTraverseCeiling", Hidden)!.CreateDelegate<Action>(checker)();
}

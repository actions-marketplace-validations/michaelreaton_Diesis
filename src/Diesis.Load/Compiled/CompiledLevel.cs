// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

namespace Diesis.Load.Compiled;

/// <summary>How Lean lays out universe levels.</summary>
internal static class CompiledLevel
{
    public const int Zero = 0, Successor = 1, Max = 2, IMax = 3, Parameter = 4;

    /// <summary>Checks the shape of a level and says of which kind it is.</summary>
    public static int KindOf(CompiledValue level)
    {
        if (level.IsNumber && level.Number() == Zero) return Zero;
        // The other kinds are objects, with eight bytes that Lean computes from the rest.
        int kind = level.Tag;
        level.Expect("universe level", kind is Max or IMax ? 2 : 1, 8);
        return kind is > Zero and <= Parameter
            ? kind
            : throw level.Place.File.Damaged($"the object at byte {level.Place.At} is no universe level that a constant can have");
    }

    public static int Sublevels(int kind) => kind switch { Successor => 1, Max or IMax => 2, _ => 0 };
}

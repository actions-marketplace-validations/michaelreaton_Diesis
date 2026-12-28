// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

namespace Diesis.Largo;

/// <summary>Says that a machine has stored every one of some declarations. There is no other way to such an object, and the checker says "accepted" only with one.</summary>
public sealed class Acceptance
{
    private Acceptance(int declarations) => Declarations = declarations;

    /// <summary>How many declarations there are.</summary>
    public int Declarations { get; }

    /// <summary>Throws if one of the declarations is not stored.</summary>
    public static Acceptance Of(Machine machine, int[] declarations, int[] facts)
    {
        machine.RequireStored(declarations, facts);
        return new Acceptance(declarations.Length);
    }
}

// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;

namespace Diesis.Samples;

/// <summary>Old tests that stand in one assembly with the method that a theorem is about, as a condition beside a test does.</summary>
public static class Beside
{
    public static void Sign(string why) { if (Integers.Sign(-5) != -1) throw new InvalidOperationException(why); }

    public static void OnlyMidpoint(string why) { if (Integers.Midpoint(2, 4) != 3) throw new InvalidOperationException(why); }
}

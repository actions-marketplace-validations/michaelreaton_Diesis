// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Globalization;
using System.Text.RegularExpressions;
using Diesis.Cli.Compare;

namespace Diesis.Cli;

/// <summary>What the kernel says about a declaration, for a person. The kernel itself knows names by their numbers alone.</summary>
internal static partial class KernelMessage
{
    public static string WithNames(string message, NameTable names)
        => NumberOfName().Replace(message, match =>
            int.TryParse(match.Groups[1].ValueSpan, NumberStyles.None, CultureInfo.InvariantCulture, out int number) && number > 0 && number < names.Count
                ? LeanName.Format(names, new NameId(number))
                : match.Value);

    // A bound variable and a term have such numbers too.
    [GeneratedRegex("(?<!variable |[Tt]erm )#([0-9]+)")]
    private static partial Regex NumberOfName();
}

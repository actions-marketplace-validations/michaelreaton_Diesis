// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.IO.Compression;
using System.Linq;
using Diesis.Ref;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Small terms around the places where a comparison is cut short: calls with no arguments up to more
/// than the definition takes, the 64th and the 65th, other universes or too many of them, heads that
/// do not unfold, types with one value, proofs in every place. The answers are those of Lean itself, of
/// the version whose rules the build has (<c>tests/fixtures/edges</c>).
/// </summary>
public sealed class EdgeAgreementTests
{
    private static string Path(string name)
        => System.IO.Path.Combine(AppContext.BaseDirectory, "fixtures", "edges", name + (LeanProfile.Renovated ? "-438" : "-436"));

    private static string Export(string name)
    {
        using var reader = new StreamReader(new GZipStream(File.OpenRead(Path(name) + ".ndjson.gz"), CompressionMode.Decompress));
        return LeanProfile.Renovated ? reader.ReadToEnd() : ProfileFixtures.ForBuild(reader.ReadToEnd());
    }

    /// <summary>Every pair of the terms, of one type or of two. The types of the two are not compared first.</summary>
    [Theory]
    [InlineData("values")]
    [InlineData("terms")]
    [InlineData("reference")]
    public void Every_pair_of_terms_is_as_Lean_says(string kernel)
    {
        LeanCorePrelude loaded = LeanCorePrelude.Load(Export("pairs"), useValueChecker: kernel == "values");
        // The early comparison of arguments has a budget of steps, and only a declaration gives it back.
        // One question after another would use it up, and the rest would not take that road.
        loaded.Tc.EarlyArgumentSteps = long.MaxValue / 4;
        var terms = new List<ExprId>();
        while (loaded.Names.Num(loaded.N("t"), (uint)terms.Count) is var name && loaded.Env.Contains(name))
            terms.Add(loaded.Env.Get(name).Value!.Value);
        // The terms are the same for 4.36 and 4.37, but 4.37 finds more of them equal.
        string[] rows = File.ReadAllLines(LeanProfile.PartialStructureEta && !LeanProfile.Renovated
            ? Path("pairs").Replace("-436", "-437", StringComparison.Ordinal) + ".txt" : Path("pairs") + ".txt");
        Assert.Equal(rows.Length, terms.Count);
        var reference = new RefChecker(loaded.Env, loaded.Arena, loaded.Tc);
        // The reference is slow, and takes a part of the pairs.
        int step = kernel == "reference" ? 7 : 1;
        var wrong = new List<string>();
        for (int i = 0; i < terms.Count; i++)
        {
            HashSet<int> equal = [.. rows[i].Split(' ', StringSplitOptions.RemoveEmptyEntries).Skip(1).Select(s => int.Parse(s, CultureInfo.InvariantCulture))];
            for (int j = 0; j < terms.Count; j++)
            {
                if ((i + j) % step != 0 && !equal.Contains(j)) continue;
                bool found;
                if (kernel == "reference")
                {
                    reference.ResetFuel();
                    found = reference.IsDefEq(terms[i], terms[j]);
                }
                else found = loaded.Tc.IsDefEq(terms[i], terms[j]);
                if (found != equal.Contains(j)) wrong.Add($"{i} {j}");
            }
        }
        Assert.Empty(wrong);
    }

    /// <summary>
    /// Declarations with an argument, a result or a binding that fits only if two of those terms are equal.
    /// Here the shortcuts of a declaration's own check take part as well. In <c>domains</c> the type of a
    /// binder is a family over a proof and other binders before it.
    /// </summary>
    [Theory]
    [InlineData("calls", true, true)]
    [InlineData("calls", true, false)]
    [InlineData("calls", false, true)]
    [InlineData("calls", false, false)]
    [InlineData("domains", true, true)]
    [InlineData("domains", true, false)]
    [InlineData("domains", false, true)]
    [InlineData("domains", false, false)]
    public void Every_declaration_is_judged_as_by_Lean(string file, bool useValueChecker, bool maskProofArguments)
    {
        var refused = new List<string>();
        LeanCorePrelude.Load(Export(file), useValueChecker, maskProofArguments, refused);
        string[] stated = File.ReadAllLines(Path(file) + ".txt");
        Assert.StartsWith("refused ", stated[1], StringComparison.Ordinal);
        Assert.Equal(stated[1].Split(' ').Skip(1).Select(n => "ask." + n), refused);
    }
}

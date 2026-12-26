// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.IO.Compression;
using System.Linq;
using Diesis.Cli;
using Diesis.Cli.Compare;
using Diesis.Load;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The fingerprint of what a declaration means leaves out how a theorem was proved. So it has to be the same whatever the proof contains, and whatever was asked before:
/// one object answers many questions, and records for each of them only what it needs.
/// </summary>
public sealed class MeaningFingerprintTests
{
    private const string Literal = """{"ie":2,"natVal":"5"}""";

    // "less" is a definition with a number. The theorem "holds" is proved by it or without, and "uses" names the theorem.
    private static readonly string[] Names = ["Nat", "less", "holds", "uses", "zero", "about"];

    private static ExportFile Small(string proof = "3", string number = "5", string nat = "0")
    {
        string text = string.Join('\n',
        [
            ProfileFixtures.Header,
            .. Names.Select((name, i) => $$$"""{"in":{{{i + 1}}},"str":{"pre":0,"str":"{{{name}}}"}}"""),
            """{"ie":0,"sort":0}""",
            """{"ie":1,"const":{"name":1,"us":[]}}""",
            Literal.Replace("5", number, StringComparison.Ordinal),
            """{"ie":3,"const":{"name":2,"us":[]}}""",
            """{"ie":4,"const":{"name":5,"us":[]}}""",
            """{"ie":5,"const":{"name":3,"us":[]}}""",
            """{"ie":6,"forallE":{"binderInfo":"default","body":0,"name":0,"type":0}}""",
            """{"ie":7,"const":{"name":4,"us":[]}}""",
            $$$"""{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":{{{nat}}}}}""",
            """{"axiom":{"isUnsafe":false,"levelParams":[],"name":5,"type":1}}""",
            """{"def":{"all":[2],"hints":"abbrev","levelParams":[],"name":2,"safety":"safe","type":1,"value":2}}""",
            $$$"""{"thm":{"all":[3],"levelParams":[],"name":3,"type":1,"value":{{{proof}}}}}""",
            """{"def":{"all":[4],"hints":"abbrev","levelParams":[],"name":4,"safety":"safe","type":1,"value":5}}""",
            """{"axiom":{"isUnsafe":false,"levelParams":[],"name":6,"type":7}}""",
        ]);
        using var stream = new MemoryStream(System.Text.Encoding.UTF8.GetBytes(text));
        return new ExportReader().Read(stream);
    }

    private static Dictionary<string, string> Ask(ExportFile file, IEnumerable<NameId> names)
    {
        var one = new StatementFingerprints(file, withProofs: false);
        return names.ToDictionary(n => LeanName.Format(file.Names, n), n => $"{one.OfDeclaration(n)} {one.Of(n)}");
    }

    private static NameId[] NamesOf(ExportFile file) => [.. file.Declarations.Select(static d => d.Name)];

    private static void AssertAnyOrder(ExportFile file)
    {
        NameId[] names = NamesOf(file);
        Dictionary<string, string> inFileOrder = Ask(file, names);
        Assert.Equal(inFileOrder, Ask(file, names.Reverse()));
        foreach (NameId name in names) Assert.Equal(inFileOrder[LeanName.Format(file.Names, name)], Ask(file, [name]).Values.Single());
    }

    [Fact]
    public void It_does_not_depend_on_what_was_asked_before() => AssertAnyOrder(Small());

    /// <summary>The same for what Lean itself has written, with its numbers and texts and a few hundred declarations.</summary>
    [Theory]
    [InlineData("calls")]
    [InlineData("domains")]
    public void It_does_not_depend_on_what_was_asked_before_in_an_export_of_Lean(string name)
    {
        string path = Path.Combine(AppContext.BaseDirectory, "fixtures", "edges", $"{name}-{(LeanProfile.Version.StartsWith("4.38", StringComparison.Ordinal) ? "438" : "436")}.ndjson.gz");
        using var stream = new GZipStream(File.OpenRead(path), CompressionMode.Decompress);
        ExportFile file = new ExportReader().Read(stream);
        Assert.True(file.Declarations.Count > 100);
        AssertAnyOrder(file);
    }

    [Theory]
    [InlineData("4")] // an axiom, and no number
    [InlineData("2")] // a number
    [InlineData("3")] // a definition with a number
    public void Another_proof_is_no_other_meaning_whether_there_is_a_number_in_it_or_not(string proof)
    {
        Dictionary<string, string> before = Ask(Small(), NamesOf(Small())), after = Ask(Small(proof), NamesOf(Small(proof)));
        Assert.Equal(before, after);
    }

    /// <summary>What does change a meaning still shows, in everything that rests on it and nowhere else.</summary>
    [Fact]
    public void What_a_declaration_rests_on_shows()
    {
        Dictionary<string, string> before = Ask(Small(), NamesOf(Small()));
        string[] Changed(ExportFile file) => [.. Ask(file, NamesOf(file)).Where(p => before[p.Key] != p.Value).Select(static p => p.Key)];
        // The number is in the proof of the theorem too, where it does not count.
        Assert.Equal(["less"], Changed(Small(number: "6")));
        Assert.Equal(["Nat", "zero", "less", "holds", "uses", "about"], Changed(Small(nat: "6")));
    }
}

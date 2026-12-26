// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Text;
using Diesis.Cli;
using Diesis.Cli.Compare;
using Diesis.Cli.Project;
using Diesis.Cli.Session;
using Diesis.Load;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// What an answer about a project reads off the declarations the kernel accepted. It has to be the same whether
/// the whole was checked at once or a part of it stood in a base before.
/// </summary>
public sealed class AcceptedDeclarationsTests
{
    [Theory]
    [InlineData("gate-a.ndjson")]
    [InlineData("gate-b.ndjson")]
    public void A_base_says_of_each_constant_what_the_whole_file_says(string fixture)
        => Compare(File.ReadAllText(ExportText.FixturePath(fixture)), parts: 12);

    /// <summary>What a statement with a literal means hangs on constants that it does not name.</summary>
    [Fact]
    public void The_same_with_literals_and_what_Lean_builds_in() => Compare(WithLiterals(LeanCorePrelude.Text()), parts: 3);

    private static void Compare(string export, int parts)
    {
        ExportModel model = ExportModel.Parse(export);
        string all = model.Write();
        string[] names = [];
        // The last ones first, so that a constant is asked about before anything that it rests on.
        string[] whole = Accepted(all, (file, checker) =>
        {
            names = [.. file.Declarations.SelectMany(Fingerprinter.NamesOf).Select(name => LeanName.Format(file.Names, new NameId(name))).Reverse()];
            return Told(CheckedDeclarations.OfWhole(file, checker), names);
        });
        Assert.True(names.Length > 20, $"{names.Length} constants");
        for (int part = 0; part <= parts; part++)
        {
            CheckedBase kept = Accepted(SessionComparison.Part(model, 0, model.Declarations.Count * part / parts), static (file, checker) => new CheckedBase(file, checker, static () => { }));
            string[]? onBase = null;
            SessionAnswer answer = kept.Ask(() => new ExportReader(CheckedBase.ReaderOptions).Read(new MemoryStream(Encoding.UTF8.GetBytes(all))), [], new QuestionLimits(),
                accepted => onBase = Told(accepted, names));
            Assert.True(answer.Verdict == QuestionVerdict.Accepted, $"{answer.FailedDeclaration}: {answer.Reason}");
            Assert.Equal(whole, onBase);
        }
    }

    private static string[] Told(CheckedDeclarations accepted, string[] names)
        => [$"{accepted.File.Declarations.Count} declarations", .. names.Select(name =>
        {
            Assert.True(LeanName.TryParse(accepted.File.Names, name, out NameId id), name);
            ConstantInfo constant = accepted.Checker.Environment.Get(id);
            IEnumerable<string> axioms = accepted.AxiomsOf(id).Select(axiom => $"{LeanName.Format(accepted.File.Names, axiom)} {accepted.StatementOf(axiom)}").Order(StringComparer.Ordinal);
            return string.Create(CultureInfo.InvariantCulture, $"{name} {constant.Kind} {constant.Reducibility} {constant.Height} states {accepted.StatementOf(id)}, means {accepted.MeaningOf(id)}, says {accepted.MeaningOfDeclaration(id)}, rests on {string.Join(", ", axioms)}");
        })];

    private static T Accepted<T>(string export, Func<ExportFile, TypeChecker, T> read)
        where T : class
    {
        var text = new ExportInMemory();
        text.Write(Encoding.UTF8.GetBytes(export));
        T? result = null;
        var host = new ProjectHost(text, TextWriter.Null, (file, checker) => result = read(file, checker), secondLimit: 0);
        Assert.Equal(CheckExport.ExitAccepted, CheckExport.RunFor(host, "the test", 1, null));
        return result!;
    }

    // Adds `greets : "a" = "a"`, an axiom, `greeted`, the same as a theorem, and `seven : 7 = 7`.
    private static string WithLiterals(string export)
    {
        string[] lines = export.TrimEnd('\n').Split('\n');
        int name = Next("{\"in\":"), level = Next("{\"il\":"), term = Next("{\"ie\":");
        int greets = name, greeted = name + 1, seven = name + 2;
        int equal = term, refl = term + 1;
        return string.Join('\n', (string[])[
            .. lines,
            $$$"""{"in":{{{greets}}},"str":{"pre":0,"str":"greets"}}""",
            $$$"""{"in":{{{greeted}}},"str":{"pre":0,"str":"greeted"}}""",
            $$$"""{"in":{{{seven}}},"str":{"pre":0,"str":"seven"}}""",
            $$$"""{"il":{{{level}}},"succ":0}""",
            $$$"""{"ie":{{{equal}}},"const":{"name":{{{Known(0, "Eq")}}},"us":[{{{level}}}]}}""",
            $$$"""{"ie":{{{refl}}},"const":{"name":{{{Known(Known(0, "Eq"), "refl")}}},"us":[{{{level}}}]}}""",
            .. Both(term + 2, "String", "\"strVal\":\"a\""),
            .. Both(term + 10, "Nat", "\"natVal\":\"7\""),
            $$$"""{"axiom":{"isUnsafe":false,"levelParams":[],"name":{{{greets}}},"type":{{{term + 6}}}}}""",
            $$$"""{"thm":{"all":[{{{greeted}}}],"levelParams":[],"name":{{{greeted}}},"type":{{{term + 6}}},"value":{{{term + 8}}}}}""",
            $$$"""{"thm":{"all":[{{{seven}}}],"levelParams":[],"name":{{{seven}}},"type":{{{term + 14}}},"value":{{{term + 16}}}}}""",
        ]) + "\n";

        // The type at first, then the literal, the equation in three steps and its proof in two.
        string[] Both(int first, string type, string literal) =>
        [
            $$$"""{"ie":{{{first}}},"const":{"name":{{{Known(0, type)}}},"us":[]}}""",
            $$$"""{"ie":{{{first + 1}}},{{{literal}}}}""",
            $$$"""{"ie":{{{first + 2}}},"app":{"arg":{{{first}}},"fn":{{{equal}}}}}""",
            $$$"""{"ie":{{{first + 3}}},"app":{"arg":{{{first + 1}}},"fn":{{{first + 2}}}}}""",
            $$$"""{"ie":{{{first + 4}}},"app":{"arg":{{{first + 1}}},"fn":{{{first + 3}}}}}""",
            $$$"""{"ie":{{{first + 5}}},"app":{"arg":{{{first}}},"fn":{{{refl}}}}}""",
            $$$"""{"ie":{{{first + 6}}},"app":{"arg":{{{first + 1}}},"fn":{{{first + 5}}}}}""",
            $$$"""{"ie":{{{first + 7}}},"sort":0}""",
        ];

        int Next(string kind) => lines.Where(line => line.StartsWith(kind, StringComparison.Ordinal))
            .Max(line => int.Parse(line.AsSpan(kind.Length, line.IndexOf(',', StringComparison.Ordinal) - kind.Length), CultureInfo.InvariantCulture)) + 1;

        int Known(int prefix, string last)
        {
            string line = lines.Single(line => line.StartsWith("{\"in\":", StringComparison.Ordinal) && line.EndsWith($$$""","str":{"pre":{{{prefix}}},"str":"{{{last}}}"}}""", StringComparison.Ordinal));
            return int.Parse(line.AsSpan(6, line.IndexOf(',', StringComparison.Ordinal) - 6), CultureInfo.InvariantCulture);
        }
    }
}

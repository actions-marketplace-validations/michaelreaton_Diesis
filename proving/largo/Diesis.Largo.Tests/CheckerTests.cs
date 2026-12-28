// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Text;
using System.Text.Json.Nodes;
using Xunit;

namespace Diesis.Largo.Tests;

/// <summary>The whole way from a file to a verdict. <c>sample.ndjson</c> was made from <c>Sample.lean</c>.</summary>
public sealed class CheckerTests : IDisposable
{
    private readonly string _folder = Directory.CreateTempSubdirectory().FullName;

    public void Dispose() => Directory.Delete(_folder, true);

    [Fact]
    public void AcceptsAFileOfLean()
    {
        (Verdict verdict, Checker checker) = Check(Sample());
        Assert.Equal(("", Verdict.Accepted), (checker.Reason, verdict));
        // Five basic declarations come before every file, and the file has two of them itself.
        Assert.Equal((34, 37), (checker.Declarations, checker.Accepted));
    }

    [Fact]
    public void AProgramInAFileChangesNothing()
    {
        // The program is in the assembly. These files are what an older version would have read.
        int[] numbers = Machines.Numbers();
        int[] changed = [.. numbers];
        changed[ProgramTests.ComparisonWithItself] = 3;
        foreach (int[] program in new[] { changed, numbers[..^2], [.. numbers, 10, 0, 16, 0] })
        {
            File.Copy(Path.Combine(AppContext.BaseDirectory, "prelude.trees"), Path.Combine(_folder, "prelude.trees"), true);
            File.WriteAllText(Path.Combine(_folder, "program.words"), string.Join(' ', program));
            string path = Path.Combine(_folder, "file.ndjson");
            File.WriteAllLines(path, ProgramTests.WrongTheorem);
            Assert.Equal(Verdict.Rejected, new Checker(_folder).Check(path));
        }
    }

    [Fact]
    public void AnUnusedSorryIsCountedAndNotStored()
    {
        // As con-leche: one that nothing uses is accepted, twice as well, because it is never stored.
        (Verdict verdict, Checker checker) = Check([.. s_sorry, Sorry, Sorry]);
        Assert.Equal((Verdict.Accepted, 2), (verdict, checker.Declarations));
    }

    [Fact]
    public void AUsedSorryIsDeclinedOnlyIfItWasDeclaredBefore()
    {
        Assert.Equal(Verdict.Declined, Check([.. s_sorry, Sorry, UseOfSorry]).Verdict);
        Assert.Equal(Verdict.Rejected, Check([.. s_sorry, UseOfSorry]).Verdict);
        Assert.Equal(Verdict.Rejected, Check([.. s_sorry, UseOfSorry, Sorry]).Verdict);
    }

    [Fact]
    public void AFileWithoutDeclarationsSaysSo()
    {
        (Verdict verdict, Checker checker) = Check([Sample()[0]]);
        Assert.Equal((Verdict.Accepted, 0, "The file has no declaration."), (verdict, checker.Declarations, checker.Reason));
    }

    /// <summary>It may have been cut off, and then "accepted" would say too much.</summary>
    [Fact]
    public void AnEmptyFileIsDeclined()
    {
        (Verdict verdict, Checker checker) = CheckText("");
        Assert.Equal((Verdict.Declined, 0, "The file is empty."), (verdict, checker.Declarations, checker.Reason));
        Assert.Null(checker.Acceptance);
    }

    [Theory]
    [InlineData("ctors", "isUnsafe", "\"null\"")]
    [InlineData("ctors", "isUnsafe", "null")]
    [InlineData("recs", "isUnsafe", "\"null\"")]
    [InlineData("types", "isUnsafe", "\"null\"")]
    [InlineData("types", "isRec", "1")]
    [InlineData("types", "isReflexive", "\"false\"")]
    [InlineData("types", "numIndices", "\"0\"")]
    public void RejectsAFlagThatIsNoFlag(string part, string flag, string value)
    {
        string[] lines = Sample();
        int first = Array.FindIndex(lines, l => l.StartsWith("{\"inductive\"", StringComparison.Ordinal));
        JsonNode line = JsonNode.Parse(lines[first])!;
        Assert.Equal(Verdict.Accepted, Check([.. lines[..first], line.ToJsonString()]).Verdict);
        line["inductive"]![part]![0]![flag] = JsonNode.Parse(value);
        (Verdict verdict, Checker checker) = Check([.. lines[..first], line.ToJsonString()]);
        Assert.Equal(Verdict.Rejected, verdict);
        Assert.StartsWith($"line {first + 1}:", checker.Reason);
    }

    [Theory]
    // The statement 2 + 2 = 4 gets the proof of p ∧ q → q ∧ p, and the other way round.
    [InlineData("Sample.two_and_two", "Sample.both")]
    [InlineData("Sample.both", "Sample.mirror_mirror")]
    public void RejectsATheoremWithTheProofOfAnotherOne(string theorem, string other)
    {
        string[] lines = Sample();
        int one = Theorem(lines, theorem);
        string proof = lines[Theorem(lines, other)].Split("\"value\":")[1];
        // At the end, where every term has been read.
        string wrong = lines[one].Split("\"value\":")[0] + "\"value\":" + proof;
        Assert.NotEqual(lines[one], wrong);
        lines[one] = "";
        Assert.Equal(Verdict.Rejected, Check([.. lines.Where(l => l != ""), wrong]).Verdict);
    }

    [Fact]
    public void RejectsAConstantThatIsNotThere()
    {
        string[] lines = Sample();
        int first = Array.FindIndex(lines, l => l.StartsWith("{\"inductive\"", StringComparison.Ordinal) && l.Contains("\"numParams\":0"));
        Assert.Equal(Verdict.Rejected, Check([.. lines[..first], .. lines[(first + 1)..]]).Verdict);
    }

    /// <summary>An unknown constant is rejected, and a text before the declarations for texts, or a declared <c>sorryAx</c>, is declined. If a block has more than one, the first one that the check comes to decides. The answers are those of con-leche's program.</summary>
    [Theory]
    [InlineData("types 0 ghost", Verdict.Rejected)]
    [InlineData("types 0 text", Verdict.Declined)]
    [InlineData("types 0 sorry", Verdict.Declined)]
    [InlineData("ctors 0 ghost", Verdict.Rejected)]
    [InlineData("ctors 0 text", Verdict.Declined)]
    [InlineData("ctors 0 sorry", Verdict.Declined)]
    [InlineData("ctors 1 ghost", Verdict.Rejected)]
    [InlineData("ctors 1 text", Verdict.Declined)]
    [InlineData("ctors 1 sorry", Verdict.Declined)]
    [InlineData("recs 0 ghost", Verdict.Rejected)]
    [InlineData("recs 0 text", Verdict.Rejected)]
    [InlineData("recs 0 sorry", Verdict.Rejected)]
    [InlineData("rules 1 ghost", Verdict.Rejected)]
    [InlineData("rules 1 text", Verdict.Rejected)]
    [InlineData("rules 1 sorry", Verdict.Declined)]
    [InlineData("ctors 0 ghost, ctors 1 sorry", Verdict.Rejected)]
    [InlineData("ctors 0 sorry, ctors 1 ghost", Verdict.Declined)]
    [InlineData("ctors 0 text, ctors 1 ghost", Verdict.Declined)]
    [InlineData("ctors 1 text, recs 0 ghost", Verdict.Declined)]
    public void TheFirstUnknownConstantOfABlockDecides(string places, Verdict expected)
    {
        string[] lines = Sample();
        int block = Array.FindIndex(lines, l => l.StartsWith("{\"inductive\"", StringComparison.Ordinal));
        JsonNode line = JsonNode.Parse(lines[block])!;
        List<string> added =
        [
            """{"in":9001,"str":{"pre":0,"str":"Ghost"}}""",
            """{"in":9002,"str":{"pre":0,"str":"sorryAx"}}""",
            """{"ie":9000,"sort":0}""",
            """{"const":{"name":9001,"us":[]},"ie":9001}""",
            """{"const":{"name":9002,"us":[]},"ie":9002}""",
            """{"ie":9003,"strVal":"a text"}""",
            """{"bvar":0,"ie":9004}""",
            """{"forallE":{"binderInfo":"default","body":9004,"name":0,"type":9000},"ie":9005}""",
            """{"axiom":{"isUnsafe":false,"levelParams":[],"name":9002,"type":9005}}""",
        ];
        int next = 9006;
        foreach (string[] place in places.Split(", ").Select(p => p.Split(' ')))
        {
            int unknown = place[2] switch { "ghost" => 9001, "sorry" => 9002, _ => 9003 };
            int index = int.Parse(place[1]);
            JsonNode inductive = line["inductive"]!;
            (JsonNode holder, string key) = place[0] == "rules" ? (inductive["recs"]![0]!["rules"]![index]!, "rhs") : (inductive[place[0]]![index]!, "type");
            // The constant goes into the type of the first variable, or in front of a term without one.
            JsonNode term = JsonNode.Parse(lines.Single(l => l.Contains($"\"ie\":{holder[key]}") && JsonNode.Parse(l)!["ie"]?.GetValue<int>() == holder[key]!.GetValue<int>()))!;
            string? binder = term["forallE"] is not null ? "forallE" : term["lam"] is not null ? "lam" : null;
            int inner = binder is null ? holder[key]!.GetValue<int>() : term[binder]!["type"]!.GetValue<int>();
            added.Add($$$"""{"ie":{{{next}}},"letE":{"body":{{{inner}}},"name":0,"nondep":false,"type":9000,"value":{{{unknown}}} } }""");
            if (binder is not null)
            {
                term[binder]!["type"] = next++;
                term["ie"] = next;
                added.Add(term.ToJsonString());
            }
            holder[key] = next++;
        }
        Assert.Equal(expected, Check([.. lines[..block], .. added, line.ToJsonString()]).Verdict);
    }

    [Fact]
    public void DeclinesAnAxiomThatItDoesNotKnow() =>
        // ∀ (p : Prop), p
        Assert.Equal(Verdict.Declined, Check([
            Sample()[0],
            """{"in":1,"str":{"pre":0,"str":"everything"}}""",
            """{"ie":0,"sort":0}""",
            """{"bvar":0,"ie":1}""",
            """{"forallE":{"binderInfo":"default","body":1,"name":1,"type":0},"ie":2}""",
            """{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":2}}"""]).Verdict);

    [Theory]
    [InlineData("""{"ie":0,"sort":7}""")]
    [InlineData("""{"ie":0,"sort":0,"more":0}""")]
    [InlineData("""{"in":0,"str":{"pre":0,"str":"twice"}}""")]
    [InlineData("""{"in":1,"str":{"pre":0,"pre":0,"str":"twice"}}""")]
    [InlineData("""{"meta":{}}""")]
    [InlineData("""{"in":1,"str":{"pre":0}}""")]
    [InlineData("""{"ie":0,"natVal":"-1"}""")]
    [InlineData("no object")]
    public void RejectsALineThatIsNotInTheFormat(string line)
    {
        (Verdict verdict, Checker checker) = Check([Sample()[0], line]);
        Assert.Equal(Verdict.Rejected, verdict);
        Assert.StartsWith("line 2:", checker.Reason);
    }

    [Fact]
    public void RejectsBytesThatAreNoText()
    {
        string path = Path.Combine(_folder, "bytes.ndjson");
        byte[] name = [.. Encoding.UTF8.GetBytes("{\"in\":1,\"str\":{\"pre\":0,\"str\":\""), 0xFF, .. Encoding.UTF8.GetBytes("\"}}\n")];
        File.WriteAllBytes(path, [.. Encoding.UTF8.GetBytes(Sample()[0] + "\n"), .. name]);
        Assert.Equal(Verdict.Rejected, new Checker(AppContext.BaseDirectory).Check(path));
    }

    /// <summary>A file that is too large is not a wrong one. The machine has a limit of its own, and what it throws there would mean "rejected" if the reader ran into it.</summary>
    [Fact]
    public void AFileWithTooManyValuesIsDeclined()
    {
        Assert.Equal(Trees.MachineLimit, typeof(Machine).Assembly.GetType("Diesis.Largo.ValueTable")!.GetField("SizeLimit", BindingFlags.NonPublic | BindingFlags.Static)!.GetRawConstantValue());
        Machine machine = Machine.Checked();
        // Names that nothing uses, so only the reader can notice them.
        string[] lines = [Sample()[0], .. Enumerable.Range(1, 200_000).Select(i => $$$"""{"in":{{{i}}},"num":{"pre":0,"i":{{{i}}} } }""")];
        string path = Path.Combine(_folder, "file.ndjson");
        File.WriteAllLines(path, lines);
        var error = Assert.Throws<DeclinedException>(() => ExportFile.Read(new Trees(machine) { MostValues = 200_000 }, path));
        Assert.Equal("The file has more values than allowed.", error.Message);
        Assert.Empty(ExportFile.Read(new Trees(Machine.Checked()), path));
        // Counted by the machine, which has some values of its own from the start.
        int count = machine.Number(12_345_678);
        Assert.Equal(200_000, count);
    }

    [Fact]
    public void TheLimitOfFactsIsExact()
    {
        string path = Path.Combine(AppContext.BaseDirectory, "sample.ndjson");
        var free = new Checker(AppContext.BaseDirectory);
        Assert.Equal(Verdict.Accepted, free.Check(path));
        Assert.Equal(Verdict.Accepted, new Checker(AppContext.BaseDirectory) { MostFacts = free.Facts }.Check(path));
        Assert.Equal(Verdict.Declined, new Checker(AppContext.BaseDirectory) { MostFacts = free.Facts - 1 }.Check(path));
        Assert.Equal(Verdict.Declined, new Checker(AppContext.BaseDirectory) { MostFacts = 1000 }.Check(path));
    }

    [Theory]
    [InlineData("1", Verdict.Accepted)]
    [InlineData("-7", Verdict.Accepted)]
    [InlineData("2.5", Verdict.Rejected)]
    [InlineData("1e3", Verdict.Rejected)]
    public void TheHeaderHasOnlyIntegers(string number, Verdict expected) =>
        Assert.Equal(expected, Check(["{\"meta\":{\"extra\":[" + number + "]}}"]).Verdict);

    [Theory]
    [InlineData("-0", Verdict.Accepted)]
    [InlineData("-1", Verdict.Rejected)]
    [InlineData("0.0", Verdict.Rejected)]
    public void MinusZeroIsZero(string number, Verdict expected) =>
        Assert.Equal(expected, Check([Sample()[0], "{\"ie\":0,\"sort\":" + number + "}"]).Verdict);

    private const string Sorry = """{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":2}}""";
    private const string UseOfSorry = """{"thm":{"levelParams":[],"name":2,"type":2,"value":3}}""";

    /// <summary>The names <c>sorryAx</c> and <c>u</c>, the type <c>∀ (p : Prop), p</c> and the constant <c>sorryAx</c>.</summary>
    private static readonly string[] s_sorry =
    [
        Sample()[0],
        """{"in":1,"str":{"pre":0,"str":"sorryAx"}}""",
        """{"in":2,"str":{"pre":0,"str":"u"}}""",
        """{"ie":0,"sort":0}""",
        """{"bvar":0,"ie":1}""",
        """{"forallE":{"binderInfo":"default","body":1,"name":0,"type":0},"ie":2}""",
        """{"const":{"name":1,"us":[]},"ie":3}""",
    ];

    private static string[] Sample() => File.ReadAllLines(Path.Combine(AppContext.BaseDirectory, "sample.ndjson"));

    /// <summary>The line of this theorem.</summary>
    private static int Theorem(string[] lines, string name)
    {
        string last = name.Split('.')[1];
        string index = lines.Single(l => l.Contains($"\"str\":\"{last}\"")).Split("\"in\":")[1].Split(',', '}')[0];
        return Array.FindIndex(lines, l => l.StartsWith("{\"thm\"", StringComparison.Ordinal) && l.Contains($"\"name\":{index},"));
    }

    [Theory]
    [InlineData("""{"meta":{"\ud800":0}}""")]
    [InlineData("""{"meta":{"\udc00":0}}""")]
    [InlineData("""{"meta":{"":"\ud800"}}""")]
    [InlineData("""{"meta":{"":["\udc00"]}}""")]
    public void EveryTextOfTheHeaderIsAText(string header) => Assert.Equal(Verdict.Rejected, CheckText(header).Verdict);

    [Theory]
    [InlineData("{\"meta\":{}}\r ", Verdict.Accepted)]
    [InlineData("{\r\"meta\":{}}", Verdict.Accepted)]
    [InlineData("\r{\"meta\":{}}", Verdict.Accepted)]
    [InlineData("{\"meta\":{}}\r\n{\"ie\":0,\"sort\":0}\r\n", Verdict.Accepted)]
    [InlineData("{\"meta\":{}}\r{\"ie\":0,\"sort\":0}", Verdict.Rejected)]
    [InlineData("{\"meta\":{}}\n\n", Verdict.Rejected)]
    [InlineData("\n", Verdict.Rejected)]
    [InlineData("", Verdict.Declined)]
    public void OnlyALineFeedEndsALine(string text, Verdict expected) => Assert.Equal(expected, CheckText(text).Verdict);

    [Theory]
    [InlineData(65)]
    [InlineData(100_000)]
    public void AHeaderMayBeDeep(int depth) =>
        Assert.Equal(Verdict.Accepted, CheckText("{\"meta\":{\"\":" + new string('[', depth) + new string(']', depth) + "}}").Verdict);

    [Fact]
    public void ALineMayBeLong() =>
        Assert.Equal(Verdict.Accepted, CheckText("{\"meta\":{\"\":\"" + new string('x', 300_000) + "\"}}\n{\"ie\":0,\"sort\":0}").Verdict);

    /// <summary>These members are not used, so it does not matter whether their names are there. They still have to be numbers.</summary>
    [Theory]
    [InlineData("def", "[2]", Verdict.Accepted)]
    [InlineData("def", "[\"2\"]", Verdict.Rejected)]
    [InlineData("inductive", "[99]", Verdict.Accepted)]
    [InlineData("inductive", "99", Verdict.Rejected)]
    public void AnUnusedListOfNamesIsNotLookedUp(string kind, string all, Verdict expected)
    {
        string[] lines = Sample();
        lines = lines[..(Array.FindIndex(lines, l => l.StartsWith("{\"inductive\"", StringComparison.Ordinal)) + 1)];
        if (kind == "def") lines = [.. s_types, """{"def":{"levelParams":[],"name":1,"type":1,"safety":"safe","value":0}}"""];
        JsonNode line = JsonNode.Parse(lines[^1])!;
        line[kind]!["all"] = JsonNode.Parse(all);
        lines[^1] = line.ToJsonString();
        Assert.Equal(expected, Check(lines).Verdict);
    }

    /// <summary>What con-leche looks up before it asks whether the declaration is safe makes the file wrong, and what it looks up later does not.</summary>
    [Theory]
    [InlineData("""{"axiom":{"levelParams":[],"name":1,"type":0,"isUnsafe":true}}""", Verdict.Declined)]
    [InlineData("""{"axiom":{"levelParams":[],"name":1,"type":99,"isUnsafe":true}}""", Verdict.Rejected)]
    [InlineData("""{"axiom":{"levelParams":[],"name":99,"type":0,"isUnsafe":true}}""", Verdict.Rejected)]
    [InlineData("""{"opaque":{"levelParams":[],"name":1,"type":99,"value":0,"isUnsafe":true}}""", Verdict.Rejected)]
    [InlineData("""{"opaque":{"levelParams":[],"name":1,"type":1,"value":99,"isUnsafe":true}}""", Verdict.Declined)]
    [InlineData("""{"opaque":{"levelParams":[],"name":1,"type":1,"value":"0","isUnsafe":true}}""", Verdict.Rejected)]
    [InlineData("""{"def":{"levelParams":[],"name":1,"type":99,"safety":"partial","value":0}}""", Verdict.Rejected)]
    [InlineData("""{"def":{"levelParams":[],"name":1,"type":1,"safety":"partial","value":99}}""", Verdict.Declined)]
    [InlineData("""{"def":{"levelParams":[],"name":1,"type":1,"safety":"partial","value":-1}}""", Verdict.Rejected)]
    public void AnUnsafeDeclarationMustBeWellFormed(string line, Verdict expected) => Assert.Equal(expected, Check([.. s_types, line]).Verdict);

    /// <summary>The name <c>u</c>, and the terms <c>Prop</c> and <c>Type</c>.</summary>
    private static readonly string[] s_types =
    [
        """{"meta":{}}""",
        """{"in":1,"str":{"pre":0,"str":"u"}}""",
        """{"il":1,"succ":0}""",
        """{"ie":0,"sort":0}""",
        """{"ie":1,"sort":1}""",
    ];

    [Fact]
    public void EveryFileHasItsOwnCount()
    {
        string path = Path.Combine(_folder, "file.ndjson");
        File.WriteAllText(path, """{"meta":{}}""");
        var once = new Checker(AppContext.BaseDirectory);
        Assert.Equal(Verdict.Accepted, once.Check(path));
        var twice = new Checker(AppContext.BaseDirectory) { MostFacts = once.Facts };
        for (int i = 0; i < 2; i++)
        {
            Assert.Equal((Verdict.Accepted, once.Facts, once.Accepted), (twice.Check(path), twice.Facts, twice.Accepted));
        }
        var less = new Checker(AppContext.BaseDirectory) { MostFacts = once.Facts - 1 };
        Assert.Equal(Verdict.Declined, less.Check(path));
        Assert.True(less.Facts >= once.Facts);
        File.WriteAllText(path, "no file");
        Assert.Equal((Verdict.Rejected, 0L, 0, 0), (twice.Check(path), twice.Facts, twice.Accepted, twice.Declarations));
    }

    private (Verdict Verdict, Checker Checker) Check(string[] lines) => CheckText(string.Join('\n', lines) + "\n");

    private (Verdict Verdict, Checker Checker) CheckText(string text)
    {
        string path = Path.Combine(_folder, "file.ndjson");
        File.WriteAllText(path, text);
        var checker = new Checker(AppContext.BaseDirectory);
        return (checker.Check(path), checker);
    }
}

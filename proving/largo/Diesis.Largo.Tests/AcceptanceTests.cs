// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using Xunit;

namespace Diesis.Largo.Tests;

/// <summary>What a machine says after the check: whether the declarations of a file are stored as the file has them. That it never says so wrongly is proved (Proofs/Stored.lean). These tests declare one thing and ask for another, as a wrong reader or a wrong order would.</summary>
public sealed class AcceptanceTests : IDisposable
{
    private readonly string _folder = Directory.CreateTempSubdirectory().FullName;

    public void Dispose() => Directory.Delete(_folder, true);

    /// <summary>The names <c>u</c>, <c>a</c>, <c>b</c> and <c>sorryAx</c>. Term 4 is <c>∀ (p : Prop), p → p</c>, and 6 is its proof. Term 9 is <c>∀ (p : Prop), p → p → p</c>, and 12 and 15 are its two proofs.</summary>
    private static readonly string[] s_terms =
    [
        """{"meta":{}}""",
        """{"in":1,"str":{"pre":0,"str":"u"}}""",
        """{"in":2,"str":{"pre":0,"str":"a"}}""",
        """{"in":3,"str":{"pre":0,"str":"b"}}""",
        """{"in":4,"str":{"pre":0,"str":"sorryAx"}}""",
        """{"ie":0,"sort":0}""",
        """{"bvar":0,"ie":1}""",
        """{"bvar":1,"ie":2}""",
        """{"forallE":{"binderInfo":"default","body":2,"name":1,"type":1},"ie":3}""",
        """{"forallE":{"binderInfo":"default","body":3,"name":1,"type":0},"ie":4}""",
        """{"ie":5,"lam":{"binderInfo":"default","body":1,"name":1,"type":1}}""",
        """{"ie":6,"lam":{"binderInfo":"default","body":5,"name":1,"type":0}}""",
        """{"bvar":2,"ie":16}""",
        """{"forallE":{"binderInfo":"default","body":16,"name":1,"type":2},"ie":7}""",
        """{"forallE":{"binderInfo":"default","body":7,"name":1,"type":1},"ie":8}""",
        """{"forallE":{"binderInfo":"default","body":8,"name":1,"type":0},"ie":9}""",
        """{"ie":10,"lam":{"binderInfo":"default","body":1,"name":1,"type":2}}""",
        """{"ie":11,"lam":{"binderInfo":"default","body":10,"name":1,"type":1}}""",
        """{"ie":12,"lam":{"binderInfo":"default","body":11,"name":1,"type":0}}""",
        """{"ie":13,"lam":{"binderInfo":"default","body":2,"name":1,"type":2}}""",
        """{"ie":14,"lam":{"binderInfo":"default","body":13,"name":1,"type":1}}""",
        """{"ie":15,"lam":{"binderInfo":"default","body":14,"name":1,"type":0}}""",
    ];

    private const string One = """{"thm":{"levelParams":[],"name":2,"type":4,"value":6}}""";
    private const string Two = """{"thm":{"levelParams":[],"name":3,"type":9,"value":12}}""";
    private const string Definition = """{"def":{"hints":"abbrev","levelParams":[],"name":3,"safety":"safe","type":9,"value":12}}""";
    private const string Opaque = """{"opaque":{"isUnsafe":false,"levelParams":[],"name":3,"type":9,"value":12}}""";

    [Theory]
    [InlineData("the same", One, One, true)]
    [InlineData("the same", Two, Two, true)]
    [InlineData("the same", Definition, Definition, true)]
    [InlineData("the same", Opaque, Opaque, true)]
    [InlineData("nothing", "", One, false)]
    [InlineData("nothing", "", Definition, false)]
    [InlineData("nothing", "", Opaque, false)]
    [InlineData("another one", One, Two, false)]
    [InlineData("another name", """{"thm":{"levelParams":[],"name":3,"type":4,"value":6}}""", One, false)]
    [InlineData("another type", """{"thm":{"levelParams":[],"name":2,"type":9,"value":12}}""", One, false)]
    [InlineData("other parameters", """{"thm":{"levelParams":[1],"name":2,"type":4,"value":6}}""", One, false)]
    [InlineData("another name", """{"opaque":{"isUnsafe":false,"levelParams":[],"name":2,"type":9,"value":12}}""", Opaque, false)]
    [InlineData("another type", """{"opaque":{"isUnsafe":false,"levelParams":[],"name":3,"type":4,"value":6}}""", Opaque, false)]
    [InlineData("another value", """{"def":{"hints":"abbrev","levelParams":[],"name":3,"safety":"safe","type":9,"value":15}}""", Definition, false)]
    [InlineData("another type", """{"def":{"hints":"abbrev","levelParams":[],"name":3,"safety":"safe","type":4,"value":6}}""", Definition, false)]
    [InlineData("no definition", Two, Definition, false)]
    // A theorem stands for its statement, so another proof of it is as good.
    [InlineData("another proof", """{"thm":{"levelParams":[],"name":3,"type":9,"value":15}}""", Two, true)]
    // The one exception: the check accepts this axiom, and stores it never.
    [InlineData("nothing", "", """{"axiom":{"isUnsafe":false,"levelParams":[],"name":4,"type":4}}""", true)]
    [InlineData("nothing", "", """{"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":4}}""", false)]
    public void SaysWhetherADeclarationIsStored(string what, string declared, string asked, bool expected)
    {
        Assert.NotEqual("", what);
        Assert.Equal(expected, IsStored([.. s_terms, declared], [.. s_terms, asked]));
    }

    [Fact]
    public void EveryMemberOfAnInductiveTypeIsCompared()
    {
        string[] lines = File.ReadAllLines(Path.Combine(AppContext.BaseDirectory, "sample.ndjson"));
        lines = lines[..(Array.FindIndex(lines, l => l.StartsWith("{\"inductive\"", StringComparison.Ordinal)) + 1)];
        (Machine machine, int[] file) = Declared(lines, lines);
        var trees = new Trees(machine);
        Assert.True(IsStored(machine, file));
        int block = file[^1];
        List<int> members = trees.Items(trees.Part(block, 0));
        // A type, two constructors and a recursor. The reader refuses most such changes in a file, so these are made after it.
        Assert.Equal(4, members.Count);
        for (int member = 0; member < members.Count; member++)
        {
            int constant = trees.Part(members[member], 0);
            for (int field = 0; field < 3; field++)
            {
                int other = field == 1 ? trees.List([trees.Part(constant, 0)]) : trees.Part(trees.Part(members[(member + 1) % 4], 0), field);
                Assert.NotEqual(trees.Part(constant, field), other);
                int changed = With(trees, members[member], 0, With(trees, constant, field, other));
                int wrong = With(trees, block, 0, trees.List([.. members.Select((m, i) => i == member ? changed : m)]));
                Assert.False(IsStored(machine, [wrong]));
            }
        }
    }

    /// <summary>The tree with another one in this place.</summary>
    private static int With(Trees trees, int tree, int place, int part)
    {
        int[] parts = [.. trees.Parts(tree)];
        parts[place] = part;
        return trees.Tree(trees.Tag(tree), parts);
    }

    [Fact]
    public void EveryDeclarationIsAskedFor()
    {
        (Machine machine, int[] file) = Declared([.. s_terms, One], [.. s_terms, One, Two]);
        Assert.Equal(0, Acceptance.Of(machine, []).Declarations);
        Assert.Equal(1, Acceptance.Of(machine, [file[0]]).Declarations);
        Assert.Equal(2, Acceptance.Of(machine, [file[0], file[0]]).Declarations);
        // The second one is not stored.
        Assert.Throws<InvalidOperationException>(() => Acceptance.Of(machine, file));
        Assert.Equal(0, machine.Declare(file[1]));
        Assert.Equal(2, Acceptance.Of(machine, file).Declarations);
        // This is no declaration, and that no value.
        Assert.Throws<InvalidOperationException>(() => Acceptance.Of(machine, [machine.Tree(99, [])]));
        Assert.Throws<ArgumentException>(() => Acceptance.Of(machine, [int.MinValue]));
    }

    [Fact]
    public void OfIsTheOnlyWayToAnAcceptance()
    {
        const BindingFlags all = BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance | BindingFlags.Static | BindingFlags.DeclaredOnly;
        Type type = typeof(Acceptance);
        Assert.True(type.IsSealed);
        Assert.All(type.GetConstructors(all), c => Assert.True(c.IsPrivate));
        Assert.Empty(type.GetNestedTypes(all));
        Assert.All(type.GetFields(all), f => Assert.True(f.IsPrivate && f.IsInitOnly));
        Assert.Equal([nameof(Acceptance.Of)], type.Assembly.GetTypes().SelectMany(t => t.GetMethods(all)).Where(m => m.ReturnType == type).Select(m => m.Name));
    }

    /// <summary>Whether everything in the second file is stored after the declarations of the first one.</summary>
    private bool IsStored(string[] declared, string[] asked)
    {
        (Machine machine, int[] file) = Declared(declared, asked);
        return IsStored(machine, file);
    }

    private static bool IsStored(Machine machine, int[] file)
    {
        bool all = file.All(machine.Stores);
        try
        {
            Assert.Equal(file.Length, Acceptance.Of(machine, file).Declarations);
            return all;
        }
        catch (InvalidOperationException)
        {
            Assert.False(all);
            return false;
        }
    }

    /// <summary>A machine that has declared the first file, and the declarations of the second one.</summary>
    private (Machine Machine, int[] Asked) Declared(string[] declared, string[] asked)
    {
        Machine machine = Machine.Checked();
        var trees = new Trees(machine);
        machine.UsePins(trees.List([]));
        int[] file = Read(trees, asked);
        Assert.All(Read(trees, declared), declaration => Assert.Equal(0, machine.Declare(declaration)));
        return (machine, file);
    }

    private int[] Read(Trees trees, string[] lines)
    {
        string path = Path.Combine(_folder, "file.ndjson");
        File.WriteAllLines(path, lines.Where(l => l != ""));
        return [.. ExportFile.Read(trees, path)];
    }
}

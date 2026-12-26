// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.IO;
using System.Linq;
using System.Text;
using Diesis.Load.Compiled;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The reader of compiled modules against Lean's own <c>leanexport</c>: for each Lean version the
/// fixture holds the text that <c>leanexport</c> wrote for a list of names, and the reader has to
/// write the same bytes for the same names.
/// </summary>
public sealed class CompiledExportTests
{
    public static TheoryData<string, string> Exports
    {
        get
        {
            var data = new TheoryData<string, string>();
            foreach (string version in CompiledFixture.Versions)
                foreach (string module in new[] { "Small", "Parts", "Cases.Unfinished", "Cases.OtherCode" }) data.Add(version, module);
            return data;
        }
    }

    [Fact]
    public void Every_supported_version_has_a_fixture()
        => Assert.Equal(Diesis.Cli.Project.LeanTool.Versions.Order(StringComparer.Ordinal), CompiledFixture.Versions);

    [Theory]
    [MemberData(nameof(Exports))]
    public void Writes_byte_for_byte_what_leanexport_writes(string version, string module)
    {
        using var fixture = new CompiledFixture(version);
        string kept = Path.Combine(fixture.Project, module.Replace('.', '-'));
        using var library = new CompiledLibrary([fixture.Compiled]);
        library.Load(module);
        int[] names = [.. File.ReadLines(kept + ".names").Select(line => library.Names.Of(line.Split('.')))];
        var text = new MemoryStream();
        CompiledExport.Write(library, names, text);
        Assert.NotEmpty(names);
        Assert.Equal(File.ReadAllText(kept + ".ndjson"), Encoding.UTF8.GetString(text.ToArray()));
    }

    [Fact]
    public void What_the_reader_has_already_is_not_written_again()
    {
        using var fixture = new CompiledFixture();
        using var library = new CompiledLibrary([fixture.Compiled]);
        library.Load("Small");
        int natural = library.Names.Of("Nat"), statement = library.Names.Of("twice_two");
        CompiledExport all = CompiledExport.Write(library, [statement], Stream.Null);
        CompiledExport rest = CompiledExport.Write(library, [statement], Stream.Null, name => name == natural);
        Assert.Equal(all.Declarations - 1, rest.Declarations);
    }
}

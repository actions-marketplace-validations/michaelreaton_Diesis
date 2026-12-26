// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Buffers.Binary;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Numerics;
using System.Text;
using Diesis.Load.Compiled;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Compiled modules are data from outside. Whatever is wrong in one, the reader either refuses it
/// with a <see cref="CompiledFileException"/> or reads the declarations that Lean wrote.
/// </summary>
/// <remarks>
/// For a module of a project the hash in Lake's record is compared as well (see
/// <see cref="ProjectCheckTests"/>). These tests leave that out, because there is no such record
/// for Lean's own library.
/// </remarks>
public sealed class CompiledDamageTests
{
    // A few in every run of the suite. Many more were run by a program beside it.
    private const int Changes = 150;

    public static TheoryData<string> Versions => [.. CompiledFixture.Versions];

    [Theory]
    [MemberData(nameof(Versions))]
    public void A_changed_byte_never_gives_a_theorem_another_statement(string version)
    {
        using var fixture = new CompiledFixture(version);
        var random = new Random(363);
        foreach (string module in new[] { "Small.Numbers", "Parts.Uses" })
        {
            Dictionary<string, string> sound = Theorems(fixture, module);
            Assert.NotEmpty(sound);
            string[] files = [.. Directory.EnumerateFiles(Path.GetDirectoryName(fixture.Olean(module))!, Path.GetFileName(fixture.Olean(module)) + "*").Order(StringComparer.Ordinal)];
            int refused = 0;
            for (int i = 0; i < Changes; i++)
            {
                string file = files[random.Next(files.Length)];
                byte[] bytes = File.ReadAllBytes(file);
                CompiledFixture.Damage(file, damaged => Change(damaged, random));
                try
                {
                    foreach ((string name, string statement) in Theorems(fixture, module))
                        Assert.Equal(sound.GetValueOrDefault(name), statement);
                }
                catch (CompiledFileException ex)
                {
                    Assert.NotEmpty(ex.Reason);
                    refused++;
                }
                File.WriteAllBytes(file, bytes);
            }
            Assert.InRange(refused, Changes / 5, Changes);
        }
    }

    // One bit, one byte, or one word that stands somewhere else in the file.
    private static void Change(byte[] bytes, Random random)
    {
        int at = random.Next(bytes.Length);
        switch (random.Next(3))
        {
            case 0: bytes[at] ^= (byte)(1 << random.Next(8)); break;
            case 1: bytes[at] = (byte)random.Next(256); break;
            default: bytes.AsSpan(random.Next(bytes.Length / 8) * 8, 8).ToArray().CopyTo(bytes.AsSpan(at / 8 * 8)); break;
        }
    }

    // Each theorem with its own line of the export and all that this line rests on, but for the numbers of the lines.
    private static Dictionary<string, string> Theorems(CompiledFixture fixture, string module)
    {
        using var library = new CompiledLibrary([fixture.Compiled]);
        CompiledModule compiled = library.Load(module);
        var theorems = new Dictionary<string, string>(StringComparer.Ordinal);
        for (int i = 0; i < compiled.ConstantCount; i++)
        {
            CompiledConstant constant = compiled.Constant(i, library.Names, out int name);
            if (constant.Safety != CompiledSafety.Safe) continue;
            CompiledExport.Write(library, [name], Stream.Null);
            if (constant.Kind == CompiledKind.Theorem) theorems[library.Names.Joined(name, '.')] = Written(library.Names, constant.Type);
        }
        return theorems;
    }

    // A term without the names and kinds of bound variables, which say nothing.
    private static string Written(CompiledNames names, CompiledValue term)
    {
        var text = new StringBuilder();
        var waiting = new Stack<CompiledValue>([term]);
        while (waiting.TryPop(out CompiledValue next))
        {
            next = CompiledTerm.Bare(next, out int kind);
            text.Append(kind).Append(' ');
            if (kind is CompiledTerm.Constant or CompiledTerm.Projection) text.Append(names.Joined(names.Of(next.Pointer(0)), '.')).Append(' ');
            if (kind == CompiledTerm.BoundVariable) text.Append(next.Pointer(0).Natural()).Append(' ');
            if (kind == CompiledTerm.Literal && next.Pointer(0).Tag == 0) text.Append(Known(next)).Append(' ');
            (int first, int count) = CompiledTerm.Subterms(kind);
            for (int i = first + count - 1; i >= first; i--) waiting.Push(next.Pointer(i));
        }
        return text.ToString();

        // Up to Lean 4.36 the hash of a term knows only the lowest 64 bits of a number in it. Of
        // these versions only Lake's record can tell that a higher bit was changed.
        static BigInteger Known(CompiledValue number)
        {
            BigInteger value = number.Pointer(0).Pointer(0).Natural();
            return number.Place.File.Format < 4 ? value & ulong.MaxValue : value;
        }
    }

    // ---- damage of each kind, with the reason that is given

    private static string ReasonFor(Action<byte[]> damage, string part = "", string module = "Parts.Uses")
    {
        using var fixture = new CompiledFixture();
        CompiledFixture.Damage(fixture.Olean(module) + part, damage);
        return Assert.Throws<CompiledFileException>(() => Theorems(fixture, module)).Reason;
    }

    [Fact]
    public void A_file_that_is_no_module_is_refused()
        => Assert.Contains("does not begin as a compiled module", ReasonFor(bytes => bytes[0] = (byte)'O'), StringComparison.Ordinal);

    [Fact]
    public void An_unknown_file_format_is_refused_by_its_number()
        => Assert.Contains("the file format 99", ReasonFor(bytes => bytes[5] = 99), StringComparison.Ordinal);

    [Fact]
    public void Unknown_flags_are_refused()
        => Assert.Contains("its flags are 7", ReasonFor(bytes => bytes[6] = 7), StringComparison.Ordinal);

    [Theory]
    [InlineData(0)]
    [InlineData(40)]
    [InlineData(100)]
    [InlineData(500)]
    public void A_file_that_was_cut_is_refused(int length)
    {
        using var fixture = new CompiledFixture();
        string path = fixture.Olean("Parts.Uses");
        File.WriteAllBytes(path, File.ReadAllBytes(path)[..length]);
        Assert.Throws<CompiledFileException>(() => Theorems(fixture, "Parts.Uses"));
    }

    [Fact]
    public void A_part_from_another_module_is_refused()
    {
        using var fixture = new CompiledFixture();
        File.Copy(fixture.Olean("Parts.Base") + ".private", fixture.Olean("Parts.Uses") + ".private", overwrite: true);
        Assert.Throws<CompiledFileException>(() => Theorems(fixture, "Parts.Uses"));
    }

    [Fact]
    public void A_module_that_imports_itself_through_another_is_refused()
    {
        // Small.Numbers imports Small.Logic, and now takes its place.
        using var fixture = new CompiledFixture();
        File.Copy(fixture.Olean("Small.Numbers"), fixture.Olean("Small.Logic"), overwrite: true);
        using var library = new CompiledLibrary([fixture.Compiled]);
        Assert.Contains("it imports Small.Logic, which imports it", Assert.Throws<CompiledFileException>(() => library.Load("Small.Logic")).Reason, StringComparison.Ordinal);
    }

    [Fact]
    public void A_name_with_a_changed_letter_is_refused()
        => Assert.Contains("has the hash of another name", ReasonFor(bytes => bytes[bytes.AsSpan().IndexOf("twice_two\0"u8)] = (byte)'T', module: "Small.Numbers"), StringComparison.Ordinal);

    [Fact]
    public void An_object_that_points_to_itself_is_refused()
        => Assert.Contains("points forward", ReasonForChange((module, bytes) =>
        {
            (CompiledFile file, long at) = (module.Entries.Place.File, module.Entries.Place.At);
            ulong address = file.BaseAddress + (ulong)at;
            // The first element of an array stands after its length and its capacity.
            BinaryPrimitives.WriteUInt64LittleEndian(bytes.AsSpan((int)at + 24), address);
        }), StringComparison.Ordinal);

    [Fact]
    public void A_list_of_names_that_does_not_fit_the_constants_is_refused()
        => Assert.Matches("it lists .* and holds .* there", ReasonForChange((module, bytes) =>
        {
            byte[] first = Address(module.ConstantName(0)), second = Address(module.ConstantName(1));
            int at = bytes.AsSpan().IndexOf((byte[])[.. first, .. second]);
            second.CopyTo(bytes, at);
            first.CopyTo(bytes, at + 8);
        }));

    private static byte[] Address(CompiledValue value)
    {
        byte[] address = new byte[8];
        BinaryPrimitives.WriteUInt64LittleEndian(address, value.Place.File.BaseAddress + (ulong)value.Place.At);
        return address;
    }

    // The reason for refusing a module of one file after a change that needs to know what is where in it.
    private static string ReasonForChange(Action<CompiledModule, byte[]> change)
    {
        using var fixture = new CompiledFixture();
        string path = fixture.Olean("Small.Numbers");
        byte[] bytes = File.ReadAllBytes(path);
        using (var library = new CompiledLibrary([fixture.Compiled])) change(library.Load("Small.Numbers"), bytes);
        File.WriteAllBytes(path, bytes);
        return Assert.Throws<CompiledFileException>(() =>
        {
            using var library = new CompiledLibrary([fixture.Compiled]);
            CompiledNotes.Of(library.Load("Small.Numbers"), library.Names);
            Theorems(fixture, "Small.Numbers");
        }).Reason;
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_file_that_changes_after_it_was_compared_is_refused(bool atItsEnd)
    {
        // What was compared with Lake's record and what goes to the kernel must be the same bytes.
        using var fixture = new CompiledFixture();
        string path = fixture.Olean("Small.Numbers");
        using CompiledFile file = CompiledFile.Open(path, new OpenFiles());
        long at = atItsEnd ? (file.Length - 8) & ~7L : 8192;
        ulong before = file.ContentHash();
        Assert.Equal(LeanHash.OfFile(path), before);
        using (var writer = new FileStream(path, FileMode.Open, FileAccess.ReadWrite, FileShare.ReadWrite))
        {
            writer.Position = at;
            int old = writer.ReadByte();
            writer.Position = at;
            writer.WriteByte((byte)(old ^ 1));
        }
        file.Word(4096); // was not changed
        Assert.Contains("it changed while it was read", Assert.Throws<CompiledFileException>(() => file.Word(at)).Reason, StringComparison.Ordinal);
        Assert.Equal(before, file.ContentHash());
    }

    [Fact]
    public void Only_some_files_are_open_and_the_others_can_still_be_read()
    {
        using var fixture = new CompiledFixture();
        string path = fixture.Olean("Small.Numbers");
        byte[] bytes = File.ReadAllBytes(path);
        var openFiles = new OpenFiles();
        var files = new List<CompiledFile>();
        for (int i = 0; i < OpenFiles.AtMost + 20; i++) files.Add(CompiledFile.Open(path, openFiles));
        for (int round = 0; round < 2; round++)
        {
            Assert.Equal(OpenFiles.AtMost, files.Count(file => file.IsOpen));
            foreach (CompiledFile file in files) Assert.Equal(bytes[(4096 * (1 + round))..][..64], file.Bytes(4096 * (1 + round), 64));
        }
        Assert.Equal(Enumerable.Range(0, files.Count), files.Select(file => file.Number));
        foreach (CompiledFile file in files) file.Dispose();
        Assert.DoesNotContain(files, file => file.IsOpen);
        Assert.Throws<ObjectDisposedException>(() => files[0].Bytes(4096 * 3, 64));
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_file_that_is_another_one_when_it_is_opened_again_is_refused(bool longer)
    {
        using var fixture = new CompiledFixture();
        string path = fixture.Olean("Small.Numbers");
        DateTime written = File.GetLastWriteTimeUtc(path);
        using CompiledFile file = CompiledFile.Open(path, new OpenFiles());
        file.Close();
        file.Word(16); // is in memory
        if (longer)
        {
            File.AppendAllText(path, "12345678");
            File.SetLastWriteTimeUtc(path, written);
        }
        else
        {
            File.SetLastWriteTimeUtc(path, written.AddSeconds(2));
        }
        Assert.Contains("it changed while it was read", Assert.Throws<CompiledFileException>(() => file.Word(4096)).Reason, StringComparison.Ordinal);
        Assert.False(file.IsOpen);
    }

    [Fact]
    public void A_module_name_cannot_lead_out_of_the_folder()
    {
        using var fixture = new CompiledFixture();
        using var library = new CompiledLibrary([fixture.Compiled]);
        Assert.Contains("is no name of a module", Assert.Throws<CompiledFileException>(() => library.Load("Small.../x")).Reason, StringComparison.Ordinal);
    }
}

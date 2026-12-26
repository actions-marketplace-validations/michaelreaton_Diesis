// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.IO.Compression;
using System.Linq;
using System.Reflection;
using System.Text;
using Diesis.Kernel;
using Diesis.Tool;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>Where the framework meets the rest of Diesis: its sessions, its tool for all versions of Lean, and its command line.</summary>
public sealed class WithDiesisTests : IDisposable
{
    private readonly string _folder = Directory.CreateTempSubdirectory("diesis-proving-").FullName;

    public void Dispose() => Directory.Delete(_folder, recursive: true);

    /// <summary>What <c>proving/docs/compiled-code.md</c> says about many attempts at one proof: the library is checked once, and then each attempt on top of it.</summary>
    [Fact]
    public void Proofs_about_compiled_code_are_questions_on_top_of_the_library_for_models()
    {
        static Stream Text(string compressed) => new GZipStream(File.OpenRead(compressed), CompressionMode.Decompress);
        string path = Path.Combine(_folder, "library.ndjson");
        using (Stream library = Text(CompiledCodeSupport.LibraryExport))
        using (FileStream file = File.Create(path)) library.CopyTo(file);
        ProofSession session = ProofSession.Open(path);
        Assert.Equal(CheckVerdict.Accepted, session.Base.Verdict);

        using Stream question = Text(CompiledCodeSupport.Fixture($"claims-{LeanProfile.Version}.ndjson.gz"));
        CheckResult answer = session.Check(question);
        Assert.True(answer.Verdict == CheckVerdict.Accepted, answer.Reason);
        Assert.True(answer.Declarations["Claims.sign_is_one_of_three"].IsProved);
        Assert.False(answer.Declarations["Claims.sign_is_seven"].IsProved); // it rests on an axiom of its own
    }

    /// <summary>The proofs about compiled code of a project lie in its repository compressed.</summary>
    [Fact]
    public void A_compressed_proof_file_says_which_Lean_wrote_it()
    {
        static string Meta(string version) => $$$$"""{"meta":{"exporter":{"name":"lean4export"},"lean":{"githash":"0","version":"{{{{version}}}}"}}}""" + "\n{\"in\":1}\n";
        string? Of(params string[] args) => LeanInUse.Of(args, _folder, _ => null);
        using (var file = new GZipStream(File.Create(Path.Combine(_folder, "proofs.ndjson.gz")), CompressionLevel.Fastest)) file.Write(Encoding.UTF8.GetBytes(Meta("4.38.0-rc1")));
        File.WriteAllText(Path.Combine(_folder, "proofs.ndjson"), Meta("4.37.1"));
        Assert.Equal("4.38.0-rc1", Of("--claims", "proofs.ndjson.gz"));
        Assert.Equal("4.37.1", Of("--claims", "proofs.ndjson", "Some.theorem"));
        File.WriteAllBytes(Path.Combine(_folder, "broken.ndjson.gz"), [0x1f, 0x8b, 1]);
        Assert.Null(Of("--claims", "broken.ndjson.gz"));
    }

    /// <summary>The folder with the proofs says which Lean they are for, wherever the command is typed.</summary>
    [Fact]
    public void A_folder_with_proofs_says_which_Lean_it_needs()
    {
        string elan = Path.Combine(_folder, "elan"), proofs = Path.Combine(_folder, "Shop.Tests", "Proofs");
        string lean = Path.Combine(elan, "toolchains", "leanprover--lean4---v4.38.0-rc1", "lib", "lean");
        Directory.CreateDirectory(lean);
        Directory.CreateDirectory(proofs);
        byte[] start = new byte[40];
        Encoding.ASCII.GetBytes("olean\u0002\u00014.38.0-rc1").CopyTo(start, 0);
        File.WriteAllBytes(Path.Combine(lean, "Init.olean"), start);
        string? Of(params string[] args) => LeanInUse.Of(args, _folder, name => name == "ELAN_HOME" ? elan : null);
        Assert.Null(Of("--prove", "Shop.Tests/Proofs"));
        File.WriteAllText(Path.Combine(proofs, "lakefile.toml"), "");
        File.WriteAllText(Path.Combine(proofs, "lean-toolchain"), "leanprover/lean4:v4.38.0-rc1\n");
        Assert.Equal("4.38.0-rc1", Of("--prove", "Shop.Tests/Proofs"));
        Assert.Equal("4.38.0-rc1", Of("--prove", proofs, "Some.theorem"));
        Assert.Null(Of("--prove", "Shop.Tests"));
    }

    /// <summary>A test project sees these types and only these. Adding one is a promise to keep it, so this list is to be changed on purpose.</summary>
    [Fact]
    public void The_public_types_are_these_and_mention_no_type_of_Diesis()
    {
        Assembly library = typeof(CodeProofs).Assembly;
        Type[] types = [.. library.GetExportedTypes().OrderBy(static t => t.Name, StringComparer.Ordinal)];
        Assert.Equal(["ClaimResult", "ClaimStatus", "CodeClaim", "CodeProofException", "CodeProofs", "Proofs"], types.Select(static t => t.Name));

        static IEnumerable<Type> Parts(Type t) => t.IsGenericType ? t.GetGenericArguments().SelectMany(Parts).Append(t) : [t];
        foreach (Type type in types)
            foreach (MemberInfo member in type.GetMembers(BindingFlags.Public | BindingFlags.Instance | BindingFlags.Static | BindingFlags.DeclaredOnly))
            {
                Type[] used = member switch
                {
                    MethodInfo m => [m.ReturnType, .. m.GetParameters().Select(static p => p.ParameterType)],
                    ConstructorInfo c => [.. c.GetParameters().Select(static p => p.ParameterType)],
                    PropertyInfo p => [p.PropertyType],
                    FieldInfo f => [f.FieldType],
                    _ => [],
                };
                foreach (Type t in used.SelectMany(Parts))
                    Assert.True(t.Assembly == library || !t.Assembly.GetName().Name!.StartsWith("diesis", StringComparison.OrdinalIgnoreCase),
                        string.Create(CultureInfo.InvariantCulture, $"{type.Name}.{member.Name} mentions {t}"));
            }
    }

    /// <summary>Whoever has the framework types the commands of Diesis as before.</summary>
    [Fact]
    public void A_command_of_Diesis_is_answered_by_Diesis()
    {
        string export = Path.Combine(_folder, "library.ndjson");
        using (var library = new GZipStream(File.OpenRead(CompiledCodeSupport.LibraryExport), CompressionMode.Decompress))
        using (FileStream file = File.Create(export)) library.CopyTo(file);
        Assert.Equal(Cli.CheckExport.ExitAccepted, Program.Main(["--check-export", export, "--second", "off"]));
        File.AppendAllText(export, "{\n");
        Assert.Equal(Cli.CheckExport.ExitRejected, Program.Main(["--check-export", export, "--second", "off"]));
        Assert.Equal(Cli.CheckExport.ExitUsage, Program.Main(["--no-such-command"]));
        Assert.Equal(Cli.CheckExport.ExitUsage, Program.Main(["--model"]));
        Assert.Equal(Cli.CheckExport.ExitNoInput, Program.Main(["--claims", Path.Combine(_folder, "no-such-file")]));
    }
}

// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.IO;
using System.Linq;
using Diesis.Cli;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>The folder with models and proofs: what the commands write into it, and what they leave as it is. No Lean is run here; scripts/first-proof.sh does that.</summary>
public sealed class ProofFolderTests : IDisposable
{
    private const string Clamp = "Diesis.Samples.Integers.Clamp", Gcd = "Diesis.Samples.Loops.Gcd";

    private readonly string _folder = Directory.CreateTempSubdirectory("diesis-folder-").FullName;

    public void Dispose() => Directory.Delete(_folder, recursive: true);

    private string At(string name) => Path.Combine(_folder, name);

    private string Text(string name) => File.ReadAllText(At(name));

    private static (int Exit, string Error) Say(Func<int> command)
    {
        var error = new StringWriter();
        int exit = ConsoleOfTest.Run(command, error, both: false);
        return (exit, error.ToString());
    }

    private (int Exit, string Error) Model(params string[] args) => Say(() => ModelCommand.Run([CompiledCodeSupport.Samples(true), .. args, "--out", _folder], static (_, run) => run()));

    private (int Exit, string Error) Prove(params string[] args) => Say(() => ProveCommand.Run([_folder, .. args], static (_, run) => run()));

    // The proofs stand alone, so that Lake builds nothing of the library but what they import.
    private static string LibraryRoots => "roots = [" + string.Join(", ", CodeModels.LibraryFiles.Select(static f => $"\"{f[..^5]}\"")) + "]\n\n[[lean_lib]]\nname = \"Proofs\"\nroots = [\"Compiled\"";

    /// <summary>A proof can be about a condition in a test, and another one about a method of the product. One assembly has to be enough for both, or they cannot be in one folder.</summary>
    [Fact]
    public void The_assembly_of_the_tests_is_enough_for_a_method_of_the_product()
    {
        string tests = Path.Combine(Path.GetDirectoryName(CompiledCodeSupport.Samples(true))!, "Diesis.Samples.OldTests.dll");
        (int exit, string error) = Say(() => ModelCommand.Run([tests, Clamp, "--out", _folder], static (_, run) => run()));
        Assert.Equal((CheckExport.ExitAccepted, ""), (exit, error));
        string byTests = Text("Compiled.lean");
        Assert.Equal(CheckExport.ExitAccepted, Model(Clamp).Exit);
        Assert.Equal(byTests, Text("Compiled.lean"));
        Assert.Equal(CheckExport.ExitRefused, Say(() => ModelCommand.Run([tests, "Diesis.Samples.Integers.NoSuchMethod", "--out", _folder], static (_, run) => run())).Exit);
    }

    [Fact]
    public void The_folder_is_a_whole_project_of_the_right_Lean()
    {
        Assert.Equal(CheckExport.ExitAccepted, Model(Clamp, "--start", "ClampProofs.lean").Exit);
        Assert.Equal($"leanprover/lean4:v{LeanProfile.Version}\n", Text("lean-toolchain"));
        Assert.Contains(LibraryRoots + ", \"ClampProofs\"]\n", Text("lakefile.toml"), StringComparison.Ordinal);
        Assert.Equal("/.lake/\n", Text(".gitignore"));
    }

    /// <summary>A version before 2.1.0 left null out. The proofs in the folder do not fit any more, and Lean only says that a type is wrong.</summary>
    [Fact]
    public void Whoever_writes_older_models_again_is_told_what_may_be_null_now()
    {
        string[] named = ["Diesis.Samples.Errand.LengthOr", "Diesis.Samples.Address.Cost", "Diesis.Samples.Errand.OfTwo", Clamp];
        Assert.Equal(CheckExport.ExitAccepted, Model(named).Exit);
        string now = Text("Compiled.lean");
        string old = now.Replace("Option (Array (BitVec 32))", "Array (BitVec 32)", StringComparison.Ordinal).Replace("Option Compiled.Diesis.Samples.Stamp", "Compiled.Diesis.Samples.Stamp", StringComparison.Ordinal);
        Assert.NotEqual(now, old);
        File.WriteAllText(At("Compiled.lean"), old);

        (int exit, string said) = Again();
        Assert.Equal(CheckExport.ExitAccepted, exit);
        Assert.Equal(now, Text("Compiled.lean"));
        Assert.Contains("\nCompiled.Diesis.Samples.Address: `Stamp` may be null now: C# writes the field with a `?`, and the model has `none` for null. What was proved is about objects without null there, "
            + "and is written with `Stamp := some x`, or with the assumption `s.Stamp = some x`, from now on.\n", said, StringComparison.Ordinal);
        Assert.Contains("\n`values` may be null now: C# writes the parameter with a `?`, and the model takes `none` for null. What was proved is about calls without null, and is written "
            + "`Compiled.Diesis.Samples.Errand.LengthOr (some values) other` from now on.\n", said, StringComparison.Ordinal);
        Assert.Contains("\n`a` and `b` may be null now: ", said, StringComparison.Ordinal);
        Assert.Contains("`Compiled.Diesis.Samples.Errand.OfTwo (some a) (some b)` from now on.\n", said, StringComparison.Ordinal);
        Assert.Equal(3, said.Split("may be null now").Length - 1);

        // The next time there is nothing new.
        Assert.DoesNotContain("may be null now", Again().Text, StringComparison.Ordinal);

        (int Exit, string Text) Again()
        {
            var text = new StringWriter();
            int done = ConsoleOfTest.Run(() => ModelCommand.Run([CompiledCodeSupport.Samples(true), "--out", _folder], static (_, run) => run()), text, both: true);
            return (done, text.ToString().ReplaceLineEndings("\n"));
        }
    }

    /// <summary>The proofs in the folder rest on them.</summary>
    [Fact]
    public void Models_for_another_method_come_to_those_that_are_there()
    {
        Model(Clamp, "--start", "ClampProofs.lean");
        string alone = Text("Compiled.lean");
        Assert.Equal(CheckExport.ExitAccepted, Model(Gcd, "--start", "GcdProofs.lean").Exit);
        string both = Text("Compiled.lean");
        Assert.Contains($"-- of {Clamp}\n-- of {Gcd}\nimport Dotnet\n", both, StringComparison.Ordinal);
        Assert.Contains($"def Compiled.{Clamp} ", both, StringComparison.Ordinal);
        Assert.Contains($"def Compiled.{Gcd} ", both, StringComparison.Ordinal);
        // One theorem for each method, so that the two files can be used together.
        Assert.DoesNotContain("Clamp_is_right", Text("GcdProofs.lean"), StringComparison.Ordinal);
        Assert.Contains(LibraryRoots + ", \"ClampProofs\", \"GcdProofs\"]\n", Text("lakefile.toml"), StringComparison.Ordinal);

        // Without a name: the same again, from the code of today.
        File.WriteAllText(At("Compiled.lean"), alone.Replace("BitVec 32", "BitVec 8", StringComparison.Ordinal));
        Assert.Equal(CheckExport.ExitAccepted, Model().Exit);
        Assert.Equal(alone, Text("Compiled.lean"));
    }

    [Fact]
    public void A_model_that_can_not_be_made_again_leaves_the_file_as_it_is()
    {
        Model(Clamp);
        string changed = Text("Compiled.lean").Replace("-- of " + Clamp, "-- of Diesis.Samples.Integers.Clump", StringComparison.Ordinal);
        File.WriteAllText(At("Compiled.lean"), changed);
        (int exit, string error) = Model(Gcd);
        Assert.Equal(CheckExport.ExitRefused, exit);
        Assert.Contains("has no Diesis.Samples.Integers.Clump.", error, StringComparison.Ordinal);
        Assert.Contains("nothing was written", error, StringComparison.Ordinal);
        Assert.Equal(changed, Text("Compiled.lean"));
    }

    [Fact]
    public void What_somebody_has_written_stays()
    {
        File.WriteAllText(At("lakefile.toml"), "name = \"mine\"\n");
        File.WriteAllText(At("lean-toolchain"), "leanprover/lean4:v4.12.0\n");
        Model(Clamp);
        Assert.Equal("name = \"mine\"\n", Text("lakefile.toml"));
        Assert.Equal("leanprover/lean4:v4.12.0\n", Text("lean-toolchain"));
        File.WriteAllText(At("ClampProofs.lean"), "");
        (int exit, string error) = Prove();
        Assert.Equal(CheckExport.ExitRefused, exit);
        Assert.Contains("diesis --lean 4.12.0 --prove", error, StringComparison.Ordinal);
    }

    [Fact]
    public void Each_step_that_is_missing_is_named_with_its_command()
    {
        (int exit, string error) = Prove();
        Assert.Equal(CheckExport.ExitRefused, exit);
        Assert.Contains("diesis --model YourProject.dll", error, StringComparison.Ordinal);
        (exit, error) = Model();
        Assert.Equal(CheckExport.ExitRefused, exit);
        Assert.Contains("has no models yet", error, StringComparison.Ordinal);
        Model(Clamp);
        (exit, error) = Prove();
        Assert.Equal(CheckExport.ExitRefused, exit);
        Assert.Contains("--start YourProofs.lean", error, StringComparison.Ordinal);
        Assert.False(File.Exists(At("proofs.ndjson.gz")));
    }

    [Theory]
    [InlineData("my-proofs.lean")]
    [InlineData("../Proofs.lean")]
    [InlineData("Proofs")]
    public void A_file_that_Lean_cannot_import_is_no_start(string name) => Assert.Equal(CheckExport.ExitUsage, Model(Clamp, "--start", name).Exit);

    /// <summary>Whoever reads that some theorems were checked has to learn which were not.</summary>
    [Fact]
    public void Prove_names_each_theorem_that_gets_no_test()
    {
        string[] lines = ["theorem Shop.share_is_right", "theorem Shop.not_yet sorryAx", "through Shop.share_is_fair Shop.share", "through Shop.both Shop.share Shop.rest", "private Shop.hidden", "other Shop.sum_comm", "other Shop.sum_zero"];
        Assert.Equal(
        [
            "Shop.share_is_fair is not counted: its statement names no model itself, only Shop.share, which leads to one in the proof files. Who reads the test would not see that, so write the name of the model in the statement.",
            "Shop.both is not counted: its statement names no model itself, only Shop.share, Shop.rest, which lead to one in the proof files. Who reads the test would not see that, so write the name of the model in the statement.",
            "Shop.hidden is not counted: it is private.",
            "Not counted, because their statements name no model: Shop.sum_comm, Shop.sum_zero.",
        ], ProveCommand.NotCounted(lines, []));
        Assert.Equal(["There is no theorem Shop.nothing whose statement names a model.", "Not counted, because its statement names no model: Shop.sum_zero."],
            ProveCommand.NotCounted(lines, ["Shop.sum_zero", "Shop.nothing", "Shop.share_is_right"]));
    }

    [Theory]
    [InlineData]
    [InlineData("")]
    [InlineData("Proofs", "--all")]
    public void Prove_takes_a_folder_and_names_of_theorems(params string[] args)
    {
        (int exit, string error) = Say(() => ProveCommand.Run(args, static (_, run) => run()));
        Assert.Equal(CheckExport.ExitUsage, exit);
        Assert.StartsWith("usage: diesis --prove ", error, StringComparison.Ordinal);
    }
}

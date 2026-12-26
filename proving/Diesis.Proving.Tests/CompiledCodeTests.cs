// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.PortableExecutable;
using System.Text;
using System.Threading;
using System.Threading.Tasks;
using Diesis.Load;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>
/// The models of compiled methods: whether each does what the method does, and whether what has no exact model is refused.
/// </summary>
public class CompiledCodeTests
{
    private const string Integers = "Diesis.Samples.Integers";
    private const string Corners = "Diesis.Samples.Corners Diesis.Samples.Overloads Diesis.Samples.Whole Diesis.Samples.Whole.Range";
    private const string Loops = "Diesis.Samples.Loops";
    private const string Wide = "Diesis.Samples.Wide";

    /// <summary>Arrays, and objects that have arrays or other objects.</summary>
    private const string Arrays = "Diesis.Samples.Arrays Diesis.Samples.Basket Diesis.Samples.Holder";

    /// <summary>Structs, objects, and methods that are given references to them.</summary>
    private const string Places = "Diesis.Samples.Money Diesis.Samples.Pair Diesis.Samples.Range Diesis.Samples.Register Diesis.Samples.Counter Diesis.Samples.Places";

    /// <summary>Lists, objects that do not change, and generic code.</summary>
    private const string Lists = "Diesis.Samples.Spot Diesis.Samples.Way Diesis.Samples.Lists Diesis.Samples.Account Diesis.Samples.Accounts";
    private const string Generics = "Diesis.Samples.Generics";

    /// <summary>Classes with a base class, whose fields and methods they use.</summary>
    private const string Derived = "Diesis.Samples.Gauge Diesis.Samples.LevelGauge Diesis.Samples.DeepGauge Diesis.Samples.TaggedGauge Diesis.Samples.Ticket Diesis.Samples.Station Diesis.Samples.Stop Diesis.Samples.Gauges Diesis.Samples.ShelvedLong Diesis.Samples.Box.Area Diesis.Samples.Shapes "
        + "Diesis.Samples.Stretched Diesis.Samples.Numbered Diesis.Samples.DerivedObject.Further Diesis.Samples.TopDrawer Diesis.Samples.Drawers";

    /// <summary>Dictionaries that a method writes into, and lists that are given arrays.</summary>
    private const string Written = "Diesis.Samples.Dictionaries Diesis.Samples.Results Diesis.Samples.Report";

    /// <summary>Methods that hand a delegate, or two places that are not one, to a method that has a model only with that.</summary>
    private const string Functions = "Diesis.Samples.Functions Diesis.Samples.Dial Diesis.Samples.Scale Diesis.Samples.Turner.TwiceItself Diesis.Samples.Apart";

    /// <summary>What .NET does to whole arrays.</summary>
    private const string ArrayMethods = "Diesis.Samples.ArrayMethods";

    /// <summary>Fields that are written once, and arrays that begin with bytes of the file.</summary>
    private const string Statics = "Diesis.Samples.StaticFields Diesis.Samples.Exact";

    /// <summary>Calculations with <c>double</c> and <c>decimal</c>.</summary>
    private const string Reals = "Diesis.Samples.Doubles Diesis.Samples.Decimals Diesis.Samples.Batch Diesis.Samples.Mean Diesis.Samples.SortedNumbers Diesis.Samples.StaticReals";

    /// <summary>Questions about the processor. Here it answers for itself, and with <c>DOTNET_EnableHWIntrinsic=0</c> .NET gives the other answer.</summary>
    private const string Processors = "Diesis.Samples.Processors";

    /// <summary>
    /// The one test that connects a model with the machine: the method runs in .NET, the kernel evaluates the model, and both have to end in the same way.
    /// </summary>
    [Theory]
    [InlineData(Integers, true, 40, 2000)]
    [InlineData(Integers, false, 40, 2000)]
    [InlineData(Corners, true, 40, 2000)]
    [InlineData(Corners, false, 40, 2000)]
    [InlineData(Wide, true, 60, 4000)]
    [InlineData(Wide, false, 60, 4000)]
    [InlineData(Loops, true, 12, 250)]
    [InlineData(Loops, false, 12, 250)]
    [InlineData(Arrays, true, 24, 1000)]
    [InlineData(Arrays, false, 24, 1000)]
    [InlineData(Places, true, 40, 2500)]
    [InlineData(Places, false, 40, 2500)]
    [InlineData(Lists, true, 24, 800)]
    [InlineData(Lists, false, 24, 800)]
    [InlineData(Generics, true, 40, 700)]
    [InlineData(Generics, false, 40, 700)]
    [InlineData(Derived, true, 40, 1000)]
    [InlineData(Derived, false, 40, 1000)]
    [InlineData(Written, true, 24, 400)]
    [InlineData(Written, false, 24, 400)]
    [InlineData(ArrayMethods, true, 24, 350)]
    [InlineData(ArrayMethods, false, 24, 350)]
    [InlineData(Statics, true, 24, 400)]
    [InlineData(Statics, false, 24, 400)]
    [InlineData(Functions, true, 24, 1000)]
    [InlineData(Functions, false, 24, 1000)]
    public void A_model_gives_what_the_compiled_method_gives(string type, bool optimized, int inputs, int atLeast)
    {
        string path = CompiledCodeSupport.Samples(optimized);
        CodeModels models = ModelsOf(path, type);
        // Both builds have one name, so each is loaded on its own.
        var context = new System.Runtime.Loader.AssemblyLoadContext("samples", isCollectible: true);
        Assembly loaded = context.LoadFromAssemblyPath(path);
        int runs = 0;
        var wrong = new List<string>();
        CompiledCodeSupport.WithExport(CompiledCodeSupport.LibraryExport, export =>
        {
            (ExportFile file, TypeChecker checker) = (export.File, export.Checker);
            KernelTerms terms = CompiledCodeSupport.WithLoopsOfAtMost(3000, file, checker);
            CompiledCodeSupport.Declare(models.Structures, terms, file, checker);
            foreach (LeanDefinition model in models.Definitions)
                checker.AddDeclaration(ConstantKind.Definition, terms.Name(model.Name), [], terms.Of(model.Type), terms.Of(model.Value));

            var random = new Random(optimized ? 1 : 2);
            foreach ((MethodModel model, string name) in models.Methods)
            {
                if (model.Method.Assembly.Path != path) continue;
                MethodBase compiled = CompiledCodeSupport.Loaded(loaded, model.Method);
                foreach (object?[] input in CompiledCodeSupport.Inputs(CompiledCodeSupport.LeavesOf(model, compiled), random, inputs))
                {
                    runs++;
                    string call = $"{model.Method.Display} on ({string.Join(", ", input)})";
                    (LeanTerm got, LeanTerm expected) = CompiledCodeSupport.Run(model, name, compiled, input, place => wrong.Add($"{call} changes {place}"));
                    if (!checker.IsDefEq(terms.Of(got), terms.Of(expected))) wrong.Add($"{call} gives {expected.Write()}");
                }
            }
        });
        context.Unload();
        Assert.True(wrong.Count == 0, $"{wrong.Count} of {runs}: {string.Join("\n", wrong.Take(5))}");
        Assert.True(runs > atLeast, $"only {runs} runs");
    }

    /// <summary>
    /// The same comparison without the kernel, which cannot calculate with <c>double</c> and <c>decimal</c>: .NET calculates on both sides, and what is compared is which
    /// calculations a model has, and in which order. All other samples are here once more with many more values.
    /// </summary>
    [Theory]
    [InlineData(Reals, true, 300, 14000)]
    [InlineData(Reals, false, 300, 14000)]
    [InlineData(Processors, true, 400, 800)]
    [InlineData(Processors, false, 400, 800)]
    [InlineData(Integers, true, 400, 15000)]
    [InlineData(Corners, true, 400, 14000)]
    [InlineData(Wide, true, 2500, 100000)]
    [InlineData(Loops, true, 60, 900)]
    [InlineData(Arrays, true, 200, 7000)]
    [InlineData(Places, true, 200, 7000)]
    [InlineData(Lists, true, 200, 7000)]
    [InlineData(Generics, true, 200, 3000)]
    [InlineData(Derived, true, 200, 5000)]
    [InlineData(Written, true, 200, 2500)]
    [InlineData(Written, false, 200, 2500)]
    [InlineData(ArrayMethods, true, 400, 4000)]
    [InlineData(ArrayMethods, false, 400, 4000)]
    [InlineData(Statics, true, 400, 6000)]
    [InlineData(Statics, false, 400, 6000)]
    [InlineData(Functions, true, 200, 7000)]
    [InlineData(Functions, false, 200, 7000)]
    public void Following_a_model_with_the_numbers_of_dotnet_gives_what_the_compiled_method_gives(string type, bool optimized, int inputs, int atLeast)
    {
        string path = CompiledCodeSupport.Samples(optimized);
        CodeModels models = ModelsOf(path, type);
        var runner = new ModelRunner(models);
        var context = new System.Runtime.Loader.AssemblyLoadContext("samples", isCollectible: true);
        Assembly loaded = context.LoadFromAssemblyPath(path);
        var random = new Random(3);
        int runs = 0;
        var wrong = new List<string>();
        foreach ((MethodModel model, _) in models.Methods)
        {
            if (model.Method.Assembly.Path != path) continue;
            MethodBase compiled = CompiledCodeSupport.Loaded(loaded, model.Method);
            foreach (object?[] input in CompiledCodeSupport.Inputs(CompiledCodeSupport.LeavesOf(model, compiled), random, inputs))
            {
                runs++;
                string call = $"{model.Method.Display} on ({string.Join(", ", input)})";
                (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, input, place => wrong.Add($"{call} changes {place}"));
                if (!runner.Agrees(model, given, result, exception, out string ends)) wrong.Add($"{call}: the model {ends}, the method {exception ?? result?.Literal.ToString(System.Globalization.CultureInfo.InvariantCulture)}");
            }
        }
        context.Unload();
        Assert.True(wrong.Count == 0, $"{wrong.Count} of {runs}: {string.Join("\n", wrong.Take(5))}");
        Assert.True(runs > atLeast, $"only {runs} runs");
    }

    /// <summary>
    /// Lean has to make of the text of a model the term with which a proof is compared. With <c>DIESIS_SAMPLE_MODELS</c> set to a path, as
    /// <c>proving/scripts/compiled-code-library.sh</c> does, this test writes the text there in place of comparing what Lean made of it.
    /// </summary>
    [Fact]
    public void Lean_reads_the_text_of_each_model_as_the_term_that_is_compared()
    {
        CodeModels models = ModelsOf(CompiledCodeSupport.Samples(true), $"{Integers} {Corners} {Wide} {Loops} Diesis.Samples.Endless {Arrays} {Places} {Lists} {Generics} {Derived} {Written} {Functions} {ArrayMethods} {Statics} {Reals} {Processors}");
        if (Environment.GetEnvironmentVariable("DIESIS_SAMPLE_MODELS") is { Length: > 0 } write)
        {
            File.WriteAllText(write, models.Write());
            return;
        }
        (ProvedCode? file, string reason) = ProofFile.Check(CompiledCodeSupport.Fixture($"samples-{LeanProfile.Version}.ndjson.gz"));
        Assert.True(file is not null, reason);
        Assert.Null(file.Differs(models.Structures, models.Definitions));
        Assert.True(models.Definitions.Count > 150);
    }

    [Theory]
    [InlineData(Integers)]
    [InlineData(Wide)]
    [InlineData(Loops)]
    [InlineData(Arrays)]
    [InlineData(Places)]
    [InlineData(Lists)]
    [InlineData(Generics)]
    [InlineData(Derived)]
    [InlineData(Written)]
    [InlineData(ArrayMethods)]
    [InlineData(Statics)]
    [InlineData(Functions)]
    [InlineData(Reals)]
    [InlineData(Processors)]
    public void A_method_has_one_model_however_the_compiler_wrote_it(string type)
        => Assert.Equal(ModelsOf(CompiledCodeSupport.Samples(true), type).Write(), ModelsOf(CompiledCodeSupport.Samples(false), type).Write());

    /// <summary>What a person or an agent begins with. Hours of work may be in the file later, so it is written once.</summary>
    [Fact]
    public void The_start_of_a_proof_has_an_open_theorem_for_each_method_that_was_named_and_is_written_once()
    {
        string folder = Directory.CreateTempSubdirectory("diesis-start-").FullName;
        try
        {
            string[] args = [CompiledCodeSupport.Samples(true), "Diesis.Samples.Integers.Clamp", "Diesis.Samples.Integers.Guarded", "Diesis.Samples.Loops.Gcd", "--out", folder, "--start", "Start.lean"];
            Assert.Equal(Diesis.Cli.CheckExport.ExitAccepted, ModelCommand.Run(args, static (_, run) => run()));
            string path = Path.Combine(folder, "Start.lean");
            string text = File.ReadAllText(path);
            Assert.StartsWith("import Compiled\nimport DotnetPatterns\nopen Dotnet\n\n/-- Say here in words what `int Diesis.Samples.Integers.Clamp(int x, int lo, int hi)` gives, for all arguments. -/\n"
                + "theorem Diesis.Samples.Integers.Clamp_is_right (x lo hi : BitVec 32) :\n    (Compiled.Diesis.Samples.Integers.Clamp x lo hi).returns fun r => sorry := by\n", text, StringComparison.Ordinal);
            Assert.Equal(3, text.Split("\ntheorem ").Length - 1);
            Assert.Contains("simp only [Compiled.Diesis.Samples.Integers.Require, Compiled.Diesis.Samples.Integers.Guarded, ", text, StringComparison.Ordinal);
            Assert.Contains("One round is Compiled.Diesis.Samples.Loops.Gcd.loop1\n", text, StringComparison.Ordinal);
            Assert.DoesNotContain("r.1, r.2", text, StringComparison.Ordinal);

            File.WriteAllText(path, "work");
            Assert.Equal(Diesis.Cli.CheckExport.ExitRefused, ModelCommand.Run(args, static (_, run) => run()));
            Assert.Equal("work", File.ReadAllText(path));
            Assert.Equal(Diesis.Cli.CheckExport.ExitUsage, ModelCommand.Run([args[0], args[1], "--start", "Start.lean"], static (_, run) => run()));
        }
        finally
        {
            Directory.Delete(folder, recursive: true);
        }
    }

    /// <summary>The test project may be for another .NET than diesis, and a method of .NET can have another body there.</summary>
    [Fact]
    public void The_code_of_net_comes_from_the_version_that_the_test_project_is_for()
    {
        string folder = Directory.CreateTempSubdirectory("diesis-dotnet-").FullName;
        try
        {
            string own = CompiledCodeSupport.Samples(true), other = Path.Combine(folder, "Diesis.Samples.dll");
            byte[] code = File.ReadAllBytes(own);
            string mine = $".NETCoreApp,Version=v{Environment.Version.ToString(2)}";
            int at = code.AsSpan().IndexOf(Encoding.ASCII.GetBytes(mine));
            Assert.True(at > 0, mine);
            Encoding.ASCII.GetBytes("12").CopyTo(code, at + mine.Length - 4);
            File.WriteAllBytes(other, code);

            Assert.Null(CodeLibrary.OtherDotnet(own, null));
            foreach (string version in (string[])["11.0.7", "12.0.2", "12.0.10", "12.0.11-rc.1", "12.1.0", "not a version"]) Directory.CreateDirectory(Path.Combine(folder, "shared", version));
            Assert.Equal(Path.Combine(folder, "shared", "12.0.10"), CodeLibrary.OtherDotnet(other, Path.Combine(folder, "shared")));

            string message = Assert.Throws<DirectoryNotFoundException>(() => ModelCommand.Run([other, "Diesis.Samples.Integers.Clamp"], static (_, run) => run())).Message;
            Assert.Contains("is for .NET 12.0, and that is not installed", message, StringComparison.Ordinal);
            string runtime = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
            Assert.Equal(Diesis.Cli.CheckExport.ExitAccepted, ModelCommand.Run([other, "Diesis.Samples.Integers.Clamp", "--framework", runtime, "--out", Path.Combine(folder, "models")], static (_, run) => run()));
        }
        finally
        {
            Directory.Delete(folder, recursive: true);
        }
    }

    /// <summary>A person reads digits in a proof, and the machine has bits.</summary>
    [Theory]
    [InlineData("0")]
    [InlineData("1.25")]
    [InlineData("-1.250")]
    [InlineData("0.0000000000000000000000000001")]
    [InlineData("-79228162514264337593543950335")]
    [InlineData("7.9228162514264337593543950335")]
    public void The_digits_of_a_decimal_in_a_model_are_the_bits_that_dotnet_has(string digits)
    {
        decimal number = decimal.Parse(digits, System.Globalization.CultureInfo.InvariantCulture);
        int[] parts = decimal.GetBits(number);
        UInt128 bits = new((ulong)(uint)parts[3] << 32 | (uint)parts[2], (ulong)(uint)parts[1] << 32 | (uint)parts[0]);
        LeanTerm written = LeanSyntax.Of(new ModelValues().Real(ModelType.Decimal, bits), []);
        CompiledCodeSupport.WithExport(CompiledCodeSupport.LibraryExport, export =>
        {
            (ExportFile file, TypeChecker checker) = (export.File, export.Checker);
            var terms = new KernelTerms(file.Exprs, file.Names);
            LeanTerm Exact(UInt128 of) => LeanTerm.Apply(LeanTerm.Const("Dotnet.Decimal.mk"), LeanTerm.Apply(LeanTerm.Const("BitVec.ofNat"), LeanSyntax.Nat(128), LeanSyntax.Nat((System.Numerics.BigInteger)of)));
            Assert.True(checker.IsDefEq(terms.Of(written), terms.Of(Exact(bits))));
            Assert.False(checker.IsDefEq(terms.Of(written), terms.Of(Exact(bits ^ 1))));
            Assert.Equal(digits + "m", new StatementText(file.Exprs, file.Names, static _ => null).Of(terms.Of(written)));
        });
    }

    /// <summary>With one name for both, a theorem about one would count for a test of the other.</summary>
    [Fact]
    public void Methods_that_differ_only_in_what_they_give_have_two_names()
    {
        string text = ModelsOf(CompiledCodeSupport.Samples(true), "Diesis.Samples.Weight").Write();
        Assert.Contains(".Weight.op_Explicit_Diesis_Samples_Weight_to_int ", text, StringComparison.Ordinal);
        Assert.Contains(".Weight.op_Explicit_Diesis_Samples_Weight_to_long ", text, StringComparison.Ordinal);
        using CodeLibrary library = CodeLibrary.Beside(CompiledCodeSupport.Samples(true));
        CodeAssembly assembly = library.Open(CompiledCodeSupport.Samples(true));
        Assert.Equal(["Diesis.Samples.Weight.op_Explicit(Diesis.Samples.Weight) to int", "Diesis.Samples.Weight.op_Explicit(Diesis.Samples.Weight) to long"],
            CodeModels.Find(assembly, "Diesis.Samples.Weight.op_Explicit").Select(static m => m.Display));
    }

    /// <summary>What does not change in a loop is handed to it, and what no round uses is not there at all.</summary>
    [Fact]
    public void A_loop_carries_what_changes_and_what_is_used()
    {
        string text = ModelsOf(CompiledCodeSupport.Samples(true), Loops + ".Dead").Write();
        Assert.Contains("def Compiled.Diesis.Samples.Loops.Dead (_n : BitVec 32) :", text, StringComparison.Ordinal);
        Assert.Contains("Loops.Dead.loop1 (x1 x2 : BitVec 32) :", text, StringComparison.Ordinal);
    }

    /// <summary>Whether a question needs several lines was found by writing it out, for every question around it again: thirty would have taken hours.</summary>
    [Fact]
    public async Task Questions_inside_each_other_are_written_at_once()
    {
        CodeModels models = ModelsOf(CompiledCodeSupport.Samples(true), Loops + ".Questions");
        string text = await Task.Run(models.Write).WaitAsync(TimeSpan.FromSeconds(30));
        Assert.Contains("32#32", text, StringComparison.Ordinal);
        // One that needs several lines begins on its own.
        Assert.DoesNotContain("then if", text, StringComparison.Ordinal);
    }

    /// <summary>The text of a model is made from forms with numbered places, and here a number has two digits.</summary>
    [Fact]
    public void A_loop_with_more_variables_than_digits_hands_on_each_of_them()
    {
        string text = ModelsOf(CompiledCodeSupport.Samples(true), Loops + ".Twelve").Write();
        System.Text.RegularExpressions.Match start = System.Text.RegularExpressions.Regex.Match(text, @"\((\d+#32, ){11}\d+#32\)");
        Assert.True(start.Success, text);
        // They all begin with another number.
        Assert.Equal(12, start.Value.Trim('(', ')').Split(", ").Distinct().Count());
        Assert.DoesNotContain("}", text, StringComparison.Ordinal);
    }

    [Fact]
    public void A_loop_inside_of_another_says_where_it_is()
        => Assert.Contains("/-- One round of loop 1.1 in `int Diesis.Samples.Loops.NestedOut(int n)` -/\ndef Compiled.Diesis.Samples.Loops.NestedOut.loop1.loop1 ",
            ModelsOf(CompiledCodeSupport.Samples(true), Loops + ".NestedOut").Write(), StringComparison.Ordinal);

    [Fact]
    public void A_method_without_an_end_has_a_model_that_says_so()
        => Assert.Contains("Dotnet.loop", ModelsOf(CompiledCodeSupport.Samples(true), "Diesis.Samples.Endless.Forever").Write(), StringComparison.Ordinal);

    [Theory]
    [InlineData("Itself", "a method that calls itself")]
    [InlineData("Short", "the type float")]
    [InlineData("Static", "a static field that can change")]
    [InlineData("OfText", "a text that is read")]
    [InlineData("Text", "the type string")]
    [InlineData("Try", "a try block")]
    [InlineData("Generic", "a generic method or type without its type arguments")]
    [InlineData("Reference", "a reference, a pointer or a type parameter")]
    [InlineData("MayBeOne", "two references that may be to one place")]
    [InlineData("MayBeInside", "two references that may be to one place")]
    [InlineData("ArraysMayBeOne", "two references that may be to one place")]
    [InlineData("MayBeOfTheClassBelow", "two references that may be to one place")]
    [InlineData("MayBeOfTheClassAbove", "two references that may be to one place")]
    [InlineData("MayBeAFieldForAll", "two references that may be to one place")]
    [InlineData("MayBeAFieldForFriends", "two references that may be to one place")]
    [InlineData("CopiesWithItsArray", "a copy of a struct that has an array or object")]
    [InlineData("ChangesTheArrayOfACopy", "a copy of a struct that has an array or object")]
    [InlineData("ChangesBesideAnArray", "a change in a struct that has an array or object")]
    [InlineData("MayBeAnElement", "two references that may be to one place")]
    [InlineData("MayBeTheField", "two references that may be to one place")]
    [InlineData("KeepsAnother", "a field for an array or object that others have")]
    [InlineData("IsShared", "a field for an array or object that others have")]
    [InlineData("IsFieldThere", "a test whether a field is null")]
    [InlineData("TwoDimensions", "a reference, a pointer or a type parameter")]
    [InlineData("Either", "a choice between places")]
    [InlineData("Alternating", "a reference that is changed")]
    [InlineData("Nothing", "a result that is null")]
    [InlineData("Overlaid", "a type with a layout of its own")]
    [InlineData("Owner", "the field Owner (the type object)")]
    [InlineData("Written", "the instruction stind.ref")]
    [InlineData("ChoiceOfPlaces", "a choice between places")]
    [InlineData("Boxed", "the type object")]
    [InlineData("Native", "the type nint")]
    [InlineData("OwnException", "an exception with a type of its own")]
    public void What_has_no_exact_model_is_refused_by_name(string method, string construct)
    {
        foreach (bool optimized in new[] { true, false })
        {
            var problem = Assert.Throws<NotModeledException>(() => ModelsOf(CompiledCodeSupport.Samples(optimized), "Diesis.Samples.Refused." + method));
            Assert.Equal(construct, problem.Construct);
            Assert.Contains(method, problem.Message, StringComparison.Ordinal);
        }
    }

    [Theory]
    [InlineData("PayOne", "a change of an object in an array")]
    [InlineData("SetOne", "a change in a list while a loop goes through it")]
    [InlineData("OneOfThem", "two references that may be to one place")]
    [InlineData("Keep", "an array or object that others have in a list or dictionary")]
    [InlineData("ReplacesARow", "a change in a list of objects that can change")]
    [InlineData("IsFirstThere", "a test whether a field is null")]
    [InlineData("WhileGoing", "a change in a list while a loop goes through it")]
    [InlineData("Twins", "two references that may be to one place")]
    [InlineData("TwinOfRows", "two references that may be to one place")]
    [InlineData("TwinOfArray", "two references that may be to one place")]
    [InlineData("Sorted", "the method System.Collections.Generic.List<int>.Sort()")]
    [InlineData("SameSpot", "a comparison of objects")]
    [InlineData("Room", "a new array of objects")]
    [InlineData("Caught", "a try block")]
    [InlineData("NoSpot", "a result that is null")]
    [InlineData("PayFirst", "a result that the caller may have already")]
    public void What_a_model_cannot_say_about_lists_is_refused_by_name(string method, string construct)
    {
        foreach (bool optimized in new[] { true, false })
            Assert.Equal(construct, Assert.Throws<NotModeledException>(() => ModelsOf(CompiledCodeSupport.Samples(optimized), "Diesis.Samples.RefusedLists." + method)).Construct);
    }

    [Theory]
    [InlineData("OfTheCaller", "an array or object that others have in a list or dictionary")]
    [InlineData("TwoKeys", "an array or object that others have in a list or dictionary")]
    [InlineData("ChangedLater", "a change in an array or object that a list or dictionary has")]
    [InlineData("ChangedNextRound", "a loop that changes which array or object a variable has")]
    [InlineData("MaybeChangedLater", "a choice between places")]
    [InlineData("ChangedByACall", "a change in an array or object that a list or dictionary has")]
    [InlineData("ChangedInAField", "a field for an array or object that others have")]
    [InlineData("Nothing", "a null in a list or dictionary")]
    [InlineData("KeyOfTheCaller", "a key that is no text written in the code")]
    [InlineData("EitherKey", "a key that is no text written in the code")]
    [InlineData("KeyOfTheRound", "a key that is no text written in the code")]
    [InlineData("KeyOfOneWay", "a key that is no text written in the code")]
    [InlineData("HalfALetter", "a key with half of a letter")]
    [InlineData("ByDouble", "a dictionary with keys of the type double")]
    [InlineData("IsThere", "the method System.Collections.Generic.Dictionary<string, int>.ContainsKey(string)")]
    [InlineData("Get", "the method System.Collections.Generic.Dictionary<string, int>.get_Item(string)")]
    [InlineData("AddOne", "the method System.Collections.Generic.Dictionary<string, int>.Add(string, int)")]
    [InlineData("All", "a call that may be of another method")]
    [InlineData("WithComparer", "a result that the caller may have already")]
    [InlineData("ChangesOneInside", "two references that may be to one place")]
    [InlineData("UsesWhatIsKept", "a result that the caller may have already")]
    [InlineData("RowChangedLater", "a change in an array or object that a list or dictionary has")]
    [InlineData("RowOfTheCaller", "an array or object that others have in a list or dictionary")]
    public void What_a_model_cannot_say_about_dictionaries_is_refused_by_name(string method, string construct)
    {
        foreach (bool optimized in new[] { true, false })
            Assert.Equal(construct, Assert.Throws<NotModeledException>(() => ModelsOf(CompiledCodeSupport.Samples(optimized), "Diesis.Samples.RefusedDictionaries." + method)).Construct);
    }

    [Theory]
    [InlineData("ToLonger", "a copy into an array of another type")]
    [InlineData("ToOtherSign", "a copy into an array of another type")]
    [InlineData("OfRows", "a new array of objects")]
    [InlineData("ByAName", "the type string")]
    [InlineData("WithLongNumbers", "the method System.Array.Copy(System.Array, System.Array, long)")]
    [InlineData("SortsIntegers", "the method System.Array.Sort<int>(int[])")]
    [InlineData("IntoTheCallers", "two references that may be to one place")]
    [InlineData("AddsRows", "an array or object that others have in a list or dictionary")]
    [InlineData("AddsSacks", "an array or object that others have in a list or dictionary")]
    public void What_a_method_of_an_array_does_that_has_no_exact_model_is_refused_by_name(string method, string construct)
    {
        foreach (bool optimized in new[] { true, false })
            Assert.Equal(construct, Assert.Throws<NotModeledException>(() => ModelsOf(CompiledCodeSupport.Samples(optimized), "Diesis.Samples.RefusedArrayMethods." + method)).Construct);
    }

    [Theory]
    [InlineData("RefusedFunctions.OfTheCaller", "a delegate")]
    [InlineData("RefusedFunctions.OutOfAField", "a static field whose value takes more than a calculation")]
    [InlineData("RefusedFunctions.KeptForLater", "a static field that can change")]
    [InlineData("RefusedFunctions.SharedByAll", "a static field that can change")]
    [InlineData("RefusedFunctions.Given", "a delegate that is given back")]
    [InlineData("RefusedFunctions.Either", "a choice between delegates")]
    [InlineData("RefusedFunctions.ChangesInTheLoop", "a loop that changes which array or object a variable has")]
    [InlineData("RefusedFunctions.WithAnArrayOfTheCaller", "a field for an array or object that others have")]
    [InlineData("RefusedFunctions.OfAStruct", "a delegate for a method of a struct or of no object")]
    [InlineData("Turner.Alternates", "two references that may be to one place")]
    [InlineData("Helpers.Into", "two references that may be to one place")]
    [InlineData("RefusedApart.OneArray", "two references that may be to one place")]
    [InlineData("RefusedApart.TwoOfTheCaller", "two references that may be to one place")]
    [InlineData("RefusedApart.AFieldAndAnArray", "two references that may be to one place")]
    [InlineData("RefusedApart.OneOfTwoFields", "two references that may be to one place")]
    [InlineData("RefusedApart.TwoFields", "two references that may be to one place")]
    [InlineData("RefusedApart.TheOldArray", "two references that may be to one place")]
    [InlineData("RefusedApart.OneVariable", "two references that may be to one place")]
    [InlineData("RefusedApart.TwoElements", "two references that may be to one place")]
    [InlineData("RefusedApart.ElementsOfANewArray", "two references that may be to one place")]
    [InlineData("RefusedApart.ANewArrayTwice", "two references that may be to one place")]
    public void A_method_that_does_not_know_its_delegate_or_whether_two_places_are_one_is_refused_by_name(string method, string construct)
    {
        foreach (bool optimized in new[] { true, false })
            Assert.Equal(construct, Assert.Throws<NotModeledException>(() => ModelsOf(CompiledCodeSupport.Samples(optimized), "Diesis.Samples." + method)).Construct);
    }

    [Theory]
    [InlineData("RefusedStatics.Writable", "a static field that can change")]
    [InlineData("RefusedStatics.Count", "a static field that can change")]
    [InlineData("RefusedStatics.OfOpen", "a static field for an array that other code can change")]
    [InlineData("RefusedStatics.OfChanged", "a static field for an array that other code can change")]
    [InlineData("RefusedStatics.Change", "a static field for an array that other code can change")]
    [InlineData("RefusedStatics.OfGiven", "a static field for an array that other code can change")]
    [InlineData("RefusedStatics.OfSorted", "a static field for an array that other code can change")]
    [InlineData("RefusedStatics.Sort", "a static field for an array that other code can change")]
    [InlineData("RefusedStatics.Keep", "a static field for an array that other code can change")]
    [InlineData("RefusedStatics.OfAList", "a static field for an array that other code can change")]
    [InlineData("RefusedStatics.Raise", "a static field for an array that other code can change")]
    [InlineData("RefusedStatics.OfElement", "a static field for an array that other code can change")]
    [InlineData("RefusedStatics.Pass", "a static field for an array that other code can change")]
    [InlineData("RefusedStatics.OfPassed", "a static field for an array that other code can change")]
    [InlineData("RefusedStatics.Rename", "a static field for an array that other code can change")]
    [InlineData("RefusedStatics.OfVariable", "a static field for an array that other code can change")]
    [InlineData("RefusedStatics.OfMoney", "a static field for an array that other code can change")]
    [InlineData("RefusedStatics.OfPlace", "a static field for an array that other code can change")]
    [InlineData("RefusedStatics.Increase", "a static field for an array that other code can change")]
    [InlineData("RefusedStatics.OfRaised", "a static field for an array that other code can change")]
    [InlineData("RefusedStatics.Keeps", "a static field for an array that other code can change")]
    [InlineData("RefusedStatics.OfTwice", "a static field for an array that other code can change")]
    [InlineData("RefusedStatics.CopyInto", "a static field for an array that other code can change")]
    [InlineData("RefusedStatics.OfTarget", "a static field for an array that other code can change")]
    [InlineData("RefusedConstructors.Thread.Of", "a static field whose value takes more than a calculation")]
    [InlineData("RefusedConstructors.Parses.Of", "a static constructor with a reference that is not known")]
    [InlineData("RefusedConstructors.Parses.OfParsed", "a static constructor with a reference that is not known")]
    [InlineData("RefusedConstructors.Divides.Of", "a static field whose value takes more than a calculation")]
    [InlineData("RefusedConstructors.Early.Of", "a static constructor with a static field that is read before it is written")]
    [InlineData("RefusedConstructors.Here.Of", "a static constructor with a static constructor with a method that calls itself")]
    [InlineData("RefusedConstructors.Asks.Of", "a static constructor with a static constructor that needs its own type")]
    [InlineData("RefusedConstructors.Shares.Of", "a static constructor with a static field for an array that other code can change")]
    [InlineData("RefusedConstructors.Capacity.Of", "a static field whose value takes more than a calculation")]
    [InlineData("RefusedConstructors.Endless.Of", "a static field whose value takes more than a calculation")]
    [InlineData("RefusedConstructors.Again.Of", "a static field whose value takes more than a calculation")]
    [InlineData("RefusedConstructors.Variable.Of", "a type with a static constructor")]
    [InlineData("RefusedConstructors.Jumps.Of", "a type with a static constructor")]
    [InlineData("RefusedConstructors.ByPlace.Of", "a type with a static constructor")]
    [InlineData("RefusedConstructors.Reads.OfGeneric", "a static field of a generic type")]
    public void A_static_field_whose_value_is_not_known_is_refused_by_name(string method, string construct)
    {
        foreach (bool optimized in new[] { true, false })
        {
            string got = Assert.Throws<NotModeledException>(() => ModelsOf(CompiledCodeSupport.Samples(optimized), "Diesis.Samples." + method)).Construct;
            Assert.True(construct == got, got);
        }
    }

    [Theory]
    [InlineData("Diesis.Samples.RefusedObject.Name", "the field _owner (the type object)")]
    [InlineData("Diesis.Samples.RefusedObject.CallsOpen", "a call that may be of another method")]
    [InlineData("Diesis.Samples.DerivedObject.Named", "the type object")]
    [InlineData("Diesis.Samples.RefusedDrawers.OfTheCaller", "a field for an array or object that others have")]
    [InlineData("Diesis.Samples.RefusedDrawers.OfAnother", "a field for an array or object that others have")]
    [InlineData("Diesis.Samples.RefusedDrawers.InTwoPlaces", "a field for an array or object that others have")]
    [InlineData("Diesis.Samples.RefusedDrawers.MayBeAnother", "a call that may be of another method")]
    [InlineData("Diesis.Samples.SharedReport.Write", "two references that may be to one place")]
    [InlineData("Diesis.Samples.ListedReport.Raise", "two references that may be to one place")]
    [InlineData("Diesis.Samples.RefusedDrawers.OneOfTwo", "two references that may be to one place")]
    [InlineData("Diesis.Samples.RefusedDrawers.MoreThanAField", "a field for an array or object that others have")]
    [InlineData("Diesis.Samples.RefusedDerived.Snapshot", "an object that can change in a variable of a class that cannot")]
    [InlineData("Diesis.Samples.RefusedDerived.Hash", "a call that may be of another method")]
    [InlineData("Diesis.Samples.RefusedDerived.BothMayChange", "two references that may be to one place")]
    [InlineData("Diesis.Samples.RefusedLockers.MayBeInside", "two references that may be to one place")]
    [InlineData("Diesis.Samples.GenericPair`1.Get", "a generic method or type without its type arguments")]
    [InlineData("Diesis.Samples.Overlaid.Get", "a type with a layout of its own")]
    public void What_no_model_speaks_of_in_an_object_is_refused_by_name(string method, string construct)
        => Assert.Equal(construct, Assert.Throws<NotModeledException>(() => ModelsOf(CompiledCodeSupport.Samples(true), method)).Construct);

    /// <summary>
    /// A model says which pairs a method writes, and not what a dictionary makes of them. So it is right for one that takes "n" and "N" for the same key, too.
    /// </summary>
    [Theory]
    [InlineData("SameKey", new object[] { 21 })]
    [InlineData("Letters", new object[] { int.MaxValue })]
    [InlineData("StopsBetween", new object[] { 9, 4 })]
    [InlineData("StopsBetween", new object[] { 9, 0 })]
    public void The_pairs_of_a_model_make_the_same_dictionary_as_the_method(string method, object[] given)
    {
        MethodInfo compiled = Assembly.LoadFrom(CompiledCodeSupport.Samples(true)).GetType("Diesis.Samples.Dictionaries", throwOnError: true)!.GetMethod(method)!;
        var pairs = new WrittenPairs<string, int>();
        string? end = Run(pairs);
        foreach (StringComparer comparer in new[] { StringComparer.Ordinal, StringComparer.OrdinalIgnoreCase })
        {
            var written = new Dictionary<string, int>(comparer) { ["n"] = -1, ["other"] = 5 };
            var made = new Dictionary<string, int>(written, comparer);
            Assert.Equal(end, Run(written));
            foreach ((string key, int value) in pairs) made[key] = value;
            Assert.Equal(made, written);
        }

        string? Run(IDictionary<string, int> into)
        {
            try
            {
                compiled.Invoke(null, [into, .. given]);
                return null;
            }
            catch (TargetInvocationException thrown)
            {
                return thrown.InnerException!.GetType().Name;
            }
        }
    }

    /// <summary>The call throws a NullReferenceException. A model that returns would be wrong, although it could show everything that the method computes.</summary>
    [Theory]
    [InlineData("ReadsTooEarly", "the use of a field that may be null")]
    [InlineData("MayReadTooEarly", "the use of a field that may be null")]
    [InlineData("ReadsPropertyTooEarly", "the use of a field that may be null")]
    [InlineData("ReadsInNextRound", "a loop that gives a field the value null")]
    public void What_is_read_through_a_field_that_is_null_is_refused_though_nobody_uses_it(string type, string construct)
    {
        foreach (bool optimized in new[] { true, false })
            Assert.Equal(construct, Assert.Throws<NotModeledException>(() => ModelsOf(CompiledCodeSupport.Samples(optimized), $"Diesis.Samples.{type}.new")).Construct);
        ModelsOf(CompiledCodeSupport.Samples(true), "Diesis.Samples.WaitsWithItsArray.new");
    }

    /// <summary>A model that leaves a field out has to say so where a reader sees it.</summary>
    [Fact]
    public void A_structure_names_the_fields_that_it_leaves_out()
        => Assert.Contains("/-- `class Diesis.Samples.Register`. Nothing is said here about: Owner (the type object) -/",
            ModelsOf(CompiledCodeSupport.Samples(true), "Diesis.Samples.Register.Close").Write(), StringComparison.Ordinal);

    [Fact]
    public void An_object_has_the_fields_of_its_base_class_first()
    {
        string text = ModelsOf(CompiledCodeSupport.Samples(true), "Diesis.Samples.LevelGauge.Both Diesis.Samples.Stop.All").Write();
        Assert.Contains("structure Compiled.Diesis.Samples.LevelGauge where\n  _reads_of_Gauge : BitVec 32\n  _last : BitVec 32\n  Length : BitVec 32\n  Results : Array (BitVec 32)\n  _reads : BitVec 32\n  Step : BitVec 16\n",
            text, StringComparison.Ordinal);
        Assert.Contains("/-- `class Diesis.Samples.Stop`. Nothing is said here about: Next (an object that can lead back here) -/", text, StringComparison.Ordinal);
    }

    [Fact]
    public void A_method_is_refused_when_one_that_it_calls_is()
    {
        var problem = Assert.Throws<NotModeledException>(() => ModelsOf(CompiledCodeSupport.Samples(true), "Diesis.Samples.Refused.Stopped"));
        Assert.Contains("Environment", problem.Message, StringComparison.Ordinal);
    }

    [Fact]
    public void A_call_that_may_run_a_static_constructor_is_refused()
        => Assert.Equal("a type with a static constructor", Assert.Throws<NotModeledException>(
            () => ModelsOf(CompiledCodeSupport.Samples(true), "Diesis.Samples.WithStaticConstructor.One")).Construct);

    /// <summary>The operation codes are short numbers without a sign. The one for -1 comes before the one for 0.</summary>
    [Theory]
    [InlineData("Dense", "4294967295#32")]
    [InlineData("MinusOne", "18446744073709551615#64")]
    [InlineData("Smallest", "2147483648#32")]
    public void A_constant_keeps_all_its_bits(string method, string literal)
        => Assert.Contains(literal, ModelsOf(CompiledCodeSupport.Samples(true), $"{Integers}.{method}").Write(), StringComparison.Ordinal);

    [Fact]
    public void A_text_has_no_place_in_a_model_and_its_name_says_nothing()
    {
        string text = ModelsOf(CompiledCodeSupport.Samples(true), Integers + ".Named").Write();
        Assert.Contains("def Compiled.Diesis.Samples.Integers.Named (value : BitVec 32) :", text, StringComparison.Ordinal);
        Assert.Contains("int Diesis.Samples.Integers.Named(int value, string name)", text, StringComparison.Ordinal);
    }

    /// <summary>A damaged file may have a model or none, but the translator has to end, and to say which method it could not read.</summary>
    [Fact]
    public void Damaged_code_is_refused_and_never_ends_in_another_error()
    {
        byte[] whole = File.ReadAllBytes(CompiledCodeSupport.Samples(true));
        (string Type, int Start, int Length)[] bodies = BodiesOf(whole);
        var random = new Random(3);
        // What is damaged is drawn here, so that it does not depend on which file is read first.
        (string Type, (int At, byte Value)[] Damage)[] rounds = [.. Enumerable.Range(0, 800).Select(round =>
        {
            (string type, int start, int length) = bodies[random.Next(bodies.Length)];
            return (type, Enumerable.Range(0, 1 + (round & 1)).Select(_ => (start + random.Next(length), (byte)random.Next(256))).ToArray());
        })];
        int refused = 0;
        Parallel.ForEach(rounds, new ParallelOptions { MaxDegreeOfParallelism = Math.Max(2, Environment.ProcessorCount) }, round =>
        {
            byte[] damaged = [.. whole];
            foreach ((int at, byte value) in round.Damage) damaged[at] = value;
            string path = Path.Combine(Path.GetTempPath(), $"diesis-{Guid.NewGuid():N}.dll");
            try
            {
                File.WriteAllBytes(path, damaged);
                using CodeLibrary library = CodeLibrary.Beside(path);
                CodeAssembly assembly = library.Open(path);
                foreach (CilMethod method in CodeModels.Find(assembly, round.Type))
                {
                    try
                    {
                        _ = new CodeModels().Add(method);
                    }
                    catch (NotModeledException problem)
                    {
                        Interlocked.Increment(ref refused);
                        Assert.False(string.IsNullOrEmpty(problem.Construct));
                    }
                }
            }
            finally
            {
                File.Delete(path);
            }
        });
        Assert.True(refused > 1000, $"only {refused} refused");
    }

    private static (string Type, int Start, int Length)[] BodiesOf(byte[] file)
    {
        using var reader = new PEReader(new MemoryStream(file));
        MetadataReader metadata = reader.GetMetadataReader();
        var bodies = new List<(string, int, int)>();
        foreach (MethodDefinitionHandle handle in metadata.MethodDefinitions)
        {
            MethodDefinition method = metadata.GetMethodDefinition(handle);
            int address = method.RelativeVirtualAddress;
            TypeDefinition type = metadata.GetTypeDefinition(method.GetDeclaringType());
            if (address == 0 || type.IsNested || metadata.GetString(type.Namespace) != "Diesis.Samples") continue;
            SectionHeader section = reader.PEHeaders.SectionHeaders[reader.PEHeaders.GetContainingSectionIndex(address)];
            bodies.Add(("Diesis.Samples." + metadata.GetString(type.Name), address - section.VirtualAddress + section.PointerToRawData, reader.GetMethodBody(address).Size));
        }
        return [.. bodies];
    }

    private static CodeModels ModelsOf(string path, string name)
    {
        using CodeLibrary library = CodeLibrary.Beside(path);
        CodeAssembly assembly = library.Open(path);
        var models = new CodeModels();
        foreach (string part in name.Split(' '))
        {
            IReadOnlyList<CilMethod> methods = CodeModels.Find(assembly, part);
            Assert.NotEmpty(methods);
            foreach (CilMethod method in methods) models.Add(method);
        }
        return models;
    }
}

// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>
/// Whatever a static constructor does beside the field that a method reads: when it fails, every use of the type fails. A model speaks only of what cannot fail, or the method is refused.
/// </summary>
public class InitializerTests
{
    /// <summary>The harmless ones. What stands beside the field in them does not fail, and is no reason to refuse the method.</summary>
    private static readonly string[] Modeled =
    [
        "AsksForAFailingType.Of", "AsksWithAs.Of", "Boxed.Of", "CastsNull.Of", "Collections.Of", "DelegateOfAGenericMethod.Of", "DelegateOfAMethodOfAFailingType.Of", "DelegateOfANewObject.Of",
        "DelegateOfAStaticMethod.Of", "DelegateOfAStruct.Of", "DelegateOfAText.Of", "DelegateOfAnExtension.Of", "DelegateOfAnExtensionOfNull.Of", "DelegatesInMethods.OfAConstantText",
        "DelegatesInMethods.OfATextInALoop", "DelegatesInMethods.OfAnObject", "DelegatesInMethods.OfWhatIsAskedFor", "DelegatesInMethods.OfWhatIsNotNull", "DelegatesInMethods.OfWhatMayBeNull",
        "DoesNothing.Of", "DoesNothing.Pure", "FailsOnlyInAField.Pure", "GivesOneArrayTwice.Of", "GivesOneArrayTwice.Other", "KeysWritten.Of", "Lambda.Of", "LambdaInAConstructor.Of",
        "LambdaThatWouldFail.Of", "NoTexts.Of", "NullComparers.Of", "NullsTogether.Is", "NullsTogether.Of", "Objects.Of", "ReadsAConstantOfAFailingType.Of", "TextAsAnObject.Is", "TextAsAnObject.Of",
        "Texts.Of", "Texts.Other", "TextsOfAnotherString.Of", "TwoLambdas.Of", "UsesOthers.OfAConstant", "UsesOthers.OfAStaticMethodBesideAFailingBase", "UsesOthers.OfAStructThatIsNotAsked",
        "UsesOthers.OfAnInterfaceThatIsFine", "UsesOthers.OfTheType", "Wraps.Of", "Wraps.Other", "WritesAHarmlessType.Pure", "WritesATypeWithoutAConstructor.Pure", "WritesTwoOwnFields.Of",
    ];

    /// <summary>Of <c>WholeConstructors</c>, those with a model.</summary>
    private static readonly string[] Whole =
    [
        "ATable.Of", "Again.Of", "AnObjectThatStays.Of", "Asks.Of", "AsksForTypes.Of", "ByPlace.Of", "CallsThroughAnInterface.Of", "CallsVirtually.Of", "Checksums.At", "Checksums.Next",
        "ComparesTexts.Of", "Doubles.At", "Doubles.Of", "Early.Of", "FilledAfterwards.At", "FilledByAMethod.At", "HandedOut.Of", "HandedOutBig.Of", "Jumps.Of", "KeysInTwoCases.Of",
        "KeysOfADictionary.Of", "LambdaWithAVariable.Of", "LeastAndMost.Of", "LeavesATry.Of", "LeavesATryInALoop.Of", "LongNumbers.At", "MakesObjects.Of", "OfAStruct.Of", "OfThoseOfTheRuntime.Of",
        "OfTwoTypeArguments.Of", "ReadTooEarly.Of", "ReadsAnother.Of", "SmallNumbers.At", "StructsInAnArray.At", "Variable.Of", "WithARoot.Of", "WrittenByPlace.Of", "WrittenByPlace.Other",
        "WrittenInALoop.Of", "WrittenTwice.Of",
    ];

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Each_thing_that_a_static_constructor_does_is_as_in_NET(bool optimized) => Compare("Initializers", Modeled, 100, optimized);

    /// <summary>A constructor with loops, objects and calls is followed as a whole. What it leaves behind has to be what .NET has, and whatever depends on more than its code has to be refused.</summary>
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void What_a_whole_static_constructor_leaves_behind_is_as_in_NET(bool optimized) => Compare("WholeConstructors", Whole, 10, optimized);

    private static void Compare(string within, string[] expected, int leastFailing, bool optimized)
    {
        string path = CompiledCodeSupport.Samples(optimized);
        var context = new System.Runtime.Loader.AssemblyLoadContext("initializers", isCollectible: true);
        Assembly loaded = context.LoadFromAssemblyPath(path);
        using CodeLibrary library = CodeLibrary.Beside(path);
        CodeAssembly samples = library.Open(path);
        var random = new Random(5);
        List<string> wrong = [], modeled = [], refused = [], failing = [];
        MetadataReader metadata = samples.Metadata;
        TypeDefinitionHandle all = metadata.TypeDefinitions.Single(t => metadata.GetString(metadata.GetTypeDefinition(t).Name) == within);
        foreach (TypeDefinitionHandle type in metadata.GetTypeDefinition(all).GetNestedTypes().Where(t => IsAsked(metadata.GetTypeDefinition(t))))
            foreach (CilMethod method in CilMethod.OfType(samples, type).Where(static m => m.IsStatic && !m.IsConstructor && m.Name != ".cctor"))
            {
                if ((metadata.GetMethodDefinition(method.Handle).Attributes & MethodAttributes.Public) != MethodAttributes.Public) continue;
                string name = $"{metadata.GetString(metadata.GetTypeDefinition(type).Name)}.{method.Name}";
                var models = new CodeModels();
                try
                {
                    models.AddWithCondition(method);
                }
                catch (NotModeledException problem)
                {
                    refused.Add($"{name}: {problem.Construct}");
                    // One that is refused has to be asked, too, or this test would say nothing about what fails.
                    if (method.Signature.ParameterTypes.Length == 0 && !method.Name.StartsWith("Never", StringComparison.Ordinal) && Fails(CompiledCodeSupport.Loaded(loaded, method))) failing.Add($"{name}: {problem.Construct}");
                    continue;
                }
                modeled.Add(name);
                MethodModel model = models.Methods.Select(static m => m.Model).Single(m => m.Method.Display == method.Display);
                MethodBase compiled = CompiledCodeSupport.Loaded(loaded, method);
                var runner = new ModelRunner(models);
                foreach (object?[] input in CompiledCodeSupport.Inputs(CompiledCodeSupport.LeavesOf(model, compiled), random, 60))
                {
                    string call = $"{name} on ({string.Join(", ", input)})";
                    (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, input, place => wrong.Add($"{call} changes {place}"));
                    if (!runner.Agrees(model, given, result, exception, out string ends)) wrong.Add($"{call}: the model {ends}, the method {exception ?? "does not"}");
                }
            }
        context.Unload();
        Assert.True(wrong.Count == 0, $"{wrong.Count} wrong: {string.Join("\n", wrong)}");
        string[] missing = [.. expected.Except(modeled).Order(StringComparer.Ordinal)], more = [.. modeled.Except(expected).Order(StringComparer.Ordinal)];
        Assert.True(missing.Length == 0 && more.Length == 0, $"no model any more: {string.Join(" ", missing)}\na model now: {string.Join(" ", more)}\n{string.Join("\n", refused.Where(r => missing.Any(m => r.StartsWith(m + ":", StringComparison.Ordinal))))}");
        Assert.True(failing.Count >= leastFailing, $"only {failing.Count} fail in .NET: {string.Join("\n", failing)}");

        // Those behind them are only used by the others.
        bool IsAsked(TypeDefinition type) => type.GetGenericParameters().Count == 0 && metadata.GetString(type.Name) is not ("DerivedOfFailing" or "IFine" or "IFailing" or "Boxes" or "Failing");

        static bool Fails(MethodBase compiled)
        {
            try
            {
                compiled.Invoke(null, null);
                return false;
            }
            catch (TargetInvocationException problem)
            {
                return problem.InnerException is TypeInitializationException;
            }
        }
    }
}

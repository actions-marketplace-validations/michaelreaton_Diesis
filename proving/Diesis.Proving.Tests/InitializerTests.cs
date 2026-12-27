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
        "DelegateOfAnExtensionOfNull.Of", "DelegateOfAnExtension.Of", "DelegateOfAText.Of", "DelegateOfANewObject.Of", "DelegateOfAStaticMethod.Of",
        "DelegateOfAGenericMethod.Of", "DelegateOfAMethodOfAFailingType.Of", "Lambda.Of", "LambdaThatWouldFail.Of", "LambdaInAConstructor.Of",
        "TwoLambdas.Of", "WritesAHarmlessType.Pure", "WritesATypeWithoutAConstructor.Pure", "WritesTwoOwnFields.Of", "AsksForAFailingType.Of",
        "ReadsAConstantOfAFailingType.Of", "UsesOthers.OfAStaticMethodBesideAFailingBase", "UsesOthers.OfAStructThatIsNotAsked", "UsesOthers.OfAConstant", "UsesOthers.OfAnInterfaceThatIsFine", "UsesOthers.OfTheType",
        "Wraps.Of", "Wraps.Other", "TextAsAnObject.Of", "TextAsAnObject.Is", "Texts.Of",
        "Texts.Other", "NoTexts.Of", "Collections.Of", "NullComparers.Of", "Objects.Of",
        "DoesNothing.Of", "DoesNothing.Pure", "FailsOnlyInAField.Pure", "DelegatesInMethods.OfWhatMayBeNull", "DelegatesInMethods.OfWhatIsNotNull",
        "DelegatesInMethods.OfWhatIsAskedFor", "DelegatesInMethods.OfAConstantText", "DelegatesInMethods.OfATextInALoop", "DelegatesInMethods.OfAnObject",
    ];

    /// <summary>Of <c>WholeConstructors</c>, those with a model.</summary>
    private static readonly string[] Whole =
    [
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
        List<string> wrong = [], modeled = [], failing = [];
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
        Assert.Equal(expected.Order(StringComparer.Ordinal), modeled.Order(StringComparer.Ordinal));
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

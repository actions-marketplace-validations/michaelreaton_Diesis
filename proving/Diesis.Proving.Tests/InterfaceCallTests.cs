// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>
/// Which method fills a place in an interface, for each way in which a type can come to have one. The model takes the method that .NET runs, or there is none.
/// </summary>
public class InterfaceCallTests
{
    /// <summary>The samples that have a model: the method that runs is certain, and a derived class cannot have another one, or the model has the condition that the objects are of no derived class.</summary>
    private const string Modeled =
        "OfImplicit OfExplicit OfExplicitAndAlike OfForTwo OfOneForTwo OfBelowBoth OfImplicitStruct OfExplicitStruct OfChangingStruct OfInherits OfHidesForAnother OfHidesAndListsAgain "
        + "OfListsAgain OfExplicitAgain OfHidesByABelow OfOverrides OfOverridesAgain OfHidesSealed OfOverridesTheNewPlaceAndLists OfOverridesTheOther OfOverridesTheOtherAndLists OfTakesAlike "
        + "OfOverridesAlike OfForInt OfForAny OfForAnyByName OfForAnyAndInt OfForAnyAndIntWithLong OfOverridesGeneric OfGivesText OfGivesTextAndObject OfGivesObjectAndText "
        + "OfGivesObjectAboveTextAsObject OfGivesObjectTwice OfTakesTextAboveObjectAsText OfReplacesTheCode OfReplacesTheCodeBelow OfMakesOne OfMakesByName OfMakesStruct OfHashForAnother "
        + "OfOwnHash OfStructHash OfStructHidesHash OfEqualAndNot OfComparedAbove OfANumber OfTwoNumbers OfComparedNumbers OfNumberAbove DirectlyOfInherits OfHidesVirtual OfAboveBetween "
        + "OfOverridesTheNewPlace OfTakesAlikeVirtual OfHidesGeneric OfListsAnotherArgument OfInheritsHash OfHidesHash DirectlyOfOverrides DirectlyOfHidesVirtual DirectlyOfSquare";

    /// <summary>
    /// The samples without a model: a type is named that can have others below it, the code stands in the interface itself, a type stands for another
    /// one (<c>in</c> and <c>out</c>), or the method is one that every object has from .NET.
    /// </summary>
    private const string Refused =
        "OfOneThatIsNotSealed OfListsWithoutAMethod OfGivesTextAsObject OfGivesObjectAboveText OfTakesObjectAboveText OfTakesTextAboveObject OfGivesTextAboveObject OfLeavesTheCode "
        + "OfLeavesTheCodeAndLooksAlike OfLeavesTheCodeStruct OfTheCodeOfMakesOne OfHashForAnotherAsObject HashForAnotherIsNotThatOfTheObject StructHashIsNotThatOfTheObject OfSquare OfCircle "
        + "OfOwnEquals OfHasGenericMethod DirectlyThroughTheInterface";

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Each_way_to_fill_a_place_in_an_interface_is_as_in_NET(bool optimized)
    {
        string path = CompiledCodeSupport.Samples(optimized);
        var context = new System.Runtime.Loader.AssemblyLoadContext("interfaces", isCollectible: true);
        Assembly loaded = context.LoadFromAssemblyPath(path);
        using CodeLibrary library = CodeLibrary.Beside(path);
        CodeAssembly samples = library.Open(path);
        var random = new Random(5);
        List<string> wrong = [], modeled = [], refused = [];
        Assert.True(samples.TryFindType("Diesis.Samples.InterfaceCalls", out System.Reflection.Metadata.TypeDefinitionHandle type));
        foreach (CilMethod method in CilMethod.OfType(samples, type).Where(m => (samples.Metadata.GetMethodDefinition(m.Handle).Attributes & MethodAttributes.Public) == MethodAttributes.Public))
        {
            var models = new CodeModels();
            try
            {
                models.AddWithCondition(method);
            }
            catch (NotModeledException problem)
            {
                Assert.True(problem.Construct.StartsWith("a call ", StringComparison.Ordinal) || problem.Construct.Contains("EqualityComparer", StringComparison.Ordinal), $"{method.Name}: {problem.Construct}");
                refused.Add(method.Name);
                continue;
            }
            modeled.Add(method.Name);
            MethodModel model = models.Methods.Select(static m => m.Model).Single(m => m.Method.Display == method.Display);
            MethodBase compiled = CompiledCodeSupport.Loaded(loaded, method);
            var runner = new ModelRunner(models);
            foreach (object?[] input in CompiledCodeSupport.Inputs(CompiledCodeSupport.LeavesOf(model, compiled), random, 100))
            {
                string call = $"{method.Name} on ({string.Join(", ", input)})";
                (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, input, place => wrong.Add($"{call} changes {place}"));
                if (!runner.Agrees(model, given, result, exception, out string ends)) wrong.Add($"{call}: the model {ends}, the method {exception ?? "does not"}");
            }
        }
        context.Unload();
        Assert.True(wrong.Count == 0, $"{wrong.Count} wrong: {string.Join("\n", wrong.DistinctBy(static w => w[..w.IndexOf(" on (", StringComparison.Ordinal)]))}");
        Assert.Equal(Modeled.Split(' ').Order(StringComparer.Ordinal), modeled.Order(StringComparer.Ordinal));
        Assert.Equal(Refused.Split(' ').Order(StringComparer.Ordinal), refused.Order(StringComparer.Ordinal));
    }
}

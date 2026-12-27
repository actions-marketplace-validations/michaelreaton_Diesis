// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>An object whose queries change its other fields on the way, or put something else into the field that they began with.</summary>
internal sealed class Restless
{
    public List<int> Listed { get; set; } = [];
    public int[] Table { get; set; } = [];
    public int Steps { get; set; }

    public int Another() => Table.Sum(x => { Table = [1, 2]; return x + Table.Length; });
    public int AnotherInTwoStages() => Table.Where(x => { Table = [1, 2]; return x > 1; }).Sum(x => x + Table.Length);
    public int[] AnotherAsArray() => Table.Select(x => { Table = [1, 2]; return x + Table.Length; }).ToArray();
    public int AnotherList() { int found = Listed.Count(x => { Listed = []; return x > 3; }); return found * 10 + Listed.Count; }
    public int StepsOfTwoStages() => Table.Select(x => { Steps++; return x + Steps; }).Where(x => { Steps += 2; return x > Steps; }).Count();
    public int StepsUntilOneIsFound() => Listed.Any(x => { Steps++; return x > 3; }) ? Steps : -Steps;
    public int StepsWhileAllFit() => Table.All(x => { Steps++; return x < 3; }) ? Steps : -Steps;
    public int SumOfSums() => Listed.Sum(x => { Steps += x; return Steps; });
}

/// <summary>A query goes on with the list or the array that it began with, and sees every other change of the object at once.</summary>
public class ChangingQueryTests
{
    public static TheoryData<string> Queries => [.. typeof(Restless).GetMethods(BindingFlags.Public | BindingFlags.Instance | BindingFlags.DeclaredOnly).Where(static m => !m.IsSpecialName).Select(static m => m.Name)];

    [Theory]
    [MemberData(nameof(Queries))]
    public void A_query_that_changes_its_object_agrees_with_dotnet(string method)
    {
        CodeModels models = CompiledCodeTests.ModelsOf(typeof(Restless).Assembly.Location, $"{typeof(Restless).FullName}.{method}");
        MethodModel model = models.Methods.Single(m => m.Model.Method.Name == method).Model;
        MethodBase compiled = typeof(Restless).GetMethod(method)!;
        var runner = new ModelRunner(models);
        var random = new Random(3);
        foreach (object?[] input in CompiledCodeSupport.Inputs(CompiledCodeSupport.LeavesOf(model, compiled), random, 150))
        {
            (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, input, static place => Assert.Fail(place));
            Assert.True(runner.Agrees(model, given, result, exception, out string ends), $"{method}({string.Join(", ", input)}): model {ends}, .NET {exception ?? result?.ToString()}");
        }
    }
}

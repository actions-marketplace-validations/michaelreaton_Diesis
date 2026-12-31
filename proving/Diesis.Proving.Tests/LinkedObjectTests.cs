// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Linq;
using System.Reflection;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>An object with another one of its own type.</summary>
internal sealed class Link(int number, Link? next, Link[]? others)
{
    public int Number { get; } = number;
    public Link? Next { get; } = next;
    public Link[]? Others { get; } = others;
}

/// <summary>Methods of objects whose type contains itself. They are read in their compiled form.</summary>
internal static class LinkedObjects
{
    public static int OwnNumber(Link link) => link.Number;
    public static bool IsAbove(Link link, int least) => link.Number > least;
    public static bool HasNext(Link link) => link.Next is not null;
    public static int CountOfOthers(Link link) => link.Others!.Length;
}

/// <summary>The other fields of a type that contains itself have a model, so its objects have to be made for the comparison with .NET too.</summary>
public class LinkedObjectTests
{
    private static readonly string Here = typeof(LinkedObjects).Assembly.Location;

    [Theory]
    [InlineData(nameof(LinkedObjects.OwnNumber))]
    [InlineData(nameof(LinkedObjects.IsAbove))]
    public void A_method_of_an_object_with_another_one_does_what_dotnet_does(string method)
    {
        CodeModels models = CompiledCodeTests.ModelsOf(Here, $"{typeof(LinkedObjects).FullName}.{method}");
        var runner = new ModelRunner(models);
        MethodModel model = models.Methods.Single(m => m.Model.Method.Name == method).Model;
        MethodBase compiled = typeof(LinkedObjects).GetMethod(method)!;
        foreach (object?[] input in CompiledCodeSupport.Inputs(CompiledCodeSupport.LeavesOf(model, compiled), new Random(3), 200))
        {
            (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, input, static place => Assert.Fail(place));
            Assert.True(runner.Agrees(model, given, result, exception, out string ends), $"({string.Join(", ", input)}): the model {ends}, the method {exception ?? "returns"}");
        }
    }

    [Theory]
    [InlineData(nameof(LinkedObjects.HasNext), "Next")]
    [InlineData(nameof(LinkedObjects.CountOfOthers), "Others")]
    public void The_field_with_the_other_one_is_refused(string method, string field)
        => Assert.Equal($"the field {field} (an object that can lead back here)", Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsOf(Here, $"{typeof(LinkedObjects).FullName}.{method}")).Construct);
}

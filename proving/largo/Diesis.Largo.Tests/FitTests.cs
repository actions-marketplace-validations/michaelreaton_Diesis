// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Diesis.Rules;
using Xunit;
using Core = Diesis.Rules.Rules;

namespace Diesis.Largo.Tests;

/// <summary>A declaration is taken over only with a walk through its type and its value that shows that both may stand there.</summary>
public sealed class FitTests
{
    /// <summary>The definition <c>D.{u} : Sort (u+1) := Sort u</c>, with these names as its level parameters, and all facts for it.</summary>
    private static bool Declare(string[] parameters, Func<Place[], (Place[] Walk, int Count, int TypeAt, int ValueAt)> change)
    {
        var core = new Core();
        var trees = new Trees(core);
        core.UsePins(trees.List([]));
        var steps = new Steps(core);
        var search = new Search(steps);
        int Name(string name) => trees.Tree(1, trees.Tree(0), trees.Text(name));

        // The values that the interpreter sees.
        int u = Name("u");
        int parameter = trees.Tree(4, u), next = trees.Tree(1, parameter), above = trees.Tree(1, next);
        int type = trees.Tree(2, next), value = trees.Tree(2, parameter);
        int constant = trees.Tree(0, Name("D"), trees.List(Array.ConvertAll(parameters, Name)), type);
        int declaration = trees.Tree(1, constant, value, trees.Tree(0));

        // The same as terms, each with its pair.
        int name = core.AddName(u);
        int parameterTerm = steps.Parameter(name), nextTerm = steps.Successor(parameterTerm), aboveTerm = steps.Successor(nextTerm);
        int typeTerm = steps.Sort(nextTerm), valueTerm = steps.Sort(parameterTerm);
        int parameterPair = core.AddPair(parameter, parameterTerm, u, 0, 0), nextPair = core.AddPair(next, nextTerm, parameterPair, 0, 0), abovePair = core.AddPair(above, aboveTerm, nextPair, 0, 0);
        int typePair = core.AddPair(type, typeTerm, nextPair, 0, 0), valuePair = core.AddPair(value, valueTerm, parameterPair, 0, 0);
        core.Keep();
        int hasType = search.Infer(typeTerm, true), valueHasType = search.Infer(valueTerm, true), same = search.Equal(core.Fact(valueHasType).Right, typeTerm);

        (Place[] walk, int count, int typeAt, int valueAt) = change([new(parameterTerm, 0, 0, 0), new(nextTerm, 0, 0, 0), new(typeTerm, 1, 0, 0), new(valueTerm, 0, 0, 0)]);
        bool adopted = core.Adopt(declaration, hasType, 0, valueHasType, same, typePair, abovePair, valuePair, walk, count, typeAt, valueAt);

        // It is stored exactly then, and nothing that says something else ever is.
        Assert.Equal(adopted, IsStored(core, declaration));
        Assert.False(IsStored(core, trees.Tree(1, constant, type, trees.Tree(0))));
        Assert.False(IsStored(core, trees.Tree(1, trees.Tree(0, Name("D"), trees.List(Array.ConvertAll(parameters, Name)), value), value, trees.Tree(0))));
        Assert.False(IsStored(core, constant) || IsStored(core, type) || IsStored(core, value) || IsStored(core, core.Environment()) || IsStored(core, ~7));
        return adopted;
    }

    private static bool IsStored(Core core, int declaration)
    {
        try
        {
            return Acceptance.Of(core, [declaration]).Declarations == 1;
        }
        catch (InvalidOperationException)
        {
            return false;
        }
    }

    [Fact]
    public void TheWalkThroughBothIsTaken() => Assert.True(Declare(["u"], walk => (walk, 4, 2, 3)));

    [Fact]
    public void OtherParametersMayBeThere() => Assert.True(Declare(["v", "u", "w"], walk => (walk, 4, 2, 3)));

    [Fact]
    public void AParameterThatIsNotDeclaredIsRefused()
    {
        Assert.False(Declare([], walk => (walk, 4, 2, 3)));
        Assert.False(Declare(["v"], walk => (walk, 4, 2, 3)));
    }

    /// <summary>With no step to look at there is nothing wrong with a walk, so it must not lead to anything.</summary>
    [Theory]
    [InlineData(-1)]
    [InlineData(int.MinValue)]
    [InlineData(0)]
    [InlineData(2)]
    [InlineData(3)]
    public void AWalkThatEndsTooEarlyIsRefused(int count)
    {
        Assert.False(Declare(["u"], walk => (walk, count, 2, 3)));
        Assert.False(Declare([], walk => (walk, count, 2, 3)));
    }

    [Theory]
    [InlineData(-1, 3)]
    [InlineData(2, -1)]
    [InlineData(3, 2)]
    [InlineData(2, 4)]
    [InlineData(1, 3)]
    public void OtherTermsAtThePlacesAreRefused(int typeAt, int valueAt) => Assert.False(Declare(["u"], walk => (walk, 4, typeAt, valueAt)));

    /// <summary>A part has to come before the term that it is a part of, and the step has to say where.</summary>
    [Theory]
    [InlineData(2)]
    [InlineData(3)]
    [InlineData(0)]
    [InlineData(-1)]
    public void APartHasToComeFirst(int first) => Assert.False(Declare(["u"], walk =>
    {
        walk[2] = new(walk[2].Term, first, 0, 0);
        return (walk, 4, 2, 3);
    }));

    [Fact]
    public void AStepWithoutATermIsRefused() => Assert.False(Declare(["u"], walk => ([.. walk, new(int.MaxValue, 0, 0, 0)], 5, 2, 3)));
}

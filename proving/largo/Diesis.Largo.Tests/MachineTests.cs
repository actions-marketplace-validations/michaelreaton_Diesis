// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Linq;
using System.Numerics;
using Xunit;

namespace Diesis.Largo.Tests;

/// <summary>Small programs, and a machine that is used in a wrong way. What the machine may say is proved, so these tests only show that it is of use and that it throws where something does not fit.</summary>
public class MachineTests
{
    // The one constant of these programs is 1, and its place is -1.
    private static readonly int[] s_one = [0, 1, 0, 0, 5, 0, 0, 0];

    // f(0) = 1, f(n) = f(n - 1) + n.
    private static readonly int[] s_sum = [6, 0, 5, 3, -1, 7, 0, 1, 0, 1, 1, 8, 1, 2, 2, 0, 3, 3];

    // f(0, m) = m, f(n, m) = f(n - 1, m * n).
    private static readonly int[] s_product = [6, 0, 5, 3, 1, 7, 0, 8, 3, 2, 1, 0, 2, 0, 2, 2, 3];

    // f(0) = f(1) = 1, f(n) = f(n - 1) + f(n - 2).
    private static readonly int[] s_twoCalls = [6, 0, 5, 3, -1, 7, 0, 6, 1, 12, 3, -1, 7, 1, 1, 0, 1, 1, 1, 0, 1, 2, 8, 1, 2, 3, 4, 3, 5];

    private static object Program(int[] code, int count, int remembered = 0) => Machines.Runner(code, [0], [count], [remembered], s_one);

    [Theory]
    [InlineData(0)]
    [InlineData(1)]
    public void AFunctionCallsItself(int remembered)
    {
        object runner = Program(s_sum, 1, remembered);
        // So many frames do not fit into the first stack.
        foreach (int n in new[] { 0, 1, 4, 300_000, 4 }) Assert.Equal(1 + (BigInteger)n * (n + 1) / 2, Machines.Run(runner, n));
    }

    [Fact]
    public void ALastCallMakesNumbersOfAnySize() =>
        Assert.Equal(Enumerable.Range(1, 100).Aggregate(BigInteger.One, (product, n) => product * n), Machines.Run(Program(s_product, 2), 100, 1));

    [Fact]
    public void AnAnswerIsRememberedOnlyIfTheProgramSaysSo()
    {
        Assert.Equal(1_346_269, Machines.Run(Program(s_twoCalls, 1), 30));
        // Without the memo this would need more than 10^40 calls.
        object runner = Program(s_twoCalls, 1, 1);
        Assert.Equal(BigInteger.Parse("573147844013817084101"), Machines.Run(runner, 100));
        Assert.Equal(101, Machines.Call(runner, "Answers"));
        Machines.Call(runner, "Tree1", 0, 0);
        Assert.Equal(BigInteger.Parse("573147844013817084101"), Machines.Run(runner, 100));
    }

    [Theory]
    [InlineData("a value that is not there", new[] { 3, 1 })]
    [InlineData("a call with too many values", new[] { 1, 0, 2, 0, 0, 3, 1 })]
    [InlineData("nothing before zero", new[] { 7, 0, 3, 1 })]
    [InlineData("no such operation", new[] { 8, 99, 1, 0, 3, 1 })]
    [InlineData("no rule", new[] { 13 })]
    [InlineData("an end of the frame before its values", new[] { 9, 0, 0, 0 })]
    public void AProgramThatDoesNotFitThrows(string what, int[] code)
    {
        Assert.NotEqual("", what);
        Assert.Throws<InvalidOperationException>(() => Machines.Run(Program(code, 1), 0));
    }

    [Fact]
    public void OnlyValuesOfTheMachineAreTaken()
    {
        Machine machine = Machine.Checked();
        int tree = machine.Tree1(3, machine.Number(5));
        Assert.Equal(tree, machine.Tree(3, [machine.Number(5)]));
        Assert.Equal((3, 1, 5), (machine.Tag(tree), machine.Branches(tree), (int)machine.GetNumber(machine.Branch(tree, 0))));
        int large = machine.Number(BigInteger.Pow(2, 100));
        Assert.Equal((true, BigInteger.Pow(2, 100)), (machine.IsNumber(large), machine.GetNumber(large)));
        foreach (int wrong in new[] { tree + 1, large + 1, ~(1 << 30), int.MinValue })
        {
            Assert.Throws<ArgumentException>(() => machine.Tree1(0, wrong));
            Assert.Throws<ArgumentException>(() => machine.Tree2(0, tree, wrong));
            Assert.Throws<ArgumentException>(() => machine.Tree(0, [tree, tree, wrong]));
            Assert.Throws<ArgumentException>(() => machine.UsePins(wrong));
        }
        Assert.Throws<ArgumentException>(() => machine.Tree1(0, int.MaxValue));
        // It has made this value itself, but it has not given it.
        var rules = new Diesis.Rules.Rules();
        Assert.Throws<ArgumentException>(() => rules.Tree1(0, rules.Branch(rules.Environment(), 0)));
        Assert.Throws<ArgumentOutOfRangeException>(() => machine.Number(-1));
    }

    [Fact]
    public void ThePinsComeFirstAndOnce()
    {
        Machine machine = Machine.Checked();
        int none = machine.Tree(0, []);
        Assert.Throws<InvalidOperationException>(() => machine.Declare(none));
        machine.UsePins(none);
        Assert.Throws<InvalidOperationException>(() => machine.UsePins(none));
    }
}

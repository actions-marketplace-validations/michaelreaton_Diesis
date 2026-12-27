// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Largo.Tests;

/// <summary>Small programs, written as the numbers that the constructor takes. What a rule may do is proved, so these tests only show that the rules are of use and that a wrong step throws.</summary>
public class MachineTests
{
    // One function: its first local plus two.
    private static readonly int[] s_addTwo = [0, 0, 11, 2, 1, 0, 8, 0, 9, 0, 9, 0, 7, 1, 16, 0];

    [Fact]
    public void AProgramIsEvaluated()
    {
        var machine = Machines.With(s_addTwo);
        int locals = machine.Listed(machine.Number(40), machine.Nothing());
        int fact = new Interpreter(machine).Evaluate(locals, machine.Function(0));
        Assert.Equal(42, machine.Value(machine.Fact(fact).Value).Number);
        Assert.Equal((locals, machine.Function(0)), (machine.Fact(fact).Locals, machine.Fact(fact).Code));
    }

    [Fact]
    public void ARuleRefusesTheFactsOfAnotherProgram()
    {
        var machine = Machines.With(s_addTwo);
        int locals = machine.Listed(machine.Number(40), machine.Nothing());
        int whole = machine.Function(0);
        int one = machine.LocalGives(locals, 0);
        Assert.Throws<InvalidOperationException>(() => machine.OperateGives(whole, one));
    }

    [Fact]
    public void NothingIsDeclaredWithoutTheCheck()
    {
        var machine = Machines.With(s_addTwo);
        int locals = machine.Listed(machine.Number(40), machine.Nothing());
        int fact = new Interpreter(machine).Evaluate(locals, machine.Function(0));
        Assert.Throws<InvalidOperationException>(() => machine.Declare(fact));
    }

    [Fact]
    public void ALongListIsEvaluatedToo()
    {
        // A list of twenty numbers, more than the rule for short lists takes.
        int[] words = new int[20 * 4 + 2 + 20 * 2 + 2];
        int next = 0;
        void Step(int kind, int number)
        {
            words[next++] = kind;
            words[next++] = number;
        }
        for (int i = 0; i < 20; i++)
        {
            Step(11, i);
            Step(1, 0);
        }
        Step(8, 0);
        for (int i = 0; i < 20; i++) Step(9, 0);
        Step(16, 0);
        var machine = Machines.With(words);
        int fact = new Interpreter(machine).Evaluate(machine.Nothing(), machine.Function(0));
        int rest = machine.Fact(fact).Value;
        for (int i = 0; i < 20; i++)
        {
            ValueNode node = machine.Value(rest);
            Assert.Equal(i, machine.Value(node.First).Number);
            rest = node.Second;
        }
        Assert.Equal(ValueKind.Nothing, machine.Value(rest).Kind);
    }
}

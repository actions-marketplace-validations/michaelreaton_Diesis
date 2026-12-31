// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;
using Core = Diesis.Rules.Rules;

namespace Diesis.Largo.Tests;

/// <summary>Rules that are used in a wrong way. That nothing wrong is accepted is proved, so these tests only show that a call which does not fit ends as one.</summary>
public class RulesTests
{
    [Fact]
    public void ThereIsNoConstantBeforeAnythingIsDeclared()
    {
        var rules = new Core();
        rules.UsePins(rules.Tree(0, []));
        Assert.Throws<InvalidOperationException>(rules.Skip);
        Assert.Throws<InvalidOperationException>(() => rules.Learn(1, 1, 1, 0));
    }

    [Fact]
    public void ThereIsNoConstantAfterTheLastOne()
    {
        Core rules = WithATheorem();
        rules.Skip();
        // The list is there, and it is empty. What stands behind it in the interpreter is no constant.
        Assert.Equal(0, rules.Tag(rules.Unread()));
        Assert.Throws<InvalidOperationException>(rules.Skip);
        rules = WithATheorem();
        rules.Skip();
        Assert.Throws<InvalidOperationException>(() => rules.Learn(rules.AddName(rules.Tree(0, [])), rules.AddNoLevels(), 1, 0));
    }

    /// <summary>Rules whose environment has one theorem, <c>∀ (p : Prop), p → p</c>.</summary>
    private static Core WithATheorem()
    {
        var rules = new Core();
        rules.UsePins(rules.Tree(0, []));
        int none = rules.Tree(0, []);
        int Variable(int number) => rules.Tree1(0, rules.Number(number));
        int proposition = rules.Tree1(2, none), arrow = rules.Tree2(6, Variable(0), Variable(1));
        int type = rules.Tree2(6, proposition, arrow), value = rules.Tree2(5, proposition, rules.Tree2(5, Variable(0), Variable(0)));
        int name = rules.Tree2(1, none, rules.Tree(0, []));
        Assert.Equal(0, rules.Declare(rules.Tree2(2, rules.Tree(0, [name, none, type]), value)));
        return rules;
    }
}

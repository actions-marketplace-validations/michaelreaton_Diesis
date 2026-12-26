// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Linq;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// An environment that goes on from a frozen one finds what that one has, wherever it is kept,
/// and adds and withdraws nothing there.
/// </summary>
public sealed class EnvironmentBranchTests
{
    // Names in the array of an environment, and one far past its end, which is kept elsewhere.
    private const int Near = 7, Free = 9, Far = 1 << 20;

    private readonly ExprArena _terms = new(new LevelArena());

    private ConstantInfo Constant(int name)
        => new(ConstantKind.Axiom, new NameId(name), [], _terms.Sort(LevelArena.Zero), null, ReducibilityKind.Regular, 0);

    private Env Base(params int[] names)
    {
        var env = new Env();
        foreach (int name in names) env.Add(Constant(name));
        env.Freeze();
        return env;
    }

    [Theory]
    [InlineData(Near)]
    [InlineData(Far)]
    public void A_constant_of_the_base_is_found_stays_and_is_not_declared_again(int name)
    {
        Env env = Base(Near, Far), branch = env.Branch();
        Assert.Same(env.Find(new NameId(name)), branch.Find(new NameId(name)));
        Assert.NotNull(branch.Find(new NameId(name)));
        Assert.Throws<InvalidOperationException>(() => branch.Add(Constant(name)));
        Assert.Throws<InvalidOperationException>(() => branch.Withdraw(new NameId(name)));
        Assert.Equal(2, branch.Constants.Count());
        Assert.Equal(2, env.Count);
    }

    [Theory]
    [InlineData(Free)]
    [InlineData(Far + 1)]
    [InlineData(5000)]
    public void A_constant_of_a_branch_is_known_to_that_branch_alone(int name)
    {
        Env env = Base(Near, Far), one = env.Branch(), other = env.Branch();
        ConstantInfo mine = Constant(name);
        one.Add(mine);
        Assert.Same(mine, one.Find(new NameId(name)));
        Assert.Equal(3, one.Count);
        Assert.Equal(3, one.Constants.Distinct().Count());
        Assert.Throws<InvalidOperationException>(() => one.Add(Constant(name)));
        foreach (Env elsewhere in (Env[])[env, other, env.Branch()])
        {
            Assert.Null(elsewhere.Find(new NameId(name)));
            Assert.Equal(2, elsewhere.Count);
        }

        one.Withdraw(new NameId(name));
        Assert.Null(one.Find(new NameId(name)));
        Assert.Equal(2, one.Count);
        ConstantInfo again = Constant(name);
        one.Add(again);
        Assert.Same(again, one.Find(new NameId(name)));
    }

    [Fact]
    public void Only_a_frozen_environment_has_branches_and_it_stays_frozen()
    {
        var env = new Env();
        Assert.Throws<InvalidOperationException>(() => env.Branch());
        env.Freeze();
        env.Thaw();
        env.Freeze();
        Env branch = env.Branch();
        Assert.Throws<InvalidOperationException>(() => env.Thaw());
        Assert.Throws<InvalidOperationException>(() => env.Add(Constant(Near)));
        branch.Freeze();
        Assert.Throws<InvalidOperationException>(() => branch.Branch());
        Assert.Throws<InvalidOperationException>(() => branch.Add(Constant(Near)));
        branch.Thaw();
        branch.Add(Constant(Near));
    }
}

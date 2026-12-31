// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using Diesis.Cli;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>A purse whose methods give it back, so that calls can be written in a row.</summary>
internal sealed class Purse
{
    public int Coins;
    public List<int> Paid = [];

    public Purse Put(int coins) { Coins += coins; return this; }
    public Purse Pay(int coins) { Coins -= coins; Paid.Add(coins); return this; }
}

/// <summary>Conditions about calls that are written in a row. They are read in their compiled form.</summary>
internal static class ProposedPurses
{
    public static bool WhatIsPutAndPaidIsGone(int coins, int more) => new Purse().Put(coins).Put(more).Pay(more).Coins == coins;

    public static bool EachPaymentIsWrittenDown(int coins) { var purse = new Purse(); purse.Put(coins).Pay(1).Pay(2); return purse.Paid.Count == 2; }

    /// <summary>Wrong for every number but zero: what a method gives back is the purse itself, and not another one with the same coins.</summary>
    public static bool TheFirstPurseStaysAsItWas(int coins)
    {
        var purse = new Purse();
        Purse next = purse.Put(1);
        next.Put(coins);
        return purse.Coins == 1;
    }
}

public class HandedBackTests
{
    [Theory]
    [InlineData(nameof(ProposedPurses.WhatIsPutAndPaidIsGone))]
    [InlineData(nameof(ProposedPurses.EachPaymentIsWrittenDown))]
    public void There_is_no_example_against_a_right_claim_about_calls_in_a_row(string name)
    {
        (int exit, string text) = ProposeTests.Propose($"{typeof(ProposedPurses).FullName}.{name}");
        Assert.Equal(CheckExport.ExitAccepted, exit);
        Assert.DoesNotContain("NO:", text, StringComparison.Ordinal);
    }

    [Fact]
    public void A_claim_that_takes_the_result_for_another_object_gets_an_example()
    {
        (int exit, string text) = ProposeTests.Propose($"{typeof(ProposedPurses).FullName}.{nameof(ProposedPurses.TheFirstPurseStaysAsItWas)}");
        Assert.Equal(CheckExport.ExitRejected, exit);
        Assert.Contains($"NO: ProposedPurses.{nameof(ProposedPurses.TheFirstPurseStaysAsItWas)}(", text, StringComparison.Ordinal);
    }
}

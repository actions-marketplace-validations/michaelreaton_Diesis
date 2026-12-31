// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using Diesis.Cli;
using Xunit;

namespace Diesis.Proving.Tests;

internal static class ProposedSearches
{
    public static void TurnedTwice(int[] values) { Array.Reverse(values); Array.Reverse(values); }
    public static void TurnedOnce(int[] values) => Array.Reverse(values);
    public static void LeftAlone(int[] values) => Array.Copy(values, values, values.Length);
    public static int[] TurnedPair(int a, int b) { int[] pair = [a, b]; Array.Reverse(pair); return pair; }
    public static int[] OtherPair(int a, int b) => [b, a];
    public static int[] SamePair(int a, int b) => [a, b];
    public static List<int> TurnedList(List<int> values) { var turned = new List<int>(values); turned.Reverse(); turned.Reverse(); return turned; }
    public static List<int> CopiedList(List<int> values) => new(values);
    public static int Found(int[] values, int x) => Array.IndexOf(values, x);
    public static int FoundByHand(int[] values, int x) { for (int i = 0; i < values.Length; i++) if (values[i] == x) return i; return -1; }
    public static int FoundFromTheEnd(int[] values, int x) => Array.LastIndexOf(values, x);
    public static bool IsIn(List<int> values, int x) => values.Contains(x);
    public static bool IsInByNumber(List<int> values, int x) => values.IndexOf(x) >= 0;
    public static void Cleared(int[] values) => Array.Clear(values, 0, values.Length);
    public static void ClearedAsAWhole(int[] values) => Array.Clear(values);
    public static void ClearedAlmost(int[] values) { if (values.Length > 0) Array.Clear(values, 0, values.Length - 1); }
}

/// <summary>What can be proved about <c>Array.IndexOf</c>, <c>Reverse</c> and <c>Clear</c>, and what cannot.</summary>
public class SearchedArrayTests
{
    [Theory]
    [InlineData("TurnedTwice", "LeftAlone", true)]
    [InlineData("TurnedOnce", "LeftAlone", false)]
    [InlineData("TurnedList", "CopiedList", true)]
    [InlineData("TurnedPair", "OtherPair", true)]
    [InlineData("TurnedPair", "SamePair", false)]
    [InlineData("Found", "FoundByHand", true)]
    [InlineData("Found", "FoundFromTheEnd", false)]
    [InlineData("IsIn", "IsInByNumber", true)]
    [InlineData("Cleared", "ClearedAsAWhole", true)]
    [InlineData("ClearedAlmost", "ClearedAsAWhole", false)]
    public void To_turn_an_array_twice_is_to_leave_it_alone_and_what_is_not_so_is_refuted(string method, string other, bool isTrue)
    {
        string type = typeof(ProposedSearches).FullName!;
        (int exit, string text) = ProposeTests.Propose($"{type}.{method}", $"{type}.{other}", "--claim", "same");
        Assert.True(exit == (isTrue ? CheckExport.ExitAccepted : CheckExport.ExitRejected), text);
    }
}

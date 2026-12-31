// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;

namespace Diesis.Samples;

/// <summary>An object whose methods give the object itself back, so that calls can be written in a row, or what is in one of its fields.</summary>
internal sealed class Jar
{
    public int Level;
    public List<int> Coins = [];
    public int[]? Notes;

    public Jar Fill(int by) { Level += by; return this; }
    public Jar Put(int coin) { Coins.Add(coin); return this; }
    public Jar PutTwice(int coin) => Put(coin).Put(coin);
    public List<int> Open() { Level++; return Coins; }
    public int[]? Unfold() { Level++; return Notes; }
}

/// <summary>Callers of methods that give back what they were given. It is one object under two names, and a write through one of them is seen through the other.</summary>
internal static class HandedBack
{
    private static int[] Checked(int[] values) { if (values.Length > 9) throw new ArgumentException("long"); return values; }
    internal static int[]? WhenFilled(int[]? values) => values is { Length: > 0 } ? values : null;

    public static int InARow(Jar jar, int by) => jar.Fill(by).PutTwice(by).Fill(2).Level + jar.Coins.Count;
    public static Jar OnAndOn(Jar jar, int by) => jar.Fill(by).Fill(by);
    public static int OverTwoCalls(Jar jar, int by) { Jar same = OnAndOn(jar, by); same.Level++; return jar.Level; }
    public static int OfANewOne(int by) => new Jar().Fill(by).Put(by).Fill(3).Level;
    public static int InALoop(Jar jar, int times) { Jar same = jar; for (int i = 0; i < (times & 7); i++) same = same.Fill(i); same.Level *= 2; return jar.Level; }
    public static int OfAField(Jar jar, int coin) { jar.Open().Add(coin); return jar.Coins.Count + jar.Level; }
    public static int WrittenThroughTheResult(int[] values) { int[] same = Checked(values); if (same.Length > 0) same[0] = 7; return values.Length > 0 ? values[0] : -1; }
    public static int WrittenThroughTheOther(int[] values) { int[] same = Checked(values); if (values.Length > 0) values[0] = 7; return same.Length > 0 ? same[0] : -1; }
    public static int AfterAnotherOne(int by) { var values = new int[2]; int[] same = Checked(values); values = new int[1]; same[1] = by; return same[1] + values.Length; }
    public static int NullOrTheSame(int[]? values) { int[]? same = WhenFilled(values); if (same is not null) same[0]++; return values is { Length: > 0 } ? values[0] : -1; }
    public static int OfAFieldThatMayBeNull(Jar jar) { int[]? same = jar.Unfold(); if (same is { Length: > 0 }) same[0] = 7; return jar.Notes is { Length: > 0 } ? jar.Notes[0] : jar.Level; }
    public static long PayFirst(Account account) { Shared(account).Pay(3); return account.Balance; }
    private static Account Shared(Account account) => account;
    public static int OfNull() => WhenFilled(null)?.Length ?? -1;
}

/// <summary>Here a build without optimization keeps the answer to a question in a variable, so that the models of both builds say the same in other words.</summary>
internal static class HandedBackLater
{
    public static int AskedLater(int[]? values) { int[]? same = HandedBack.WhenFilled(values); if (values is { Length: > 0 }) values[0] = 9; if (same is null) return -1; return same[0]; }
}

/// <summary>With two objects it matters whether they are one.</summary>
internal static class HandedBackOfTwo
{
    public static int Filled(Jar a, Jar b, int by) { a.Fill(by).Fill(1).Level++; b.Put(by).Level = 5; return a.Level + b.Level; }
    public static int IntoTheOther(Jar jar, List<int> others) { jar.Open().Add(1); others.Add(2); return jar.Coins.Count; }
}

/// <summary>Gives itself back, as its own class. The object may be of a class below it.</summary>
internal class Tin
{
    public int Level;

    public Tin Fill(int by) { Level += by; return this; }
}

internal sealed class LabelledTin : Tin
{
    public int Label;
}

/// <summary>Results that may be one of several, so that nobody can say whom a write changes.</summary>
internal static class RefusedHandedBack
{
    private static int[] Either(int[] a, int[] b, bool first) => first ? a : b;
    private static int[] OrNew(int[] values) => values.Length > 0 ? values : new int[1];
    private static Rack InOne(Rack[] racks) => racks[0];

    public static int OneOfTwo(int[] a, int[] b, bool first) { int[] one = Either(a, b, first); if (one.Length > 0) one[0] = 7; return a.Length; }
    public static int ANewOneOrThis(int[] values) { int[] one = OrNew(values); one[0] = 7; return values.Length; }
    public static int AsItsBase(LabelledTin tin) { tin.Fill(2).Level++; return tin.Level + tin.Label; }
    public static int OneInAnArray(Rack[] racks) => InOne(racks).Items.Length;
}

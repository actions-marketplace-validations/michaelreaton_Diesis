// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;

namespace Diesis.Samples;

internal class Low { public int X; public void Set(int x) => X = x; }
internal class Middle : Low { public int M; }
internal class LowOf<T> { public T X = default!; public void Set(T x) => X = x; }
internal abstract class LowAbstract { public int X; public void Set(int x) => X = x; }
internal class Unlike { public int X; }
internal sealed class High : Low { public Low Other = new(); }
internal sealed class HighProperty : Low { public Low Other { get; set; } = new(); }
internal sealed class HighPerhaps : Low { public Low? Other = new(); }
internal sealed class Leaf : Middle { public Low Other = new(); }
internal sealed class LeafOfMiddle : Middle { public Middle Other = new(); }
internal sealed class HighOfNumbers : LowOf<int> { public LowOf<int> Other = new(); }
internal sealed class HighOf<T> : LowOf<T> { public LowOf<T> Other = new(); }
internal sealed class LowPlain : LowAbstract { public int P; }
internal sealed class HighOfAbstract : LowAbstract { public LowAbstract Other = new LowPlain(); }
internal sealed class Hop { public Low Back = new(); }
internal sealed class HighFar : Low { public Hop Over = new(); }
internal struct Cased { public Low Inner; }
internal sealed class HighCased : Low { public Cased Case = new() { Inner = new() }; }
internal sealed class HighWithList : Low { public List<Low> All = [new Low()]; }
internal sealed class HighWithArray : Low { public Low[] All = [new Low()]; }
internal sealed class Holding { public High H = new(); }
internal sealed class HighUnlike : Low { public Unlike Other = new(); }
internal sealed class HighWithGeneric : Low { public HighOf<int> Other = new(); }
internal class LowWithRow { public int[] Row = [1]; }
internal sealed class HighWithRow : LowWithRow { public LowWithRow Other = new(); }

/// <summary>
/// An object can be in a field of its own when the field is for a class that its own is derived from. Each class here has one way in which that can be, and each method one way to write to an object and
/// to look at it under its other name. With two objects that are equal most of them give something else.
/// </summary>
internal static class OwnFields
{
    public static void Set(ref int x) => x = 99;
    public static int Look(Low a, Low b) { int old = b.X; b.X = 99; int seen = a.X; b.X = old; return seen; }
    public static int Look(LowOf<int> a, LowOf<int> b) { int old = b.X; b.X = 99; int seen = a.X; b.X = old; return seen; }
    public static int Look(LowAbstract a, LowAbstract b) { int old = b.X; b.X = 99; int seen = a.X; b.X = old; return seen; }
    public static int OfARow(HighWithRow d) { if (d.Row.Length == 0 || d.Other.Row.Length == 0) return -1; d.Row[0] = 99; return d.Other.Row[0]; }
    public static int OfAnotherRow(HighWithRow d) { d.Row = [99]; return d.Other.Row.Length == 0 ? -1 : d.Other.Row[0]; }
}

/// <summary>What needs no condition: the object in the field can be no other one, or was made here.</summary>
internal static class OwnFieldsApart
{
    public static int OfAnotherClass(HighUnlike d) { d.X = 99; return d.Other.X; }
    public static int OfAGenericClass(HighWithGeneric d) { d.X = 99; return d.Other.X + d.Other.Other.X; }
    public static int MadeHere(int x) { var d = new High { X = x }; d.X = 99; return d.Other.X; }
    public static int MadeHereForACall(int x) { var d = new High { X = x }; return OwnBaseField.PutBack(d); }
    public static int MadeHereForBoth(int x) { var d = new High { X = x }; d.Other.X = 3; return OwnFields.Look(d.Other, d); }
}

internal static class OwnBaseField
{
    public static int WriteItAndReadTheOther(High d) { d.X = 99; return d.Other.X; }
    public static int WriteTheOtherAndReadIt(High d) { d.Other.X = 99; return d.X; }
    public static int WriteByAMethod(High d) { d.Set(99); return d.Other.X; }
    public static int WriteByAReference(High d) { OwnFields.Set(ref d.X); return d.Other.X; }
    public static int PutBack(High d) { int old = d.X; d.X = 99; int seen = d.Other.X; d.X = old; return seen; }
    public static int PutTheOtherBack(High d) { int old = d.Other.X; d.Other.X = 99; int seen = d.X; d.Other.X = old; return seen; }
    public static int InACall(High d) => PutBack(d) + 1;
    public static int InACallWithBoth(High d) => OwnFields.Look(d.Other, d);
    public static int InACallWithBothTurned(High d) => OwnFields.Look(d, d.Other);
    public static int InARound(High d) { int sum = 0; for (int i = 0; i < 3; i++) { d.X += 5; sum += d.Other.X; } return sum; }
    public static int OnlyRead(High d) => d.X * 3 + d.Other.X;
}

internal static class OwnBaseProperty
{
    public static int WriteItAndReadTheOther(HighProperty d) { d.X = 99; return d.Other.X; }
    public static int WriteTheOtherAndReadIt(HighProperty d) { d.Other.X = 99; return d.X; }
    public static int WriteByAMethod(HighProperty d) { d.Set(99); return d.Other.X; }
    public static int WriteByAReference(HighProperty d) { OwnFields.Set(ref d.X); return d.Other.X; }
    public static int PutBack(HighProperty d) { int old = d.X; d.X = 99; int seen = d.Other.X; d.X = old; return seen; }
    public static int PutTheOtherBack(HighProperty d) { int old = d.Other.X; d.Other.X = 99; int seen = d.X; d.Other.X = old; return seen; }
    public static int InACall(HighProperty d) => PutBack(d) + 1;
    public static int InACallWithBoth(HighProperty d) => OwnFields.Look(d.Other, d);
    public static int InACallWithBothTurned(HighProperty d) => OwnFields.Look(d, d.Other);
    public static int InARound(HighProperty d) { int sum = 0; for (int i = 0; i < 3; i++) { d.X += 5; sum += d.Other.X; } return sum; }
    public static int OnlyRead(HighProperty d) => d.X * 3 + d.Other.X;
}

internal static class OwnPerhapsNull
{
    public static int WriteItAndReadTheOther(HighPerhaps d) { d.X = 99; return d.Other!.X; }
    public static int WriteTheOtherAndReadIt(HighPerhaps d) { d.Other!.X = 99; return d.X; }
    public static int WriteByAMethod(HighPerhaps d) { d.Set(99); return d.Other!.X; }
    public static int WriteByAReference(HighPerhaps d) { OwnFields.Set(ref d.X); return d.Other!.X; }
    public static int PutBack(HighPerhaps d) { int old = d.X; d.X = 99; int seen = d.Other!.X; d.X = old; return seen; }
    public static int PutTheOtherBack(HighPerhaps d) { int old = d.Other!.X; d.Other!.X = 99; int seen = d.X; d.Other!.X = old; return seen; }
    public static int InACall(HighPerhaps d) => PutBack(d) + 1;
    public static int InACallWithBoth(HighPerhaps d) => OwnFields.Look(d.Other!, d);
    public static int InACallWithBothTurned(HighPerhaps d) => OwnFields.Look(d, d.Other!);
    public static int InARound(HighPerhaps d) { int sum = 0; for (int i = 0; i < 3; i++) { d.X += 5; sum += d.Other!.X; } return sum; }
    public static int OnlyRead(HighPerhaps d) => d.X * 3 + d.Other!.X;
}

internal static class OwnThreeLevels
{
    public static int WriteItAndReadTheOther(Leaf d) { d.X = 99; return d.Other.X; }
    public static int WriteTheOtherAndReadIt(Leaf d) { d.Other.X = 99; return d.X; }
    public static int WriteByAMethod(Leaf d) { d.Set(99); return d.Other.X; }
    public static int WriteByAReference(Leaf d) { OwnFields.Set(ref d.X); return d.Other.X; }
    public static int PutBack(Leaf d) { int old = d.X; d.X = 99; int seen = d.Other.X; d.X = old; return seen; }
    public static int PutTheOtherBack(Leaf d) { int old = d.Other.X; d.Other.X = 99; int seen = d.X; d.Other.X = old; return seen; }
    public static int InACall(Leaf d) => PutBack(d) + 1;
    public static int InACallWithBoth(Leaf d) => OwnFields.Look(d.Other, d);
    public static int InACallWithBothTurned(Leaf d) => OwnFields.Look(d, d.Other);
    public static int InARound(Leaf d) { int sum = 0; for (int i = 0; i < 3; i++) { d.X += 5; sum += d.Other.X; } return sum; }
    public static int OnlyRead(Leaf d) => d.X * 3 + d.Other.X;
}

internal static class OwnFromTheMiddle
{
    public static int WriteItAndReadTheOther(LeafOfMiddle d) { d.X = 99; return d.Other.X; }
    public static int WriteTheOtherAndReadIt(LeafOfMiddle d) { d.Other.X = 99; return d.X; }
    public static int WriteByAMethod(LeafOfMiddle d) { d.Set(99); return d.Other.X; }
    public static int WriteByAReference(LeafOfMiddle d) { OwnFields.Set(ref d.X); return d.Other.X; }
    public static int PutBack(LeafOfMiddle d) { int old = d.X; d.X = 99; int seen = d.Other.X; d.X = old; return seen; }
    public static int PutTheOtherBack(LeafOfMiddle d) { int old = d.Other.X; d.Other.X = 99; int seen = d.X; d.Other.X = old; return seen; }
    public static int InACall(LeafOfMiddle d) => PutBack(d) + 1;
    public static int InACallWithBoth(LeafOfMiddle d) => OwnFields.Look(d.Other, d);
    public static int InACallWithBothTurned(LeafOfMiddle d) => OwnFields.Look(d, d.Other);
    public static int InARound(LeafOfMiddle d) { int sum = 0; for (int i = 0; i < 3; i++) { d.X += 5; sum += d.Other.X; } return sum; }
    public static int OnlyRead(LeafOfMiddle d) => d.X * 3 + d.Other.X;
}

internal static class OwnGenericBase
{
    public static int WriteItAndReadTheOther(HighOfNumbers d) { d.X = 99; return d.Other.X; }
    public static int WriteTheOtherAndReadIt(HighOfNumbers d) { d.Other.X = 99; return d.X; }
    public static int WriteByAMethod(HighOfNumbers d) { d.Set(99); return d.Other.X; }
    public static int WriteByAReference(HighOfNumbers d) { OwnFields.Set(ref d.X); return d.Other.X; }
    public static int PutBack(HighOfNumbers d) { int old = d.X; d.X = 99; int seen = d.Other.X; d.X = old; return seen; }
    public static int PutTheOtherBack(HighOfNumbers d) { int old = d.Other.X; d.Other.X = 99; int seen = d.X; d.Other.X = old; return seen; }
    public static int InACall(HighOfNumbers d) => PutBack(d) + 1;
    public static int InACallWithBoth(HighOfNumbers d) => OwnFields.Look(d.Other, d);
    public static int InACallWithBothTurned(HighOfNumbers d) => OwnFields.Look(d, d.Other);
    public static int InARound(HighOfNumbers d) { int sum = 0; for (int i = 0; i < 3; i++) { d.X += 5; sum += d.Other.X; } return sum; }
    public static int OnlyRead(HighOfNumbers d) => d.X * 3 + d.Other.X;
}

internal static class OwnGenericItself
{
    public static int WriteItAndReadTheOther(HighOf<int> d) { d.X = 99; return d.Other.X; }
    public static int WriteTheOtherAndReadIt(HighOf<int> d) { d.Other.X = 99; return d.X; }
    public static int WriteByAMethod(HighOf<int> d) { d.Set(99); return d.Other.X; }
    public static int WriteByAReference(HighOf<int> d) { OwnFields.Set(ref d.X); return d.Other.X; }
    public static int PutBack(HighOf<int> d) { int old = d.X; d.X = 99; int seen = d.Other.X; d.X = old; return seen; }
    public static int PutTheOtherBack(HighOf<int> d) { int old = d.Other.X; d.Other.X = 99; int seen = d.X; d.Other.X = old; return seen; }
    public static int InACall(HighOf<int> d) => PutBack(d) + 1;
    public static int InACallWithBoth(HighOf<int> d) => OwnFields.Look(d.Other, d);
    public static int InACallWithBothTurned(HighOf<int> d) => OwnFields.Look(d, d.Other);
    public static int InARound(HighOf<int> d) { int sum = 0; for (int i = 0; i < 3; i++) { d.X += 5; sum += d.Other.X; } return sum; }
    public static int OnlyRead(HighOf<int> d) => d.X * 3 + d.Other.X;
}

internal static class OwnAbstractBase
{
    public static int WriteItAndReadTheOther(HighOfAbstract d) { d.X = 99; return d.Other.X; }
    public static int WriteTheOtherAndReadIt(HighOfAbstract d) { d.Other.X = 99; return d.X; }
    public static int WriteByAMethod(HighOfAbstract d) { d.Set(99); return d.Other.X; }
    public static int WriteByAReference(HighOfAbstract d) { OwnFields.Set(ref d.X); return d.Other.X; }
    public static int PutBack(HighOfAbstract d) { int old = d.X; d.X = 99; int seen = d.Other.X; d.X = old; return seen; }
    public static int PutTheOtherBack(HighOfAbstract d) { int old = d.Other.X; d.Other.X = 99; int seen = d.X; d.Other.X = old; return seen; }
    public static int InACall(HighOfAbstract d) => PutBack(d) + 1;
    public static int InACallWithBoth(HighOfAbstract d) => OwnFields.Look(d.Other, d);
    public static int InACallWithBothTurned(HighOfAbstract d) => OwnFields.Look(d, d.Other);
    public static int InARound(HighOfAbstract d) { int sum = 0; for (int i = 0; i < 3; i++) { d.X += 5; sum += d.Other.X; } return sum; }
    public static int OnlyRead(HighOfAbstract d) => d.X * 3 + d.Other.X;
}

internal static class OwnTwoSteps
{
    public static int WriteItAndReadTheOther(HighFar d) { d.X = 99; return d.Over.Back.X; }
    public static int WriteTheOtherAndReadIt(HighFar d) { d.Over.Back.X = 99; return d.X; }
    public static int WriteByAMethod(HighFar d) { d.Set(99); return d.Over.Back.X; }
    public static int WriteByAReference(HighFar d) { OwnFields.Set(ref d.X); return d.Over.Back.X; }
    public static int PutBack(HighFar d) { int old = d.X; d.X = 99; int seen = d.Over.Back.X; d.X = old; return seen; }
    public static int PutTheOtherBack(HighFar d) { int old = d.Over.Back.X; d.Over.Back.X = 99; int seen = d.X; d.Over.Back.X = old; return seen; }
    public static int InACall(HighFar d) => PutBack(d) + 1;
    public static int InACallWithBoth(HighFar d) => OwnFields.Look(d.Over.Back, d);
    public static int InACallWithBothTurned(HighFar d) => OwnFields.Look(d, d.Over.Back);
    public static int InARound(HighFar d) { int sum = 0; for (int i = 0; i < 3; i++) { d.X += 5; sum += d.Over.Back.X; } return sum; }
    public static int OnlyRead(HighFar d) => d.X * 3 + d.Over.Back.X;
}

internal static class OwnThroughAStruct
{
    public static int WriteItAndReadTheOther(HighCased d) { d.X = 99; return d.Case.Inner.X; }
    public static int WriteTheOtherAndReadIt(HighCased d) { d.Case.Inner.X = 99; return d.X; }
    public static int WriteByAMethod(HighCased d) { d.Set(99); return d.Case.Inner.X; }
    public static int WriteByAReference(HighCased d) { OwnFields.Set(ref d.X); return d.Case.Inner.X; }
    public static int PutBack(HighCased d) { int old = d.X; d.X = 99; int seen = d.Case.Inner.X; d.X = old; return seen; }
    public static int PutTheOtherBack(HighCased d) { int old = d.Case.Inner.X; d.Case.Inner.X = 99; int seen = d.X; d.Case.Inner.X = old; return seen; }
    public static int InACall(HighCased d) => PutBack(d) + 1;
    public static int InACallWithBoth(HighCased d) => OwnFields.Look(d.Case.Inner, d);
    public static int InACallWithBothTurned(HighCased d) => OwnFields.Look(d, d.Case.Inner);
    public static int InARound(HighCased d) { int sum = 0; for (int i = 0; i < 3; i++) { d.X += 5; sum += d.Case.Inner.X; } return sum; }
    public static int OnlyRead(HighCased d) => d.X * 3 + d.Case.Inner.X;
}

internal static class OwnInAList
{
    public static int WriteItAndReadTheOther(HighWithList d) { d.X = 99; return d.All[0].X; }
    public static int WriteTheOtherAndReadIt(HighWithList d) { d.All[0].X = 99; return d.X; }
    public static int WriteByAMethod(HighWithList d) { d.Set(99); return d.All[0].X; }
    public static int WriteByAReference(HighWithList d) { OwnFields.Set(ref d.X); return d.All[0].X; }
    public static int PutBack(HighWithList d) { int old = d.X; d.X = 99; int seen = d.All[0].X; d.X = old; return seen; }
    public static int PutTheOtherBack(HighWithList d) { int old = d.All[0].X; d.All[0].X = 99; int seen = d.X; d.All[0].X = old; return seen; }
    public static int InACall(HighWithList d) => PutBack(d) + 1;
    public static int InACallWithBoth(HighWithList d) => OwnFields.Look(d.All[0], d);
    public static int InACallWithBothTurned(HighWithList d) => OwnFields.Look(d, d.All[0]);
    public static int InARound(HighWithList d) { int sum = 0; for (int i = 0; i < 3; i++) { d.X += 5; sum += d.All[0].X; } return sum; }
    public static int OnlyRead(HighWithList d) => d.X * 3 + d.All[0].X;
}

internal static class OwnInAnArray
{
    public static int WriteItAndReadTheOther(HighWithArray d) { d.X = 99; return d.All[0].X; }
    public static int WriteTheOtherAndReadIt(HighWithArray d) { d.All[0].X = 99; return d.X; }
    public static int WriteByAMethod(HighWithArray d) { d.Set(99); return d.All[0].X; }
    public static int WriteByAReference(HighWithArray d) { OwnFields.Set(ref d.X); return d.All[0].X; }
    public static int PutBack(HighWithArray d) { int old = d.X; d.X = 99; int seen = d.All[0].X; d.X = old; return seen; }
    public static int PutTheOtherBack(HighWithArray d) { int old = d.All[0].X; d.All[0].X = 99; int seen = d.X; d.All[0].X = old; return seen; }
    public static int InACall(HighWithArray d) => PutBack(d) + 1;
    public static int InACallWithBoth(HighWithArray d) => OwnFields.Look(d.All[0], d);
    public static int InACallWithBothTurned(HighWithArray d) => OwnFields.Look(d, d.All[0]);
    public static int InARound(HighWithArray d) { int sum = 0; for (int i = 0; i < 3; i++) { d.X += 5; sum += d.All[0].X; } return sum; }
    public static int OnlyRead(HighWithArray d) => d.X * 3 + d.All[0].X;
}

internal static class OwnOneFieldFurther
{
    public static int WriteItAndReadTheOther(Holding d) { d.H.X = 99; return d.H.Other.X; }
    public static int WriteTheOtherAndReadIt(Holding d) { d.H.Other.X = 99; return d.H.X; }
    public static int WriteByAMethod(Holding d) { d.H.Set(99); return d.H.Other.X; }
    public static int WriteByAReference(Holding d) { OwnFields.Set(ref d.H.X); return d.H.Other.X; }
    public static int PutBack(Holding d) { int old = d.H.X; d.H.X = 99; int seen = d.H.Other.X; d.H.X = old; return seen; }
    public static int PutTheOtherBack(Holding d) { int old = d.H.Other.X; d.H.Other.X = 99; int seen = d.H.X; d.H.Other.X = old; return seen; }
    public static int InACall(Holding d) => PutBack(d) + 1;
    public static int InACallWithBoth(Holding d) => OwnFields.Look(d.H.Other, d.H);
    public static int InACallWithBothTurned(Holding d) => OwnFields.Look(d.H, d.H.Other);
    public static int InARound(Holding d) { int sum = 0; for (int i = 0; i < 3; i++) { d.H.X += 5; sum += d.H.Other.X; } return sum; }
    public static int OnlyRead(Holding d) => d.H.X * 3 + d.H.Other.X;
}

internal sealed class Item { public int X; }
internal sealed class ItemHolder { public Item Inner = new(); }
internal sealed class ItemWindow { public IReadOnlyList<Item> Parts = []; }
internal sealed class ItemShelf { public List<Item> Parts; public ItemShelf() => Parts = []; public ItemShelf(List<Item> from) => Parts = new List<Item>(from); }

/// <summary>Methods that write to an object and put back what was there, and look at another one in between. Nothing is written in the end.</summary>
internal static class Looks
{
    public static int At(Item a, Item b) { int old = b.X; b.X = 99; int seen = a.X; b.X = old; return seen; }
    public static int AtANumber(ref int a, Item b) { int old = b.X; b.X = 99; int seen = a; b.X = old; return seen; }
    public static int InACall(Item a, Item b) => At(a, b) + 1;
    public static int InARound(Item a, Item b) { int sum = 0; for (int i = 0; i < 3; i++) { b.X ^= 64; sum += a.X; b.X ^= 64; } return sum; }
    public static List<Item> CopyOf(List<Item> from) => new(from);
    public static Item FirstOfACopy(List<Item> from) => new List<Item>(from)[0];
    public static Item FirstOfAnArray(List<Item> from) => from.ToArray()[0];
    public static ItemHolder FirstHolder(List<ItemHolder> from) => new List<ItemHolder>(from)[0];
    public static Item FirstInside(List<ItemHolder> from) => new List<ItemHolder>(from)[0].Inner;
}

internal static class SharedAList
{
    public static int TheOneAndTheOther(int x) { var b = new Item { X = x }; var h = new List<Item> { b }; return Looks.At(h[0], b); }
    public static int TheOtherAndTheOne(int x) { var b = new Item { X = x }; var h = new List<Item> { b }; return Looks.At(b, h[0]); }
    public static int ANumberInTheOne(int x) { var b = new Item { X = x }; var h = new List<Item> { b }; return Looks.AtANumber(ref h[0].X, b); }
    public static int ANumberInTheOther(int x) { var b = new Item { X = x }; var h = new List<Item> { b }; return Looks.AtANumber(ref b.X, h[0]); }
    public static int OverACall(int x) { var b = new Item { X = x }; var h = new List<Item> { b }; return Looks.InACall(h[0], b); }
    public static int InARound(int x) { var b = new Item { X = x }; var h = new List<Item> { b }; return Looks.InARound(h[0], b); }
}

internal static class SharedAnAdded
{
    public static int TheOneAndTheOther(int x) { var b = new Item { X = x }; var h = new List<Item>(); h.Add(b); return Looks.At(h[0], b); }
    public static int TheOtherAndTheOne(int x) { var b = new Item { X = x }; var h = new List<Item>(); h.Add(b); return Looks.At(b, h[0]); }
    public static int ANumberInTheOne(int x) { var b = new Item { X = x }; var h = new List<Item>(); h.Add(b); return Looks.AtANumber(ref h[0].X, b); }
    public static int ANumberInTheOther(int x) { var b = new Item { X = x }; var h = new List<Item>(); h.Add(b); return Looks.AtANumber(ref b.X, h[0]); }
    public static int OverACall(int x) { var b = new Item { X = x }; var h = new List<Item>(); h.Add(b); return Looks.InACall(h[0], b); }
    public static int InARound(int x) { var b = new Item { X = x }; var h = new List<Item>(); h.Add(b); return Looks.InARound(h[0], b); }
}

internal static class SharedAMap
{
    public static int TheOneAndTheOther(int x) { var b = new Item { X = x }; var h = new Dictionary<int, Item>(); h.Add(1, b); return Looks.At(h[1], b); }
    public static int TheOtherAndTheOne(int x) { var b = new Item { X = x }; var h = new Dictionary<int, Item>(); h.Add(1, b); return Looks.At(b, h[1]); }
    public static int ANumberInTheOne(int x) { var b = new Item { X = x }; var h = new Dictionary<int, Item>(); h.Add(1, b); return Looks.AtANumber(ref h[1].X, b); }
    public static int ANumberInTheOther(int x) { var b = new Item { X = x }; var h = new Dictionary<int, Item>(); h.Add(1, b); return Looks.AtANumber(ref b.X, h[1]); }
    public static int OverACall(int x) { var b = new Item { X = x }; var h = new Dictionary<int, Item>(); h.Add(1, b); return Looks.InACall(h[1], b); }
    public static int InARound(int x) { var b = new Item { X = x }; var h = new Dictionary<int, Item>(); h.Add(1, b); return Looks.InARound(h[1], b); }
}

internal static class SharedAListOfLists
{
    public static int TheOneAndTheOther(int x) { var b = new Item { X = x }; var one = new List<Item> { b }; var h = new List<List<Item>> { one }; return Looks.At(h[0][0], b); }
    public static int TheOtherAndTheOne(int x) { var b = new Item { X = x }; var one = new List<Item> { b }; var h = new List<List<Item>> { one }; return Looks.At(b, h[0][0]); }
    public static int ANumberInTheOne(int x) { var b = new Item { X = x }; var one = new List<Item> { b }; var h = new List<List<Item>> { one }; return Looks.AtANumber(ref h[0][0].X, b); }
    public static int ANumberInTheOther(int x) { var b = new Item { X = x }; var one = new List<Item> { b }; var h = new List<List<Item>> { one }; return Looks.AtANumber(ref b.X, h[0][0]); }
    public static int OverACall(int x) { var b = new Item { X = x }; var one = new List<Item> { b }; var h = new List<List<Item>> { one }; return Looks.InACall(h[0][0], b); }
    public static int InARound(int x) { var b = new Item { X = x }; var one = new List<Item> { b }; var h = new List<List<Item>> { one }; return Looks.InARound(h[0][0], b); }
}

internal static class SharedAnObject
{
    public static int TheOneAndTheOther(int x) { var b = new Item { X = x }; var h = new ItemShelf(); h.Parts.Add(b); return Looks.At(h.Parts[0], b); }
    public static int TheOtherAndTheOne(int x) { var b = new Item { X = x }; var h = new ItemShelf(); h.Parts.Add(b); return Looks.At(b, h.Parts[0]); }
    public static int ANumberInTheOne(int x) { var b = new Item { X = x }; var h = new ItemShelf(); h.Parts.Add(b); return Looks.AtANumber(ref h.Parts[0].X, b); }
    public static int ANumberInTheOther(int x) { var b = new Item { X = x }; var h = new ItemShelf(); h.Parts.Add(b); return Looks.AtANumber(ref b.X, h.Parts[0]); }
    public static int OverACall(int x) { var b = new Item { X = x }; var h = new ItemShelf(); h.Parts.Add(b); return Looks.InACall(h.Parts[0], b); }
    public static int InARound(int x) { var b = new Item { X = x }; var h = new ItemShelf(); h.Parts.Add(b); return Looks.InARound(h.Parts[0], b); }
}

internal static class SharedAListOfHolders
{
    public static int TheOneAndTheOther(int x) { var b = new Item { X = x }; var h = new List<ItemHolder> { new() { Inner = b } }; return Looks.At(h[0].Inner, b); }
    public static int TheOtherAndTheOne(int x) { var b = new Item { X = x }; var h = new List<ItemHolder> { new() { Inner = b } }; return Looks.At(b, h[0].Inner); }
    public static int ANumberInTheOne(int x) { var b = new Item { X = x }; var h = new List<ItemHolder> { new() { Inner = b } }; return Looks.AtANumber(ref h[0].Inner.X, b); }
    public static int ANumberInTheOther(int x) { var b = new Item { X = x }; var h = new List<ItemHolder> { new() { Inner = b } }; return Looks.AtANumber(ref b.X, h[0].Inner); }
    public static int OverACall(int x) { var b = new Item { X = x }; var h = new List<ItemHolder> { new() { Inner = b } }; return Looks.InACall(h[0].Inner, b); }
    public static int InARound(int x) { var b = new Item { X = x }; var h = new List<ItemHolder> { new() { Inner = b } }; return Looks.InARound(h[0].Inner, b); }
}

internal static class SharedAListOfTuples
{
    public static int TheOneAndTheOther(int x) { var b = new Item { X = x }; var h = new List<(Item, int)> { (b, 1) }; return Looks.At(h[0].Item1, b); }
    public static int TheOtherAndTheOne(int x) { var b = new Item { X = x }; var h = new List<(Item, int)> { (b, 1) }; return Looks.At(b, h[0].Item1); }
    public static int ANumberInTheOne(int x) { var b = new Item { X = x }; var h = new List<(Item, int)> { (b, 1) }; return Looks.AtANumber(ref h[0].Item1.X, b); }
    public static int ANumberInTheOther(int x) { var b = new Item { X = x }; var h = new List<(Item, int)> { (b, 1) }; return Looks.AtANumber(ref b.X, h[0].Item1); }
    public static int OverACall(int x) { var b = new Item { X = x }; var h = new List<(Item, int)> { (b, 1) }; return Looks.InACall(h[0].Item1, b); }
    public static int InARound(int x) { var b = new Item { X = x }; var h = new List<(Item, int)> { (b, 1) }; return Looks.InARound(h[0].Item1, b); }
}

internal static class SharedACopy
{
    public static int TheOneAndTheOther(int x) { var b = new Item { X = x }; var h = new List<Item>(new List<Item> { b }); return Looks.At(h[0], b); }
    public static int TheOtherAndTheOne(int x) { var b = new Item { X = x }; var h = new List<Item>(new List<Item> { b }); return Looks.At(b, h[0]); }
    public static int ANumberInTheOne(int x) { var b = new Item { X = x }; var h = new List<Item>(new List<Item> { b }); return Looks.AtANumber(ref h[0].X, b); }
    public static int ANumberInTheOther(int x) { var b = new Item { X = x }; var h = new List<Item>(new List<Item> { b }); return Looks.AtANumber(ref b.X, h[0]); }
    public static int OverACall(int x) { var b = new Item { X = x }; var h = new List<Item>(new List<Item> { b }); return Looks.InACall(h[0], b); }
    public static int InARound(int x) { var b = new Item { X = x }; var h = new List<Item>(new List<Item> { b }); return Looks.InARound(h[0], b); }
}

internal static class SharedAnArrayOfIt
{
    public static int TheOneAndTheOther(int x) { var b = new Item { X = x }; var h = new List<Item> { b }.ToArray(); return Looks.At(h[0], b); }
    public static int TheOtherAndTheOne(int x) { var b = new Item { X = x }; var h = new List<Item> { b }.ToArray(); return Looks.At(b, h[0]); }
    public static int ANumberInTheOne(int x) { var b = new Item { X = x }; var h = new List<Item> { b }.ToArray(); return Looks.AtANumber(ref h[0].X, b); }
    public static int ANumberInTheOther(int x) { var b = new Item { X = x }; var h = new List<Item> { b }.ToArray(); return Looks.AtANumber(ref b.X, h[0]); }
    public static int OverACall(int x) { var b = new Item { X = x }; var h = new List<Item> { b }.ToArray(); return Looks.InACall(h[0], b); }
    public static int InARound(int x) { var b = new Item { X = x }; var h = new List<Item> { b }.ToArray(); return Looks.InARound(h[0], b); }
}

internal static class SharedACopyByACall
{
    public static int TheOneAndTheOther(int x) { var b = new Item { X = x }; var h = Looks.CopyOf(new List<Item> { b }); return Looks.At(h[0], b); }
    public static int TheOtherAndTheOne(int x) { var b = new Item { X = x }; var h = Looks.CopyOf(new List<Item> { b }); return Looks.At(b, h[0]); }
    public static int ANumberInTheOne(int x) { var b = new Item { X = x }; var h = Looks.CopyOf(new List<Item> { b }); return Looks.AtANumber(ref h[0].X, b); }
    public static int ANumberInTheOther(int x) { var b = new Item { X = x }; var h = Looks.CopyOf(new List<Item> { b }); return Looks.AtANumber(ref b.X, h[0]); }
    public static int OverACall(int x) { var b = new Item { X = x }; var h = Looks.CopyOf(new List<Item> { b }); return Looks.InACall(h[0], b); }
    public static int InARound(int x) { var b = new Item { X = x }; var h = Looks.CopyOf(new List<Item> { b }); return Looks.InARound(h[0], b); }
}

internal static class SharedAnObjectWithACopy
{
    public static int TheOneAndTheOther(int x) { var b = new Item { X = x }; var h = new ItemShelf(new List<Item> { b }); return Looks.At(h.Parts[0], b); }
    public static int TheOtherAndTheOne(int x) { var b = new Item { X = x }; var h = new ItemShelf(new List<Item> { b }); return Looks.At(b, h.Parts[0]); }
    public static int ANumberInTheOne(int x) { var b = new Item { X = x }; var h = new ItemShelf(new List<Item> { b }); return Looks.AtANumber(ref h.Parts[0].X, b); }
    public static int ANumberInTheOther(int x) { var b = new Item { X = x }; var h = new ItemShelf(new List<Item> { b }); return Looks.AtANumber(ref b.X, h.Parts[0]); }
    public static int OverACall(int x) { var b = new Item { X = x }; var h = new ItemShelf(new List<Item> { b }); return Looks.InACall(h.Parts[0], b); }
    public static int InARound(int x) { var b = new Item { X = x }; var h = new ItemShelf(new List<Item> { b }); return Looks.InARound(h.Parts[0], b); }
}

internal static class SharedAnInterface
{
    public static int TheOneAndTheOther(int x) { var b = new Item { X = x }; var h = new ItemWindow { Parts = new List<Item> { b } }; return Looks.At(h.Parts[0], b); }
    public static int TheOtherAndTheOne(int x) { var b = new Item { X = x }; var h = new ItemWindow { Parts = new List<Item> { b } }; return Looks.At(b, h.Parts[0]); }
    public static int ANumberInTheOne(int x) { var b = new Item { X = x }; var h = new ItemWindow { Parts = new List<Item> { b } }; return Looks.AtANumber(ref h.Parts[0].X, b); }
    public static int ANumberInTheOther(int x) { var b = new Item { X = x }; var h = new ItemWindow { Parts = new List<Item> { b } }; return Looks.AtANumber(ref b.X, h.Parts[0]); }
    public static int OverACall(int x) { var b = new Item { X = x }; var h = new ItemWindow { Parts = new List<Item> { b } }; return Looks.InACall(h.Parts[0], b); }
    public static int InARound(int x) { var b = new Item { X = x }; var h = new ItemWindow { Parts = new List<Item> { b } }; return Looks.InARound(h.Parts[0], b); }
}

internal static class GivenAndInACopy
{
    public static int TheOneAndTheOther(List<Item> l) { if (l.Count == 0) return -1; var h = new List<Item>(l); return Looks.At(h[0], l[0]); }
    public static int TheOtherAndTheOne(List<Item> l) { if (l.Count == 0) return -1; var h = new List<Item>(l); return Looks.At(l[0], h[0]); }
    public static int ANumberInTheOne(List<Item> l) { if (l.Count == 0) return -1; var h = new List<Item>(l); return Looks.AtANumber(ref h[0].X, l[0]); }
    public static int ANumberInTheOther(List<Item> l) { if (l.Count == 0) return -1; var h = new List<Item>(l); return Looks.AtANumber(ref l[0].X, h[0]); }
    public static int OverACall(List<Item> l) { if (l.Count == 0) return -1; var h = new List<Item>(l); return Looks.InACall(h[0], l[0]); }
    public static int InARound(List<Item> l) { if (l.Count == 0) return -1; var h = new List<Item>(l); return Looks.InARound(h[0], l[0]); }
}

internal static class GivenAloneInACopy
{
    public static int TheOneAndTheOther(List<Item> l, Item b) { if (l.Count == 0) return -1; var h = new List<Item>(l); return Looks.At(h[0], b); }
    public static int TheOtherAndTheOne(List<Item> l, Item b) { if (l.Count == 0) return -1; var h = new List<Item>(l); return Looks.At(b, h[0]); }
    public static int ANumberInTheOne(List<Item> l, Item b) { if (l.Count == 0) return -1; var h = new List<Item>(l); return Looks.AtANumber(ref h[0].X, b); }
    public static int ANumberInTheOther(List<Item> l, Item b) { if (l.Count == 0) return -1; var h = new List<Item>(l); return Looks.AtANumber(ref b.X, h[0]); }
    public static int OverACall(List<Item> l, Item b) { if (l.Count == 0) return -1; var h = new List<Item>(l); return Looks.InACall(h[0], b); }
    public static int InARound(List<Item> l, Item b) { if (l.Count == 0) return -1; var h = new List<Item>(l); return Looks.InARound(h[0], b); }
}

internal static class TwiceACopy
{
    public static int TheOneAndTheOther(List<Item> l) { if (l.Count == 0) return -1; var h = new List<Item>(l); var k = new List<Item>(l); return Looks.At(h[0], k[0]); }
    public static int TheOtherAndTheOne(List<Item> l) { if (l.Count == 0) return -1; var h = new List<Item>(l); var k = new List<Item>(l); return Looks.At(k[0], h[0]); }
    public static int ANumberInTheOne(List<Item> l) { if (l.Count == 0) return -1; var h = new List<Item>(l); var k = new List<Item>(l); return Looks.AtANumber(ref h[0].X, k[0]); }
    public static int ANumberInTheOther(List<Item> l) { if (l.Count == 0) return -1; var h = new List<Item>(l); var k = new List<Item>(l); return Looks.AtANumber(ref k[0].X, h[0]); }
    public static int OverACall(List<Item> l) { if (l.Count == 0) return -1; var h = new List<Item>(l); var k = new List<Item>(l); return Looks.InACall(h[0], k[0]); }
    public static int InARound(List<Item> l) { if (l.Count == 0) return -1; var h = new List<Item>(l); var k = new List<Item>(l); return Looks.InARound(h[0], k[0]); }
}

internal static class GivenAndInAnArray
{
    public static int TheOneAndTheOther(List<Item> l) { if (l.Count == 0) return -1; var h = l.ToArray(); return Looks.At(h[0], l[0]); }
    public static int TheOtherAndTheOne(List<Item> l) { if (l.Count == 0) return -1; var h = l.ToArray(); return Looks.At(l[0], h[0]); }
    public static int ANumberInTheOne(List<Item> l) { if (l.Count == 0) return -1; var h = l.ToArray(); return Looks.AtANumber(ref h[0].X, l[0]); }
    public static int ANumberInTheOther(List<Item> l) { if (l.Count == 0) return -1; var h = l.ToArray(); return Looks.AtANumber(ref l[0].X, h[0]); }
    public static int OverACall(List<Item> l) { if (l.Count == 0) return -1; var h = l.ToArray(); return Looks.InACall(h[0], l[0]); }
    public static int InARound(List<Item> l) { if (l.Count == 0) return -1; var h = l.ToArray(); return Looks.InARound(h[0], l[0]); }
}

internal static class GivenAloneInAnArray
{
    public static int TheOneAndTheOther(List<Item> l, Item b) { if (l.Count == 0) return -1; var h = l.ToArray(); return Looks.At(h[0], b); }
    public static int TheOtherAndTheOne(List<Item> l, Item b) { if (l.Count == 0) return -1; var h = l.ToArray(); return Looks.At(b, h[0]); }
    public static int ANumberInTheOne(List<Item> l, Item b) { if (l.Count == 0) return -1; var h = l.ToArray(); return Looks.AtANumber(ref h[0].X, b); }
    public static int ANumberInTheOther(List<Item> l, Item b) { if (l.Count == 0) return -1; var h = l.ToArray(); return Looks.AtANumber(ref b.X, h[0]); }
    public static int OverACall(List<Item> l, Item b) { if (l.Count == 0) return -1; var h = l.ToArray(); return Looks.InACall(h[0], b); }
    public static int InARound(List<Item> l, Item b) { if (l.Count == 0) return -1; var h = l.ToArray(); return Looks.InARound(h[0], b); }
}

internal static class TwiceAnArray
{
    public static int TheOneAndTheOther(List<Item> l) { if (l.Count == 0) return -1; var h = l.ToArray(); var k = new List<Item>(l); return Looks.At(h[0], k[0]); }
    public static int TheOtherAndTheOne(List<Item> l) { if (l.Count == 0) return -1; var h = l.ToArray(); var k = new List<Item>(l); return Looks.At(k[0], h[0]); }
    public static int ANumberInTheOne(List<Item> l) { if (l.Count == 0) return -1; var h = l.ToArray(); var k = new List<Item>(l); return Looks.AtANumber(ref h[0].X, k[0]); }
    public static int ANumberInTheOther(List<Item> l) { if (l.Count == 0) return -1; var h = l.ToArray(); var k = new List<Item>(l); return Looks.AtANumber(ref k[0].X, h[0]); }
    public static int OverACall(List<Item> l) { if (l.Count == 0) return -1; var h = l.ToArray(); var k = new List<Item>(l); return Looks.InACall(h[0], k[0]); }
    public static int InARound(List<Item> l) { if (l.Count == 0) return -1; var h = l.ToArray(); var k = new List<Item>(l); return Looks.InARound(h[0], k[0]); }
}

internal static class GivenAndInACopyByACall
{
    public static int TheOneAndTheOther(List<Item> l) { if (l.Count == 0) return -1; var h = Looks.CopyOf(l); return Looks.At(h[0], l[0]); }
    public static int TheOtherAndTheOne(List<Item> l) { if (l.Count == 0) return -1; var h = Looks.CopyOf(l); return Looks.At(l[0], h[0]); }
    public static int ANumberInTheOne(List<Item> l) { if (l.Count == 0) return -1; var h = Looks.CopyOf(l); return Looks.AtANumber(ref h[0].X, l[0]); }
    public static int ANumberInTheOther(List<Item> l) { if (l.Count == 0) return -1; var h = Looks.CopyOf(l); return Looks.AtANumber(ref l[0].X, h[0]); }
    public static int OverACall(List<Item> l) { if (l.Count == 0) return -1; var h = Looks.CopyOf(l); return Looks.InACall(h[0], l[0]); }
    public static int InARound(List<Item> l) { if (l.Count == 0) return -1; var h = Looks.CopyOf(l); return Looks.InARound(h[0], l[0]); }
}

internal static class GivenAloneInACopyByACall
{
    public static int TheOneAndTheOther(List<Item> l, Item b) { if (l.Count == 0) return -1; var h = Looks.CopyOf(l); return Looks.At(h[0], b); }
    public static int TheOtherAndTheOne(List<Item> l, Item b) { if (l.Count == 0) return -1; var h = Looks.CopyOf(l); return Looks.At(b, h[0]); }
    public static int ANumberInTheOne(List<Item> l, Item b) { if (l.Count == 0) return -1; var h = Looks.CopyOf(l); return Looks.AtANumber(ref h[0].X, b); }
    public static int ANumberInTheOther(List<Item> l, Item b) { if (l.Count == 0) return -1; var h = Looks.CopyOf(l); return Looks.AtANumber(ref b.X, h[0]); }
    public static int OverACall(List<Item> l, Item b) { if (l.Count == 0) return -1; var h = Looks.CopyOf(l); return Looks.InACall(h[0], b); }
    public static int InARound(List<Item> l, Item b) { if (l.Count == 0) return -1; var h = Looks.CopyOf(l); return Looks.InARound(h[0], b); }
}

internal static class TwiceACopyByACall
{
    public static int TheOneAndTheOther(List<Item> l) { if (l.Count == 0) return -1; var h = Looks.CopyOf(l); var k = new List<Item>(l); return Looks.At(h[0], k[0]); }
    public static int TheOtherAndTheOne(List<Item> l) { if (l.Count == 0) return -1; var h = Looks.CopyOf(l); var k = new List<Item>(l); return Looks.At(k[0], h[0]); }
    public static int ANumberInTheOne(List<Item> l) { if (l.Count == 0) return -1; var h = Looks.CopyOf(l); var k = new List<Item>(l); return Looks.AtANumber(ref h[0].X, k[0]); }
    public static int ANumberInTheOther(List<Item> l) { if (l.Count == 0) return -1; var h = Looks.CopyOf(l); var k = new List<Item>(l); return Looks.AtANumber(ref k[0].X, h[0]); }
    public static int OverACall(List<Item> l) { if (l.Count == 0) return -1; var h = Looks.CopyOf(l); var k = new List<Item>(l); return Looks.InACall(h[0], k[0]); }
    public static int InARound(List<Item> l) { if (l.Count == 0) return -1; var h = Looks.CopyOf(l); var k = new List<Item>(l); return Looks.InARound(h[0], k[0]); }
}

internal static class GivenAndInAnObject
{
    public static int TheOneAndTheOther(List<Item> l) { if (l.Count == 0) return -1; var h = new ItemShelf(l); return Looks.At(h.Parts[0], l[0]); }
    public static int TheOtherAndTheOne(List<Item> l) { if (l.Count == 0) return -1; var h = new ItemShelf(l); return Looks.At(l[0], h.Parts[0]); }
    public static int ANumberInTheOne(List<Item> l) { if (l.Count == 0) return -1; var h = new ItemShelf(l); return Looks.AtANumber(ref h.Parts[0].X, l[0]); }
    public static int ANumberInTheOther(List<Item> l) { if (l.Count == 0) return -1; var h = new ItemShelf(l); return Looks.AtANumber(ref l[0].X, h.Parts[0]); }
    public static int OverACall(List<Item> l) { if (l.Count == 0) return -1; var h = new ItemShelf(l); return Looks.InACall(h.Parts[0], l[0]); }
    public static int InARound(List<Item> l) { if (l.Count == 0) return -1; var h = new ItemShelf(l); return Looks.InARound(h.Parts[0], l[0]); }
}

internal static class GivenAloneInAnObject
{
    public static int TheOneAndTheOther(List<Item> l, Item b) { if (l.Count == 0) return -1; var h = new ItemShelf(l); return Looks.At(h.Parts[0], b); }
    public static int TheOtherAndTheOne(List<Item> l, Item b) { if (l.Count == 0) return -1; var h = new ItemShelf(l); return Looks.At(b, h.Parts[0]); }
    public static int ANumberInTheOne(List<Item> l, Item b) { if (l.Count == 0) return -1; var h = new ItemShelf(l); return Looks.AtANumber(ref h.Parts[0].X, b); }
    public static int ANumberInTheOther(List<Item> l, Item b) { if (l.Count == 0) return -1; var h = new ItemShelf(l); return Looks.AtANumber(ref b.X, h.Parts[0]); }
    public static int OverACall(List<Item> l, Item b) { if (l.Count == 0) return -1; var h = new ItemShelf(l); return Looks.InACall(h.Parts[0], b); }
    public static int InARound(List<Item> l, Item b) { if (l.Count == 0) return -1; var h = new ItemShelf(l); return Looks.InARound(h.Parts[0], b); }
}

internal static class TwiceAnObject
{
    public static int TheOneAndTheOther(List<Item> l) { if (l.Count == 0) return -1; var h = new ItemShelf(l); var k = new List<Item>(l); return Looks.At(h.Parts[0], k[0]); }
    public static int TheOtherAndTheOne(List<Item> l) { if (l.Count == 0) return -1; var h = new ItemShelf(l); var k = new List<Item>(l); return Looks.At(k[0], h.Parts[0]); }
    public static int ANumberInTheOne(List<Item> l) { if (l.Count == 0) return -1; var h = new ItemShelf(l); var k = new List<Item>(l); return Looks.AtANumber(ref h.Parts[0].X, k[0]); }
    public static int ANumberInTheOther(List<Item> l) { if (l.Count == 0) return -1; var h = new ItemShelf(l); var k = new List<Item>(l); return Looks.AtANumber(ref k[0].X, h.Parts[0]); }
    public static int OverACall(List<Item> l) { if (l.Count == 0) return -1; var h = new ItemShelf(l); var k = new List<Item>(l); return Looks.InACall(h.Parts[0], k[0]); }
    public static int InARound(List<Item> l) { if (l.Count == 0) return -1; var h = new ItemShelf(l); var k = new List<Item>(l); return Looks.InARound(h.Parts[0], k[0]); }
}

internal static class GivenAndInAnObjectThatGetsIt
{
    public static int TheOneAndTheOther(List<Item> l) { if (l.Count == 0) return -1; var made = new List<Item>(l); var h = new ItemShelf { Parts = made }; return Looks.At(h.Parts[0], l[0]); }
    public static int TheOtherAndTheOne(List<Item> l) { if (l.Count == 0) return -1; var made = new List<Item>(l); var h = new ItemShelf { Parts = made }; return Looks.At(l[0], h.Parts[0]); }
    public static int ANumberInTheOne(List<Item> l) { if (l.Count == 0) return -1; var made = new List<Item>(l); var h = new ItemShelf { Parts = made }; return Looks.AtANumber(ref h.Parts[0].X, l[0]); }
    public static int ANumberInTheOther(List<Item> l) { if (l.Count == 0) return -1; var made = new List<Item>(l); var h = new ItemShelf { Parts = made }; return Looks.AtANumber(ref l[0].X, h.Parts[0]); }
    public static int OverACall(List<Item> l) { if (l.Count == 0) return -1; var made = new List<Item>(l); var h = new ItemShelf { Parts = made }; return Looks.InACall(h.Parts[0], l[0]); }
    public static int InARound(List<Item> l) { if (l.Count == 0) return -1; var made = new List<Item>(l); var h = new ItemShelf { Parts = made }; return Looks.InARound(h.Parts[0], l[0]); }
}

internal static class GivenAloneInAnObjectThatGetsIt
{
    public static int TheOneAndTheOther(List<Item> l, Item b) { if (l.Count == 0) return -1; var made = new List<Item>(l); var h = new ItemShelf { Parts = made }; return Looks.At(h.Parts[0], b); }
    public static int TheOtherAndTheOne(List<Item> l, Item b) { if (l.Count == 0) return -1; var made = new List<Item>(l); var h = new ItemShelf { Parts = made }; return Looks.At(b, h.Parts[0]); }
    public static int ANumberInTheOne(List<Item> l, Item b) { if (l.Count == 0) return -1; var made = new List<Item>(l); var h = new ItemShelf { Parts = made }; return Looks.AtANumber(ref h.Parts[0].X, b); }
    public static int ANumberInTheOther(List<Item> l, Item b) { if (l.Count == 0) return -1; var made = new List<Item>(l); var h = new ItemShelf { Parts = made }; return Looks.AtANumber(ref b.X, h.Parts[0]); }
    public static int OverACall(List<Item> l, Item b) { if (l.Count == 0) return -1; var made = new List<Item>(l); var h = new ItemShelf { Parts = made }; return Looks.InACall(h.Parts[0], b); }
    public static int InARound(List<Item> l, Item b) { if (l.Count == 0) return -1; var made = new List<Item>(l); var h = new ItemShelf { Parts = made }; return Looks.InARound(h.Parts[0], b); }
}

internal static class TwiceAnObjectThatGetsIt
{
    public static int TheOneAndTheOther(List<Item> l) { if (l.Count == 0) return -1; var made = new List<Item>(l); var h = new ItemShelf { Parts = made }; var k = new List<Item>(l); return Looks.At(h.Parts[0], k[0]); }
    public static int TheOtherAndTheOne(List<Item> l) { if (l.Count == 0) return -1; var made = new List<Item>(l); var h = new ItemShelf { Parts = made }; var k = new List<Item>(l); return Looks.At(k[0], h.Parts[0]); }
    public static int ANumberInTheOne(List<Item> l) { if (l.Count == 0) return -1; var made = new List<Item>(l); var h = new ItemShelf { Parts = made }; var k = new List<Item>(l); return Looks.AtANumber(ref h.Parts[0].X, k[0]); }
    public static int ANumberInTheOther(List<Item> l) { if (l.Count == 0) return -1; var made = new List<Item>(l); var h = new ItemShelf { Parts = made }; var k = new List<Item>(l); return Looks.AtANumber(ref k[0].X, h.Parts[0]); }
    public static int OverACall(List<Item> l) { if (l.Count == 0) return -1; var made = new List<Item>(l); var h = new ItemShelf { Parts = made }; var k = new List<Item>(l); return Looks.InACall(h.Parts[0], k[0]); }
    public static int InARound(List<Item> l) { if (l.Count == 0) return -1; var made = new List<Item>(l); var h = new ItemShelf { Parts = made }; var k = new List<Item>(l); return Looks.InARound(h.Parts[0], k[0]); }
}

internal static class GivenAndInACopyOfACopy
{
    public static int TheOneAndTheOther(List<Item> l) { if (l.Count == 0) return -1; var h = new List<Item>(l.ToArray()); return Looks.At(h[0], l[0]); }
    public static int TheOtherAndTheOne(List<Item> l) { if (l.Count == 0) return -1; var h = new List<Item>(l.ToArray()); return Looks.At(l[0], h[0]); }
    public static int ANumberInTheOne(List<Item> l) { if (l.Count == 0) return -1; var h = new List<Item>(l.ToArray()); return Looks.AtANumber(ref h[0].X, l[0]); }
    public static int ANumberInTheOther(List<Item> l) { if (l.Count == 0) return -1; var h = new List<Item>(l.ToArray()); return Looks.AtANumber(ref l[0].X, h[0]); }
    public static int OverACall(List<Item> l) { if (l.Count == 0) return -1; var h = new List<Item>(l.ToArray()); return Looks.InACall(h[0], l[0]); }
    public static int InARound(List<Item> l) { if (l.Count == 0) return -1; var h = new List<Item>(l.ToArray()); return Looks.InARound(h[0], l[0]); }
}

internal static class GivenAloneInACopyOfACopy
{
    public static int TheOneAndTheOther(List<Item> l, Item b) { if (l.Count == 0) return -1; var h = new List<Item>(l.ToArray()); return Looks.At(h[0], b); }
    public static int TheOtherAndTheOne(List<Item> l, Item b) { if (l.Count == 0) return -1; var h = new List<Item>(l.ToArray()); return Looks.At(b, h[0]); }
    public static int ANumberInTheOne(List<Item> l, Item b) { if (l.Count == 0) return -1; var h = new List<Item>(l.ToArray()); return Looks.AtANumber(ref h[0].X, b); }
    public static int ANumberInTheOther(List<Item> l, Item b) { if (l.Count == 0) return -1; var h = new List<Item>(l.ToArray()); return Looks.AtANumber(ref b.X, h[0]); }
    public static int OverACall(List<Item> l, Item b) { if (l.Count == 0) return -1; var h = new List<Item>(l.ToArray()); return Looks.InACall(h[0], b); }
    public static int InARound(List<Item> l, Item b) { if (l.Count == 0) return -1; var h = new List<Item>(l.ToArray()); return Looks.InARound(h[0], b); }
}

internal static class TwiceACopyOfACopy
{
    public static int TheOneAndTheOther(List<Item> l) { if (l.Count == 0) return -1; var h = new List<Item>(l.ToArray()); var k = new List<Item>(l); return Looks.At(h[0], k[0]); }
    public static int TheOtherAndTheOne(List<Item> l) { if (l.Count == 0) return -1; var h = new List<Item>(l.ToArray()); var k = new List<Item>(l); return Looks.At(k[0], h[0]); }
    public static int ANumberInTheOne(List<Item> l) { if (l.Count == 0) return -1; var h = new List<Item>(l.ToArray()); var k = new List<Item>(l); return Looks.AtANumber(ref h[0].X, k[0]); }
    public static int ANumberInTheOther(List<Item> l) { if (l.Count == 0) return -1; var h = new List<Item>(l.ToArray()); var k = new List<Item>(l); return Looks.AtANumber(ref k[0].X, h[0]); }
    public static int OverACall(List<Item> l) { if (l.Count == 0) return -1; var h = new List<Item>(l.ToArray()); var k = new List<Item>(l); return Looks.InACall(h[0], k[0]); }
    public static int InARound(List<Item> l) { if (l.Count == 0) return -1; var h = new List<Item>(l.ToArray()); var k = new List<Item>(l); return Looks.InARound(h[0], k[0]); }
}

internal static class GivenHolders
{
    public static int TheOneAndTheOther(List<ItemHolder> l) { if (l.Count == 0) return -1; var h = new List<ItemHolder>(l); return Looks.At(h[0].Inner, l[0].Inner); }
    public static int TheOtherAndTheOne(List<ItemHolder> l) { if (l.Count == 0) return -1; var h = new List<ItemHolder>(l); return Looks.At(l[0].Inner, h[0].Inner); }
    public static int ANumberInTheOne(List<ItemHolder> l) { if (l.Count == 0) return -1; var h = new List<ItemHolder>(l); return Looks.AtANumber(ref h[0].Inner.X, l[0].Inner); }
    public static int ANumberInTheOther(List<ItemHolder> l) { if (l.Count == 0) return -1; var h = new List<ItemHolder>(l); return Looks.AtANumber(ref l[0].Inner.X, h[0].Inner); }
    public static int OverACall(List<ItemHolder> l) { if (l.Count == 0) return -1; var h = new List<ItemHolder>(l); return Looks.InACall(h[0].Inner, l[0].Inner); }
    public static int InARound(List<ItemHolder> l) { if (l.Count == 0) return -1; var h = new List<ItemHolder>(l); return Looks.InARound(h[0].Inner, l[0].Inner); }
}

internal static class GivenArray
{
    public static int TheOneAndTheOther(Item[] l) { if (l.Length == 0) return -1; var h = new List<Item>(l); return Looks.At(h[0], l[0]); }
    public static int TheOtherAndTheOne(Item[] l) { if (l.Length == 0) return -1; var h = new List<Item>(l); return Looks.At(l[0], h[0]); }
    public static int ANumberInTheOne(Item[] l) { if (l.Length == 0) return -1; var h = new List<Item>(l); return Looks.AtANumber(ref h[0].X, l[0]); }
    public static int ANumberInTheOther(Item[] l) { if (l.Length == 0) return -1; var h = new List<Item>(l); return Looks.AtANumber(ref l[0].X, h[0]); }
    public static int OverACall(Item[] l) { if (l.Length == 0) return -1; var h = new List<Item>(l); return Looks.InACall(h[0], l[0]); }
    public static int InARound(Item[] l) { if (l.Length == 0) return -1; var h = new List<Item>(l); return Looks.InARound(h[0], l[0]); }
}

internal static class GivenAndItself
{
    public static int TheOneAndTheOther(List<Item> l, Item b) { if (l.Count == 0) return -1;  return Looks.At(l[0], b); }
    public static int TheOtherAndTheOne(List<Item> l, Item b) { if (l.Count == 0) return -1;  return Looks.At(b, l[0]); }
    public static int ANumberInTheOne(List<Item> l, Item b) { if (l.Count == 0) return -1;  return Looks.AtANumber(ref l[0].X, b); }
    public static int ANumberInTheOther(List<Item> l, Item b) { if (l.Count == 0) return -1;  return Looks.AtANumber(ref b.X, l[0]); }
    public static int OverACall(List<Item> l, Item b) { if (l.Count == 0) return -1;  return Looks.InACall(l[0], b); }
    public static int InARound(List<Item> l, Item b) { if (l.Count == 0) return -1;  return Looks.InARound(l[0], b); }
}

internal static class TakenFromAField
{
    public static int TheOneAndTheOther(ItemHolder d) { Item old = d.Inner; d.Inner = new(); var h = new List<Item> { old }; return Looks.At(h[0], old); }
    public static int TheOtherAndTheOne(ItemHolder d) { Item old = d.Inner; d.Inner = new(); var h = new List<Item> { old }; return Looks.At(old, h[0]); }
    public static int ANumberInTheOne(ItemHolder d) { Item old = d.Inner; d.Inner = new(); var h = new List<Item> { old }; return Looks.AtANumber(ref h[0].X, old); }
    public static int ANumberInTheOther(ItemHolder d) { Item old = d.Inner; d.Inner = new(); var h = new List<Item> { old }; return Looks.AtANumber(ref old.X, h[0]); }
    public static int OverACall(ItemHolder d) { Item old = d.Inner; d.Inner = new(); var h = new List<Item> { old }; return Looks.InACall(h[0], old); }
    public static int InARound(ItemHolder d) { Item old = d.Inner; d.Inner = new(); var h = new List<Item> { old }; return Looks.InARound(h[0], old); }
}

/// <summary>An object out of a new list may be one that the caller has, so what is written to it is seen there.</summary>
internal static class TakenOutOfACopy
{
    public static int Written(List<Item> l) { if (l.Count == 0) return -1; Item b = Looks.FirstOfACopy(l); b.X = 99; return l[0].X; }
    public static int WrittenOfAnArray(List<Item> l) { if (l.Count == 0) return -1; Item b = Looks.FirstOfAnArray(l); b.X = 99; return l[0].X; }
    public static int WrittenInside(List<ItemHolder> l) { if (l.Count == 0) return -1; ItemHolder b = Looks.FirstHolder(l); b.Inner.X = 99; return l[0].Inner.X; }
    public static int WrittenWithin(List<ItemHolder> l) { if (l.Count == 0) return -1; Item b = Looks.FirstInside(l); b.X = 99; return l[0].Inner.X; }
    public static int WrittenBeside(List<Item> l, Item c) { if (l.Count == 0) return -1; Item b = Looks.FirstOfACopy(l); b.X = 99; return c.X; }
}

/// <summary>What is known to be two objects, though one of them is in a container.</summary>
internal static class NotShared
{
    public static int WithANewOne(int x) { var b = new Item { X = x }; var c = new Item { X = x ^ 1 }; var h = new List<Item> { b }; return Looks.At(h[0], c); }
    public static int WithANewOneTurned(int x) { var b = new Item { X = x }; var c = new Item { X = x ^ 1 }; var h = new List<Item> { b }; return Looks.At(c, h[0]); }
    public static int WithAGivenOne(Item c, int x) { var b = new Item { X = x }; var h = new List<Item> { b }; return Looks.At(h[0], c); }
    public static int TheOneThatWasPutIn(Item c, int x) { var b = new Item { X = x }; var h = new List<Item> { b }; return Looks.At(b, c) + h.Count; }
    public static int InANewObject(int x) { var h = new ItemShelf(); h.Parts.Add(new Item { X = x }); var c = new ItemHolder(); return Looks.At(h.Parts[0], c.Inner); }
    public static int OfAGivenList(List<Item> l, int x) { if (l.Count == 0) return -1; var c = new Item { X = x }; return Looks.At(l[0], c); }
    public static int OfACopy(List<Item> l, int x) { if (l.Count == 0) return -1; var h = new List<Item>(l); var c = new Item { X = x }; return Looks.At(h[0], c); }
}

internal interface INumbered { int X { get; } }
internal sealed record HasANumber(int X) : INumbered;
internal sealed record Other(int X);

/// <summary>A list of a class and one of an interface can be one list.</summary>
internal static class BehindInterfaces
{
    public static int OfAList(List<HasANumber> a, IReadOnlyList<INumbered> b) { a.Add(new HasANumber(99)); return b.Count; }
    public static int OfAnotherClass(List<Other> a, IReadOnlyList<INumbered> b) { a.Add(new Other(99)); return b.Count; }
}

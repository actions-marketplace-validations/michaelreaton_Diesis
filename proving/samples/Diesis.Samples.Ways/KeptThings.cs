// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;

namespace Diesis.Samples.Ways;

/// <summary>Has an array that it is given, or a copy of it.</summary>
internal sealed class Bag
{
    public int[] Items;
    public int Number;

    public Bag() { Items = new int[1]; }
    public Bag(int[] items) { Items = items; }
    public Bag(int[] items, int number) : this(items) { Number = number; }
    public Bag(int[] items, bool isCopy) { Items = new int[items.Length]; for (int i = 0; i < items.Length; i++) Items[i] = items[i]; Number = isCopy ? 1 : 0; }
    // Written before and after it is kept, by each of its names.
    public Bag(int[] items, byte first) { items[0] = first; Items = items; }
    public Bag(int[] items, sbyte first) { Items = items; items[0] = first; }
    public Bag(int[] items, short first) { Items = items; Items[0] = first; }
    public Bag(int[] items, long number) { Items = items; if (number > 1) Items = new int[2]; }
    public Bag(int[] items, char number) { Items = new int[2]; if (number > 1) Items = items; }
    public Bag(int[] items, uint number) { Items = items; Number = Sum(Items); }
    public Bag(int[] items, ulong number) { Items = items; SetFirst(3); }

    public int[] Held => Items;
    public int[] Prop { get => Items; set => Items = value; }
    public int First() => Items.Length > 0 ? Items[0] : -1;
    public void SetFirst(int to) { if (Items.Length > 0) Items[0] = to; }
    public void Set(int[] items) { Items = items; }
    public void SetIf(int[] items, bool isSet) { if (isSet) Items = items; }
    public void SetTwice(int[] items) { Items = new int[3]; Items = items; }
    public void SetThenDrop(int[] items) { Items = items; Items = new int[3]; }
    public int SetAndCount(int[] items) { Items = items; return items.Length; }
    public Bag With(int[] items) { Items = items; return this; }
    public int[] SetAndGive(int[] items) { Items = items; return items; }
    public int[] Swap(int[] items) { int[] old = Items; Items = items; return old; }
    public static Bag Of(int[] items) => new(items);
    public void SetOrFail(int[] items, int n) { Items = items; if (n > 1) throw new InvalidOperationException(); }
    public void FailOrSet(int[] items, int n) { if (n > 1) throw new InvalidOperationException(); Items = items; }
    public Bag(int[] items, double fails) { Items = items; if (items.Length > 2) throw new InvalidOperationException(); }
    public static void Hand(Bag to, int[] items) { to.Items = items; }
    public static void HandToBoth(Bag to, Bag also, int[] items) { to.Items = items; also.Items = items; }
    public static void HandOver(Bag from, Bag to) { to.Items = from.Items; }
    private static int Sum(int[] items) { int sum = 0; foreach (int item in items) sum += item; return sum; }
}

internal class LowBag(int[] items) { public int[] Items = items; }

internal sealed class HighBag(int[] items, int number) : LowBag(items) { public int Number = number; }

internal sealed class BothBag(int[] items, int number) : LowBag(items) { public int[] Mine = items; public int Number = number; }

internal sealed class TwoBags(int[] a, int[] b) { public int[] A = a; public int[] B = b; public void BothAreB() { A = B; } }

internal sealed class MaybeBag
{
    public int[]? Items;
    public int Number;

    public MaybeBag() { }
    public MaybeBag(int[]? items) { Items = items; }
    public MaybeBag(int[]? items, int number) : this(items) { Number = number; }

    public void Set(int[]? items) { Items = items; }
    public void SetOrNew(int[]? items) { Items = items ?? new int[1]; }
}

internal sealed class MaybeHolder(MaybeBag? bag) { public MaybeBag? In = bag; }

/// <summary>What is kept here is an object, or nothing.</summary>
internal static class KeptObjectOrNull
{
    public static bool IsNull(Bag? bag) { var h = new BagOrNull(bag); return h.In is null; }
    public static bool IsNullAfterACall(Bag? bag) { var h = new BagOrNull(null); h.Put(bag); return h.In is null; }
    public static int First(Bag? bag) { var h = new BagOrNull(bag); return h.In is { } one ? one.Number : -1; }
    public static int Written(Bag? bag, int n) { var h = new BagOrNull(bag); if (bag is not null) bag.Number = n; return h.In is { } one ? one.Number : -1; }
    public static int Made(int n) { Bag? bag = n > 1 ? new Bag() : null; var h = new BagOrNull(bag); if (bag is not null) bag.Number = n; return h.In is { } one ? one.Number : -1; }
    public static int InTwo(Bag? one, Bag? other) { var h = new BagOrNull(one); var g = new BagOrNull(other); return (h.In is null ? 1 : 0) + (g.In is null ? 2 : 0); }
}

internal sealed class BagOrNull(Bag? bag) { public Bag? In = bag; public void Put(Bag? bag) => In = bag; }

internal sealed class SureBag { public int[] Items; public SureBag(int[]? items) { Items = items ?? throw new ArgumentNullException(nameof(items)); } }

internal sealed record RecBag(int[] Items, int Number);

/// <summary>Another class can have methods of its own in place of these, so what is kept depends on the class of the object.</summary>
internal class OpenBag { public int[] Items = new int[1]; public virtual void Put(int[] items) { Items = items; } public virtual void SetFirst(int to) { if (Items.Length > 0) Items[0] = to; } }

internal sealed class CopyingBag : OpenBag { public override void Put(int[] items) { Items = new int[items.Length]; for (int i = 0; i < items.Length; i++) Items[i] = items[i]; } public override void SetFirst(int to) { if (Items.Length > 0) Items[0] = to + 1; } }

internal sealed class OpenBagHolder(OpenBag bag) { public OpenBag In = bag; }

internal sealed class BagHolder { public Bag In = new(); public void Put(Bag bag) => In = bag; }

internal static class Bags
{
    public static void Write(int[] items) { if (items.Length > 0) items[0] = 77; }
    public static int WriteAndSee(int[] items, Bag bag) { if (items.Length > 0) items[0] = 78; return bag.First(); }
    public static int SeeBoth(int[] items, Bag bag) => bag.First() + items.Length;
    public static void Fail(int n) { if (n > 1) throw new InvalidOperationException(); }
}

internal struct PartBag { public int[] Items; public int Number; }

internal sealed class HasPartBag { public PartBag Part; public int[] Items = new int[1]; }

internal static class BagOfATable { private static readonly int[] Table = [1, 2]; internal static readonly Bag Its = new(Table); public static int Both() => Its.First() + Table[1]; }

internal static class TwoTables { private static readonly int[] Table = [1, 2]; internal static readonly int[] Same = Table; public static int Both() => Same[0] + Table[1]; }

/// <summary>Ways to keep an array that no combination of the table has: within one object, over a <c>try</c>, from and into a struct, from a static field or a list, and in a method that calls itself.</summary>
internal static class OddBags
{
    private static readonly int[] Table = [1, 2];

    // ---- two fields of one object ----
    public static int OwnFields(TwoBags of, int n) { if (of.B.Length < 1) return -1; of.A = of.B; of.B[0] = n; return of.A[0]; }
    public static int OwnFieldsRead(TwoBags of) { of.A = of.B; return of.A.Length + of.B.Length; }
    public static void OwnFieldsOnly(TwoBags of) { of.A = of.B; }
    public static int OwnFieldsMade(int n) { var of = new TwoBags([n, 2], [3, 4]); of.A = of.B; of.B[0] = 9; return of.A[0]; }
    public static int OwnFieldsMadeRead(int n) { var of = new TwoBags([n, 2], [3, n]); of.A = of.B; return of.A[0] + of.B[1]; }
    public static int OwnFieldsByAMethod(int n) { var of = new TwoBags([n, 2], [3, 4]); of.BothAreB(); of.B[0] = 9; return of.A[0]; }
    public static int OwnFieldsByAMethodGiven(TwoBags of, int n) { if (of.B.Length < 1) return -1; of.BothAreB(); of.B[0] = n; return of.A[0]; }
    public static int OwnFieldsThenKept(int n) { var of = new TwoBags([n, 2], [3, 4]); of.A = of.B; var k = new Bag(of.A); of.B[0] = 9; return k.First(); }

    // ---- over a try ----
    public static int InATry(Bag to, int[] items, int n) { try { to.Items = items; Bags.Fail(n); to.Items = new int[1]; } catch (InvalidOperationException) { } return to.Items.Length; }
    public static int InATryMade(int n) { int[] a = [n, 2]; var k = new Bag(); try { k.Items = a; Bags.Fail(n); } catch (InvalidOperationException) { a[0] = 5; } return k.First(); }
    public static int InATryGiven(int[] a, int n) { var k = new Bag(); try { k.Items = a; Bags.Fail(n); } catch (InvalidOperationException) { return k.First(); } return k.Items.Length + a.Length; }
    public static int InATryCaught(int[] a, int n) { var k = new Bag(); try { Bags.Fail(n); k.Items = a; } catch (InvalidOperationException) { return k.First() + a.Length; } return k.First(); }
    public static int InACatch(int[] a, int n) { var k = new Bag(); try { Bags.Fail(n); } catch (InvalidOperationException) { k.Items = a; } return k.First() + a.Length; }

    // ---- static fields ----
    public static int OfAStaticField(int n) { var k = new Bag(Table); return k.First() + n; }
    public static int OfAStaticFieldBeside(int n) { var k = new Bag(Table); return k.First() + Table[1] + n; }
    public static int OfAStaticFieldWritten(int n) { var k = new Bag(Table); k.Items[0] = n; return Table[0]; }
    public static int InAStaticField(int n) => BagOfATable.Its.First() + n;
    public static int TwoStaticFields(int n) => TwoTables.Same[0] + n;

    // ---- from and into a struct ----
    public static void FromAStruct(PartBag part, Bag to) { to.Items = part.Items; }
    public static int FromAStructRead(PartBag part) { var k = new Bag(part.Items); return k.First() + part.Items.Length; }
    public static int FromAStructWritten(PartBag part, int n) { if (part.Items.Length < 1) return -1; var k = new Bag(part.Items); part.Items[0] = n; return k.First(); }
    public static int FromAStructCopied(PartBag part, int n) { if (part.Items.Length < 1) return -1; PartBag copy = part; var k = new Bag(copy.Items); part.Items[0] = n; return k.First(); }
    public static int IntoAStruct(int[] items) { var part = new PartBag { Items = items, Number = 1 }; return part.Items.Length + items.Length; }
    public static int IntoAStructWritten(int n) { int[] a = [n, 2]; var part = new PartBag { Items = a, Number = 1 }; a[0] = 9; return part.Items[0]; }
    public static void IntoAStructOfTheCaller(ref PartBag part, int[] items) { part.Items = items; }
    public static void IntoAPart(HasPartBag of, int[] items) { of.Part.Items = items; }
    public static int IntoAPartWritten(HasPartBag of, int n) { int[] a = [n, 2]; IntoAPart(of, a); a[0] = 9; return of.Part.Items[0]; }
    public static void FromAPart(HasPartBag of, Bag to) { to.Items = of.Part.Items; }
    public static int FromAPartWritten(HasPartBag of, int n) { if (of.Part.Items is null || of.Part.Items.Length < 1) return -1; var k = new Bag(of.Part.Items); of.Part.Items[0] = n; return k.First(); }
    public static void PartIsOwn(HasPartBag of) { of.Part.Items = of.Items; }

    // ---- what was in the field before has a name ----
    public static int OldIsHeld(Bag to, int[] items) { int[] old = to.Items; to.Items = items; return old.Length + to.Items.Length; }
    public static int OldIsHeldMade(int n) { int[] a = [n, 2]; var k = new Bag([5]); int[] old = k.Items; k.Items = a; return old[0] + k.First(); }
    public static int OldIsHeldGiven(int[] items) { var k = new Bag([5]); int[] old = k.Items; k.Items = items; return old[0] + k.First(); }
    public static int OldIsHeldAndWritten(int[] items) { var k = new Bag([5]); int[] old = k.Items; k.Items = items; old[0] = 6; return old[0] + k.First(); }
    public static int OldIsPutBack(int[] items) { var k = new Bag([5]); int[] old = k.Items; k.Items = items; k.Items = old; return k.First() + items.Length; }

    // ---- from a list, and into one ----
    public static int OfAList(List<int[]> all) { if (all.Count < 1) return -1; var k = new Bag(all[0]); return k.First(); }
    public static int OfAListWritten(List<int[]> all, int n) { if (all.Count < 1 || all[0].Length < 1) return -1; var k = new Bag(all[0]); all[0][0] = n; return k.First(); }
    public static int AlsoInAList(int n) { int[] a = [n, 2]; var all = new List<int[]> { a }; var k = new Bag(a); return k.First() + all[0][0]; }
    public static int AlsoInAListGiven(int[] a) { var all = new List<int[]> { a }; var k = new Bag(a); return k.First() + all[0].Length; }
    public static int BagInAList(int[] a, int n) { var all = new List<Bag> { new(a) }; if (a.Length > 0) a[0] = n; return all[0].First(); }
    public static int BagInAListRead(int[] a) { var all = new List<Bag> { new(a) }; return all[0].First() + a.Length; }

    // ---- a copy with the same content is another array ----
    public static void KeptThenSpanned(Bag to, int[] items) { to.Items = items; to.Items = items.AsSpan().ToArray(); }
    public static int KeptThenSpannedWritten(int n) { int[] a = [n, 2]; var k = new Bag(); KeptThenSpanned(k, a); a[0] = 9; return k.First(); }
    public static void NameThenSpanned(Bag to, Bag from) { to.Items = from.Items; from.Items = from.Items.AsSpan().ToArray(); }
    public static int NameThenSpannedWritten(int n) { int[] a = [n, 2]; var from = new Bag(a); var k = new Bag(); NameThenSpanned(k, from); from.Items[0] = 9; return k.First(); }
    public static void CopyThenKeptSpanned(Bag to, int[] items) { to.Items = items.AsSpan().ToArray(); to.Items = items; }
    public static int CopyThenKeptSpannedWritten(int n) { int[] a = [n, 2]; var k = new Bag(); CopyThenKeptSpanned(k, a); a[0] = 9; return k.First(); }
    public static void Detach(Bag of) { of.Items = of.Items.AsSpan().ToArray(); }
    public static void KeptThenDetached(Bag to, int[] items) { to.Items = items; Detach(to); }
    public static int KeptThenDetachedWritten(int n) { int[] a = [n, 2]; var k = new Bag(); KeptThenDetached(k, a); a[0] = 9; return k.First(); }
    public static void NameDetached(Bag to, Bag from) { to.Items = from.Items; Detach(from); }
    public static int NameDetachedWritten(int n) { var from = new Bag([n, 2]); var k = new Bag(); NameDetached(k, from); from.Items[0] = 9; return k.First(); }

    // ---- a method that calls itself ----
    public static int Down(int n) { if ((n & 3) == 0) return 0; int[] a = [n, 2]; var k = new Bag(a); return Down((n & 3) - 1) + k.First() + a[0]; }
    private static int DownPart(PartBag part, int n) { if (n <= 0) { if (part.Items.Length > 0) part.Items[0] = 9; return 0; } var k = new Bag(part.Items); return DownPart(part, n - 1) + k.First(); }
    public static int DownWithAStruct(int n) => DownPart(new PartBag { Items = [n, 2], Number = 1 }, n & 3);
}

// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;

namespace Diesis.Samples;

/// <summary>An object that can change, and one of a class below it.</summary>
internal class Locker(int size)
{
    public int Size = size;
    public virtual int Room(int x) => Size + x;
    public virtual int Name => 1;
    public int RoomTwice(int x) => Room(x) * 2;
    public Locker Itself() => this;
    public int ByAnother(int x) => Of(this, x);
    public void PutInto(List<Locker> all) => all.Add(this);
    public int SizeOf() => Size;
    public virtual int Weight(int x) => Size + x;
    public int OrFail(int x) => x < 0 ? throw Refusal(x) : x;
    private ArgumentException Refusal(int x) => new($"no room: {Weight(x)}");
    private static int Of(Locker locker, int x) => locker.Room(x);
}

internal class DeepLocker(int size) : Locker(size)
{
    public override int Room(int x) => Size * 1000 - x;
    public override int Name => 2;
    public override int Weight(int x) => x < -5 ? throw new NotSupportedException() : Size;
}

internal class LockerKept : Locker
{
    public LockerKept(int size, List<Locker> all) : base(size) => all.Add(this);
}

internal sealed class DeepLockerKept(int size, List<Locker> all) : LockerKept(size, all)
{
    public override int Room(int x) => Size * 1000 - x;
}

internal sealed class DeepLockerAgain(int size) : DeepLocker(size)
{
    public override int Name => 3;
}

/// <summary>Every way on which an object of the class below can come to a call under the name of <see cref="Locker"/>..</summary>
internal static class WaysOfLocker
{
    // ---- made here under the name of the class above ----
    public static int InAVariable(int x) { Locker a = new DeepLocker(x); return a.Room(x); }
    public static int AsTheSame(int x) => ((Locker)new DeepLocker(x)).Room(x);
    public static int OverTwoVariables(int x) { var a = new DeepLocker(x); Locker b = a; Locker c = b; return c.Room(x) + a.Room(1); }
    public static int OnTwoWays(int x) { Locker a = x > 3 ? new DeepLocker(x) : new Locker(x); return a.Room(x); }
    public static int OnTwoWaysTurned(int x) { Locker a = x > 3 ? new Locker(x) : new DeepLocker(x); return a.Room(x); }
    public static int OnTwoWaysAsked(int x) => (x > 3 ? new DeepLocker(x) : new Locker(x)).Room(x);
    public static int OnTwoWaysTwice(int x, bool y) { Locker a = x > 3 ? new DeepLocker(x) : new Locker(x), b = y ? new Locker(1) : new DeepLocker(2); return a.Room(x) + 3 * b.Room(x); }
    public static int OneOfTwoVariables(int x) { Locker a = new DeepLocker(x), b = new Locker(x); return (x > 3 ? a : b).Room(x); }
    public static int ByASwitch(int x) { Locker a = x switch { 0 => new DeepLocker(x), 1 => new Locker(x), 2 => new DeepLocker(5), _ => new Locker(3) }; return a.Room(x); }
    public static int OrNothing(int x) { Locker? a = x > 3 ? new DeepLocker(x) : null; return a?.Room(x) ?? -1; }
    public static int OrAnother(int x) { Locker? a = x > 3 ? new DeepLocker(x) : null; return (a ?? new Locker(x)).Room(x); }
    public static int FilledLater(int x) { Locker? a = null; if (x > 3) a = new Locker(x); a ??= new DeepLocker(x); return a.Room(x); }
    public static int Swapped(int x) { Locker a = new DeepLocker(x), b = new Locker(x); if (x > 3) (a, b) = (b, a); return a.Room(x) + 3 * b.Room(1); }
    public static int InALoop(int x) { Locker a = new DeepLocker(x); int all = 0; for (int i = 0; i < (x & 7); i++) all += a.Room(i); return all; }
    public static int ReplacedInALoop(int x) { Locker a = new Locker(x); int all = 0; for (int i = 0; i < (x & 7); i++) { all += a.Room(i); a = new DeepLocker(i); } return all; }
    public static int SwappedInALoop(int x) { Locker a = new Locker(x), b = new DeepLocker(x); for (int i = 0; i < (x & 7); i++) (a, b) = (b, a); return a.Room(x); }
    public static int LeftByGoto(int x) { Locker a = new Locker(x); for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) { if (i * j == x) goto after; if (i + j == x) { a = new DeepLocker(x); goto after; } } a = new Locker(1); after: return a.Room(x); }
    public static int IntoALoop(int x) { Locker a = new DeepLocker(x); int all = 0, i = 0; if (x > 3) goto inside; again: all += a.Room(i); a = new Locker(i); inside: i++; if (i < 4) goto again; return all; }
    public static int AfterATry(int x) { Locker a = new Locker(x); try { a = new DeepLocker(x); if (x == 0) throw new InvalidOperationException(); } catch (InvalidOperationException) { return a.Room(7); } return a.Room(x); }
    public static int InAFinally(int x) { Locker a = new Locker(x); int seen = 0; try { if (x > 3) a = new DeepLocker(x); } finally { seen = a.Room(x); } return seen; }

    // ---- through something that keeps it ----
    public static int ByAField(int x) { var h = new Holder { Kept = new DeepLocker(x) }; return h.Kept.Room(x); }
    public static int ByAFieldReplaced(int x) { var h = new Holder { Kept = new Locker(x) }; h.Kept = new DeepLocker(x); return h.Kept.Room(x); }
    public static int ByAConstructor(int x) => new Taker(new DeepLocker(x)).Ask(x);
    public static int ByARecord(int x) => new Note(new DeepLocker(x), 1).Kept.Room(x);
    public static int ByARecordChanged(int x) => (new Note(new Locker(x), 1) with { Kept = new DeepLocker(x) }).Kept.Room(x);
    public static int ByARecordTakenApart(int x) { (Locker a, int y) = new Note(new DeepLocker(x), 1); return a.Room(y); }
    public static int ByAStruct(int x) { var h = new Small { Kept = new DeepLocker(x) }; return h.Kept.Room(x); }
    public static int ByAStructThatMayBeNone(int x) { Small? h = x > 3 ? new Small { Kept = new DeepLocker(x) } : null; return h is { } there ? there.Kept.Room(x) : -1; }
    public static int ByATuple(int x) { (Locker A, int B) t = (new DeepLocker(x), x); return t.A.Room(t.B); }
    public static int ByAnArray(int x) { Locker[] all = [new DeepLocker(x), new Locker(x)]; return all[0].Room(x) + 3 * all[1].Room(x); }
    public static int ByAnArrayAtAPlace(int x) { Locker[] all = [new DeepLocker(x), new Locker(x)]; return all[x & 1].Room(x); }
    public static int WrittenIntoAnArray(int x) { var all = new Locker[2]; all[0] = new DeepLocker(x); return all[0].Room(x); }
    public static int ByAList(int x) { var all = new List<Locker> { new DeepLocker(x) }; return all[0].Room(x); }
    public static int ByAListWalked(int x) { var all = new List<Locker> { new DeepLocker(x), new Locker(x) }; int sum = 0; foreach (Locker a in all) sum += a.Room(x); return sum; }
    public static int ByAListOfTheExactClass(int x) { var all = new List<DeepLocker> { new(x) }; Locker a = all[0]; return a.Room(x); }
    public static int ByASpan(int x) { ReadOnlySpan<Locker> all = [new DeepLocker(x), new Locker(x)]; return all[0].Room(x); }
    public static int ByABox(int x) => new Box<Locker>(new DeepLocker(x)).Thing.Room(x);
    public static int ByABoxOfTheExactClass(int x) { Locker a = new Box<DeepLocker>(new DeepLocker(x)).Thing; return a.Room(x); }

    // ---- through a method ----
    public static int ByAParameter(int x) => Ask(new DeepLocker(x), x);
    public static int ByAParameterTwice(int x) => AskOver(new DeepLocker(x), x);
    public static int ByAParameterAsAnother(int x) => AskBoth(new DeepLocker(x), new Locker(x), x);
    public static int ByAnotherParameter(int x) => AskBoth(new Locker(x), new DeepLocker(x), x);
    public static int ByAParameterThatMayBeNull(int x) => AskIfThere(x > 3 ? new DeepLocker(x) : null, x);
    public static int ByAResult(int x) => Give(x).Room(x);
    public static int ByAResultOfTwo(int x) => GiveOne(x).Room(x);
    public static int ByAResultThatMayBeNull(int x) => GiveOrNot(x)?.Room(x) ?? -1;
    public static int ByAResultOfTheExactClass(int x) { Locker a = GiveExact(x); return a.Room(x); }
    public static int ByAResultInAList(int x) => GiveAList(x)[0].Room(x);
    public static int ByAResultInAnArray(int x) => GiveAnArray(x)[0].Room(x);
    public static int ByAResultInATuple(int x) => GiveATuple(x).A.Room(x);
    public static int BackFromAMethod(int x) => Back(new DeepLocker(x)).Room(x);
    public static int BackFromAGenericMethod(int x) => BackOf<Locker>(new DeepLocker(x)).Room(x);
    public static int BackFromAGenericMethodOfTheExactClass(int x) { Locker a = BackOf(new DeepLocker(x)); return a.Room(x); }
    public static int ByAnOut(int x) { GiveOut(x, out Locker a); return a.Room(x); }
    public static int ByARef(int x) { Locker a = new Locker(x); Replace(ref a, x); return a.Room(x); }
    public static int ByAnIn(int x) { Locker a = new DeepLocker(x); return AskIn(in a, x); }
    public static int ByParams(int x) => AskAll(new DeepLocker(x), new Locker(x));
    public static int ByAGenericMethod(int x) => AskAny(new DeepLocker(x), x);
    public static int ByAGenericMethodAsAbove(int x) => AskAny<Locker>(new DeepLocker(x), x);
    public static int ByItsOwnMethod(int x) { Locker a = new DeepLocker(x); return a.RoomTwice(x); }
    public static int ByItsOwnMethodDirectly(int x) => new DeepLocker(x).RoomTwice(x);
    public static int ByItsOwnMethodThatGivesIt(int x) { Locker a = new DeepLocker(x); return a.Itself().Room(x); }
    public static int ByItsOwnMethodThatHandsItOn(int x) => new DeepLocker(x).ByAnother(x);
    public static int ByItsOwnProperty(int x) { Locker a = new DeepLocker(x); return a.Name; }
    public static int BelowTheClassBelow(int x) { Locker a = new DeepLockerAgain(x); return a.Room(x) + a.Name; }

    public static int KeptInAListByAMethod(int x) { var all = new List<Locker>(); Put(all, new DeepLocker(x)); return all[0].Room(x); }
    public static int KeptInAListByItsOwnMethod(int x) { var all = new List<Locker>(); new DeepLocker(x).PutInto(all); return all[0].Room(x); }
    public static int KeptInAListOfTheCaller(List<Locker> all, int x) { new DeepLocker(x).PutInto(all); return all[^1].Room(x); }
    public static int KeptInAListBesideAGivenOne(List<Locker> all, Locker a, int x) { Put(all, new DeepLocker(x)); return all[^1].Room(x) + a.Room(x); }
    public static int InAnExactListAsAbove(int x) { IReadOnlyList<Locker> all = x > 3 ? new List<DeepLocker> { new(x) } : new List<Locker> { new(x) }; return all[0].Room(x); }
    public static int InAnExactListWalked(int x) { IEnumerable<Locker> all = new List<DeepLocker> { new(x) }; int sum = 0; foreach (Locker a in all) sum += a.Room(x); return sum; }
    public static int InAnExactArrayAsAbove(int x) { Locker[] all = new List<DeepLocker> { new(x) }.ToArray(); return all[0].Room(x); }
    public static int InAnExactListHandedOver(int x) => AskFirst(new List<DeepLocker> { new(x) });
    public static int InAnExactListSummed(int x) => new List<DeepLocker> { new(x) }.Sum(static (Locker a) => a.Room(1));
    public static int AddedToAList(int x) { var all = new List<Locker>(); all.AddRange(new List<DeepLocker> { new(x) }); return all[0].Room(x); }
    public static int ReadOnlyBesideAGivenOne(Locker a, int x) => new DeepLocker(x).SizeOf() + a.Room(x);
    public static int GivenBesideOneOfTheClassBelow(Locker a, DeepLocker b, int x) => b.SizeOf() + a.Room(x);

    public static int KeptByItsConstructor(int x) { var all = new List<Locker>(); _ = new LockerKept(x, all); return all[0].Room(x); }
    public static int KeptByTheConstructorAbove(int x) { var all = new List<Locker>(); _ = new DeepLockerKept(x, all); return all[0].Room(x); }

    // ---- through a function ----
    public static int ByAFunction(int x) { Func<Locker, int> f = a => a.Room(x); return f(new DeepLocker(x)); }
    public static int ByAFunctionHandedOver(int x) => Apply(static (a, y) => a.Room(y), new DeepLocker(x), x);
    public static int ByAFunctionThatHasIt(int x) { Locker a = new DeepLocker(x); Func<int, int> f = y => a.Room(y); return f(x); }
    public static int ByAFunctionThatGivesIt(int x) { Func<int, Locker> f = y => new DeepLocker(y); return f(x).Room(x); }
    public static int ByAFunctionOfTwo(int x) { Func<Locker, int> f = x > 3 ? a => a.Room(1) : a => a.Name; return f(new DeepLocker(x)); }
    public static int ByALocalFunction(int x) { Locker a = new DeepLocker(x); return Inner(2); int Inner(int y) => a.Room(y) + x; }
    public static int BySum(int x) { var all = new List<Locker> { new DeepLocker(x), new Locker(x) }; return all.Sum(static a => a.Room(1)); }
    public static int ByWhere(int x) { Locker[] all = [new DeepLocker(x), new Locker(x)]; return all.Where(static a => a.Room(0) > 5).Count(); }
    public static int BySelect(int x) { int[] all = [x, 2]; return all.Select(static y => (Locker)new DeepLocker(y)).Sum(static a => a.Room(1)); }
    public static int ByFirst(int x) { Locker[] all = [new DeepLocker(x), new Locker(x)]; return all.First().Room(x); }
    public static bool ByAny(int x) { Locker[] all = [new DeepLocker(x), new Locker(x)]; return all.Any(a => a.Room(1) == x); }

    // ---- given ----
    public static int Given(Locker a, int x) => a.Room(x);
    public static int GivenAsTheClassBelow(DeepLocker a, int x) => ((Locker)a).Room(x);
    public static int GivenOrNew(Locker a, int x) => (x > 3 ? a : new DeepLocker(x)).Room(x);
    public static int GivenOrNewAbove(Locker a, int x) => (x > 3 ? a : new Locker(x)).Room(x);
    public static int OneOfTwoGiven(Locker a, Locker b, int x) => (x > 3 ? a : b).Room(x);
    public static int OneOfTwoClassesGiven(Locker a, DeepLocker b, int x) => (x > 3 ? a : b).Room(x);
    public static int GivenThatMayBeNull(Locker? a, int x) => a?.Room(x) ?? -1;
    public static int GivenThatMayBeNullWithoutAsking(Locker? a, int x) => a!.Room(x);
    public static int GivenInAnArray(Locker[] all, int x) => all.Length > 0 ? all[0].Room(x) : -1;
    public static int GivenInAnArrayWalked(Locker[] all) { int sum = 0; foreach (Locker a in all) sum += a.Room(1); return sum; }
    public static int GivenInAList(List<Locker> all, int x) => all.Count > 0 ? all[0].Room(x) : -1;
    public static int GivenInAnObject(Holder h, int x) => h.Kept.Room(x);
    public static int GivenInAnObjectThatAsks(Taker h, int x) => h.Ask(x);
    public static int GivenInAStruct(Small h, int x) => h.Kept.Room(x);
    public static int GivenInARecord(Note h, int x) => h.Kept.Room(x);
    public static int GivenInATuple((Locker A, int B) t) => t.A.Room(t.B);
    public static int GivenInABox(Box<Locker> h, int x) => h.Thing.Room(x);
    public static int GivenAndSummed(List<Locker> all) => all.Sum(static a => a.Room(1));
    public static int GivenAndSelected(Locker[] all) => all.Select(static a => a.Room(2)).Sum(static y => y ^ 1);
    public static int GivenAndCounted(Locker[] all, int x) => all.Count(a => a.Room(1) > x);
    public static int GivenAndFirst(Locker[] all) => all.Length > 0 ? all.First().Room(1) : -1;
    public static int GivenToAFunction(Locker a, int x) { Func<Locker, int> f = b => b.Room(x); return f(a); }
    public static int GivenInAFunction(Locker a, int x) { Func<int, int> f = y => a.Room(y); return f(x); }
    public static int GivenToAMethod(Locker a, int x) => AskOver(a, x);
    public static int GivenAndBack(Locker a, int x) => Back(a).Room(x);
    public static int GivenAndItself(Locker a, int x) => a.Itself().Room(x);
    public static int GivenByRef(ref Locker a, int x) => a.Room(x);
    public static int GivenAndItsOwnMethod(Locker a, int x) => a.RoomTwice(x);
    public static int GivenAndHandedOn(Locker a, int x) => a.ByAnother(x);
    public static int GivenInALoopLeftByGoto(Locker a, int x) { for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) if (i * j == x) goto after; return 1; after: return a.Room(x); }
    public static int GivenInAGenericMethod(Locker a, int x) => AskAny(a, x);
    public static int GivenAndOnlyRead(Locker a, int x) => a.Size + x;

    // ---- tested for the class ----
    public static int TestedAndAsked(object? o, int x) => o is Locker a ? a.Room(x) : -1;
    public static int TestedForNullToo(object? o, int x) => o is null ? -2 : o is Locker a ? a.Room(x) : -1;
    public static int TestedAndRead(object? o) => o is Locker a ? a.Size : -1;
    public static int TestedAndHandedOn(object? o, int x) => o is Locker a ? AskOver(a, x) : -1;
    public static int TestedAndItsOwnMethod(object? o, int x) => o is Locker a ? a.RoomTwice(x) : -1;
    public static int TestedAndBack(object? o, int x) => o is Locker a ? Back(a).Room(x) : -1;
    public static int MadeAndTested(int x) { Locker a = new DeepLocker(x); return TestedAndAsked(a, x); }
    public static int MadeAndTestedForNullToo(int x) => TestedForNullToo(new DeepLocker(x), x);
    public static int MadeAndTestedAndRead(int x) => TestedAndRead(new DeepLocker(x));
    public static int MadeOfTheClassAndTested(int x) => TestedAndAsked(new Locker(x), x);
    public static int MadeAndBackFromATest(int x) => WhenLocker(new DeepLocker(x))?.Room(x) ?? -1;
    public static int GivenAndTested(Locker a, int x) => TestedAndAsked(a, x);
    public static int GivenBelowAndTested(DeepLocker a, int x) => TestedAndAsked(a, x);
    public static int GivenAndBackFromATest(Locker a, int x) => WhenLocker(a)?.Room(x) ?? -1;
    private static Locker? WhenLocker(object? o) => o as Locker;

    // ---- in a message of an exception. The class below throws another one while the message is made ----
    public static int InAMessage(Locker a, int x) { if (x < 0) throw new ArgumentException($"no room: {a.Weight(x)}"); return x; }
    public static int InAMessageOfOneMade(int x) { Locker a = new DeepLocker(x); if (x < 0) throw new ArgumentException($"no room: {a.Weight(x)}"); return x; }
    public static int InAMessageOfAMethod(Locker a, int x) => x < 0 ? throw NoRoom(a, x) : x;
    public static int InAMessageOfAMethodForOneMade(int x) => x < 0 ? throw NoRoom(new DeepLocker(x), x) : x;
    public static int InAMessageOfItsOwnMethod(Locker a, int x) => a.OrFail(x);
    public static int InAMessageOfItsOwnMethodForOneMade(int x) => new DeepLocker(x).OrFail(x);
    private static ArgumentException NoRoom(Locker a, int x) => new($"no room: {a.Weight(x)}");

    // ---- given back and changed ----
    public static int GivenBackAndChanged(Locker a, int x) { Back(a).Size++; return a.Itself().Room(x) + a.Size; }
    public static int GivenBelowBackAndChanged(DeepLocker a, int x) { Locker b = Back(a); b.Size++; return b.Room(x) + a.Size; }
    public static int GivenBelowAndItselfChanged(DeepLocker a, int x) { a.Itself().Size++; return a.Itself().Room(x); }
    public static int MadeBackAndChanged(int x) { var a = new DeepLocker(x); Back(a).Size++; return Back(a).Room(x); }
    public static int MadeOfTheClassBackAndChanged(int x) { var a = new Locker(x); Back(a).Size++; return Back(a).Room(x) + a.Size; }

    // ---- helpers ----
    private static int Ask(Locker a, int x) => a.Room(x);
    public static int AskFirst(IReadOnlyList<Locker> all) => all[0].Room(1);
    private static void Put(List<Locker> all, Locker a) => all.Add(a);
    private static int AskOver(Locker a, int x) => Ask(a, x) + 1;
    private static int AskBoth(Locker a, Locker b, int x) => a.Room(x) + b.Size;
    private static int AskIfThere(Locker? a, int x) => a is null ? -1 : a.Room(x);
    private static int AskIn(in Locker a, int x) => a.Room(x);
    private static int AskAll(params Locker[] all) => all[0].Room(1);
    private static int AskAny<T>(T a, int x) where T : Locker => a.Room(x);
    public static Locker Give(int x) => new DeepLocker(x);
    private static Locker GiveOne(int x) => x > 3 ? new DeepLocker(x) : new Locker(x);
    public static Locker? GiveOrNot(int x) => x > 3 ? new DeepLocker(x) : null;
    private static DeepLocker GiveExact(int x) => new(x);
    private static List<Locker> GiveAList(int x) => [new DeepLocker(x)];
    private static Locker[] GiveAnArray(int x) => [new DeepLocker(x)];
    private static (Locker A, int B) GiveATuple(int x) => (new DeepLocker(x), x);
    private static Locker Back(Locker a) => a;
    private static T BackOf<T>(T a) => a;
    private static void GiveOut(int x, out Locker a) => a = new DeepLocker(x);
    private static void Replace(ref Locker a, int x) => a = new DeepLocker(x);
    private static int Apply(Func<Locker, int, int> f, Locker a, int x) => f(a, x);

    internal sealed class Holder { public Locker Kept = new(1); }
    internal sealed class Taker(Locker kept) { public int Ask(int x) => kept.Room(x); }
    internal struct Small { public Locker Kept; }
    internal sealed record Note(Locker Kept, int Number);
    internal sealed class Box<T>(T thing) { public readonly T Thing = thing; }
}

/// <summary>An object that nothing can change, and one of a class below it.</summary>
internal class Stone(int size)
{
    public int Size { get; } = size;
    public virtual int Room(int x) => Size + x;
    public virtual int Name => 1;
    public int RoomTwice(int x) => Room(x) * 2;
    public Stone Itself() => this;
    public int ByAnother(int x) => Of(this, x);
    public void PutInto(List<Stone> all) => all.Add(this);
    public int SizeOf() => Size;
    public virtual int Weight(int x) => Size + x;
    public int OrFail(int x) => x < 0 ? throw Refusal(x) : x;
    private ArgumentException Refusal(int x) => new($"no room: {Weight(x)}");
    private static int Of(Stone stone, int x) => stone.Room(x);
}

internal class RareStone(int size) : Stone(size)
{
    public override int Room(int x) => Size * 1000 - x;
    public override int Name => 2;
    public override int Weight(int x) => x < -5 ? throw new NotSupportedException() : Size;
}

internal class StoneKept : Stone
{
    public StoneKept(int size, List<Stone> all) : base(size) => all.Add(this);
}

internal sealed class RareStoneKept(int size, List<Stone> all) : StoneKept(size, all)
{
    public override int Room(int x) => Size * 1000 - x;
}

internal sealed class RareStoneAgain(int size) : RareStone(size)
{
    public override int Name => 3;
}

/// <summary>Every way on which an object of the class below can come to a call under the name of <see cref="Stone"/>..</summary>
internal static class WaysOfStone
{
    // ---- made here under the name of the class above ----
    public static int InAVariable(int x) { Stone a = new RareStone(x); return a.Room(x); }
    public static int AsTheSame(int x) => ((Stone)new RareStone(x)).Room(x);
    public static int OverTwoVariables(int x) { var a = new RareStone(x); Stone b = a; Stone c = b; return c.Room(x) + a.Room(1); }
    public static int OnTwoWays(int x) { Stone a = x > 3 ? new RareStone(x) : new Stone(x); return a.Room(x); }
    public static int OnTwoWaysTurned(int x) { Stone a = x > 3 ? new Stone(x) : new RareStone(x); return a.Room(x); }
    public static int OnTwoWaysAsked(int x) => (x > 3 ? new RareStone(x) : new Stone(x)).Room(x);
    public static int OnTwoWaysTwice(int x, bool y) { Stone a = x > 3 ? new RareStone(x) : new Stone(x), b = y ? new Stone(1) : new RareStone(2); return a.Room(x) + 3 * b.Room(x); }
    public static int OneOfTwoVariables(int x) { Stone a = new RareStone(x), b = new Stone(x); return (x > 3 ? a : b).Room(x); }
    public static int ByASwitch(int x) { Stone a = x switch { 0 => new RareStone(x), 1 => new Stone(x), 2 => new RareStone(5), _ => new Stone(3) }; return a.Room(x); }
    public static int OrNothing(int x) { Stone? a = x > 3 ? new RareStone(x) : null; return a?.Room(x) ?? -1; }
    public static int OrAnother(int x) { Stone? a = x > 3 ? new RareStone(x) : null; return (a ?? new Stone(x)).Room(x); }
    public static int FilledLater(int x) { Stone? a = null; if (x > 3) a = new Stone(x); a ??= new RareStone(x); return a.Room(x); }
    public static int Swapped(int x) { Stone a = new RareStone(x), b = new Stone(x); if (x > 3) (a, b) = (b, a); return a.Room(x) + 3 * b.Room(1); }
    public static int InALoop(int x) { Stone a = new RareStone(x); int all = 0; for (int i = 0; i < (x & 7); i++) all += a.Room(i); return all; }
    public static int ReplacedInALoop(int x) { Stone a = new Stone(x); int all = 0; for (int i = 0; i < (x & 7); i++) { all += a.Room(i); a = new RareStone(i); } return all; }
    public static int SwappedInALoop(int x) { Stone a = new Stone(x), b = new RareStone(x); for (int i = 0; i < (x & 7); i++) (a, b) = (b, a); return a.Room(x); }
    public static int LeftByGoto(int x) { Stone a = new Stone(x); for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) { if (i * j == x) goto after; if (i + j == x) { a = new RareStone(x); goto after; } } a = new Stone(1); after: return a.Room(x); }
    public static int IntoALoop(int x) { Stone a = new RareStone(x); int all = 0, i = 0; if (x > 3) goto inside; again: all += a.Room(i); a = new Stone(i); inside: i++; if (i < 4) goto again; return all; }
    public static int AfterATry(int x) { Stone a = new Stone(x); try { a = new RareStone(x); if (x == 0) throw new InvalidOperationException(); } catch (InvalidOperationException) { return a.Room(7); } return a.Room(x); }
    public static int InAFinally(int x) { Stone a = new Stone(x); int seen = 0; try { if (x > 3) a = new RareStone(x); } finally { seen = a.Room(x); } return seen; }

    // ---- through something that keeps it ----
    public static int ByAField(int x) { var h = new Holder { Kept = new RareStone(x) }; return h.Kept.Room(x); }
    public static int ByAFieldReplaced(int x) { var h = new Holder { Kept = new Stone(x) }; h.Kept = new RareStone(x); return h.Kept.Room(x); }
    public static int ByAConstructor(int x) => new Taker(new RareStone(x)).Ask(x);
    public static int ByARecord(int x) => new Note(new RareStone(x), 1).Kept.Room(x);
    public static int ByARecordChanged(int x) => (new Note(new Stone(x), 1) with { Kept = new RareStone(x) }).Kept.Room(x);
    public static int ByARecordTakenApart(int x) { (Stone a, int y) = new Note(new RareStone(x), 1); return a.Room(y); }
    public static int ByAStruct(int x) { var h = new Small { Kept = new RareStone(x) }; return h.Kept.Room(x); }
    public static int ByAStructThatMayBeNone(int x) { Small? h = x > 3 ? new Small { Kept = new RareStone(x) } : null; return h is { } there ? there.Kept.Room(x) : -1; }
    public static int ByATuple(int x) { (Stone A, int B) t = (new RareStone(x), x); return t.A.Room(t.B); }
    public static int ByAnArray(int x) { Stone[] all = [new RareStone(x), new Stone(x)]; return all[0].Room(x) + 3 * all[1].Room(x); }
    public static int ByAnArrayAtAPlace(int x) { Stone[] all = [new RareStone(x), new Stone(x)]; return all[x & 1].Room(x); }
    public static int WrittenIntoAnArray(int x) { var all = new Stone[2]; all[0] = new RareStone(x); return all[0].Room(x); }
    public static int ByAList(int x) { var all = new List<Stone> { new RareStone(x) }; return all[0].Room(x); }
    public static int ByAListWalked(int x) { var all = new List<Stone> { new RareStone(x), new Stone(x) }; int sum = 0; foreach (Stone a in all) sum += a.Room(x); return sum; }
    public static int ByAListOfTheExactClass(int x) { var all = new List<RareStone> { new(x) }; Stone a = all[0]; return a.Room(x); }
    public static int ByASpan(int x) { ReadOnlySpan<Stone> all = [new RareStone(x), new Stone(x)]; return all[0].Room(x); }
    public static int ByABox(int x) => new Box<Stone>(new RareStone(x)).Thing.Room(x);
    public static int ByABoxOfTheExactClass(int x) { Stone a = new Box<RareStone>(new RareStone(x)).Thing; return a.Room(x); }

    // ---- through a method ----
    public static int ByAParameter(int x) => Ask(new RareStone(x), x);
    public static int ByAParameterTwice(int x) => AskOver(new RareStone(x), x);
    public static int ByAParameterAsAnother(int x) => AskBoth(new RareStone(x), new Stone(x), x);
    public static int ByAnotherParameter(int x) => AskBoth(new Stone(x), new RareStone(x), x);
    public static int ByAParameterThatMayBeNull(int x) => AskIfThere(x > 3 ? new RareStone(x) : null, x);
    public static int ByAResult(int x) => Give(x).Room(x);
    public static int ByAResultOfTwo(int x) => GiveOne(x).Room(x);
    public static int ByAResultThatMayBeNull(int x) => GiveOrNot(x)?.Room(x) ?? -1;
    public static int ByAResultOfTheExactClass(int x) { Stone a = GiveExact(x); return a.Room(x); }
    public static int ByAResultInAList(int x) => GiveAList(x)[0].Room(x);
    public static int ByAResultInAnArray(int x) => GiveAnArray(x)[0].Room(x);
    public static int ByAResultInATuple(int x) => GiveATuple(x).A.Room(x);
    public static int BackFromAMethod(int x) => Back(new RareStone(x)).Room(x);
    public static int BackFromAGenericMethod(int x) => BackOf<Stone>(new RareStone(x)).Room(x);
    public static int BackFromAGenericMethodOfTheExactClass(int x) { Stone a = BackOf(new RareStone(x)); return a.Room(x); }
    public static int ByAnOut(int x) { GiveOut(x, out Stone a); return a.Room(x); }
    public static int ByARef(int x) { Stone a = new Stone(x); Replace(ref a, x); return a.Room(x); }
    public static int ByAnIn(int x) { Stone a = new RareStone(x); return AskIn(in a, x); }
    public static int ByParams(int x) => AskAll(new RareStone(x), new Stone(x));
    public static int ByAGenericMethod(int x) => AskAny(new RareStone(x), x);
    public static int ByAGenericMethodAsAbove(int x) => AskAny<Stone>(new RareStone(x), x);
    public static int ByItsOwnMethod(int x) { Stone a = new RareStone(x); return a.RoomTwice(x); }
    public static int ByItsOwnMethodDirectly(int x) => new RareStone(x).RoomTwice(x);
    public static int ByItsOwnMethodThatGivesIt(int x) { Stone a = new RareStone(x); return a.Itself().Room(x); }
    public static int ByItsOwnMethodThatHandsItOn(int x) => new RareStone(x).ByAnother(x);
    public static int ByItsOwnProperty(int x) { Stone a = new RareStone(x); return a.Name; }
    public static int BelowTheClassBelow(int x) { Stone a = new RareStoneAgain(x); return a.Room(x) + a.Name; }

    public static int KeptInAListByAMethod(int x) { var all = new List<Stone>(); Put(all, new RareStone(x)); return all[0].Room(x); }
    public static int KeptInAListByItsOwnMethod(int x) { var all = new List<Stone>(); new RareStone(x).PutInto(all); return all[0].Room(x); }
    public static int KeptInAListOfTheCaller(List<Stone> all, int x) { new RareStone(x).PutInto(all); return all[^1].Room(x); }
    public static int KeptInAListBesideAGivenOne(List<Stone> all, Stone a, int x) { Put(all, new RareStone(x)); return all[^1].Room(x) + a.Room(x); }
    public static int InAnExactListAsAbove(int x) { IReadOnlyList<Stone> all = x > 3 ? new List<RareStone> { new(x) } : new List<Stone> { new(x) }; return all[0].Room(x); }
    public static int InAnExactListWalked(int x) { IEnumerable<Stone> all = new List<RareStone> { new(x) }; int sum = 0; foreach (Stone a in all) sum += a.Room(x); return sum; }
    public static int InAnExactArrayAsAbove(int x) { Stone[] all = new List<RareStone> { new(x) }.ToArray(); return all[0].Room(x); }
    public static int InAnExactListHandedOver(int x) => AskFirst(new List<RareStone> { new(x) });
    public static int InAnExactListSummed(int x) => new List<RareStone> { new(x) }.Sum(static (Stone a) => a.Room(1));
    public static int AddedToAList(int x) { var all = new List<Stone>(); all.AddRange(new List<RareStone> { new(x) }); return all[0].Room(x); }
    public static int ReadOnlyBesideAGivenOne(Stone a, int x) => new RareStone(x).SizeOf() + a.Room(x);
    public static int GivenBesideOneOfTheClassBelow(Stone a, RareStone b, int x) => b.SizeOf() + a.Room(x);

    public static int KeptByItsConstructor(int x) { var all = new List<Stone>(); _ = new StoneKept(x, all); return all[0].Room(x); }
    public static int KeptByTheConstructorAbove(int x) { var all = new List<Stone>(); _ = new RareStoneKept(x, all); return all[0].Room(x); }

    // ---- through a function ----
    public static int ByAFunction(int x) { Func<Stone, int> f = a => a.Room(x); return f(new RareStone(x)); }
    public static int ByAFunctionHandedOver(int x) => Apply(static (a, y) => a.Room(y), new RareStone(x), x);
    public static int ByAFunctionThatHasIt(int x) { Stone a = new RareStone(x); Func<int, int> f = y => a.Room(y); return f(x); }
    public static int ByAFunctionThatGivesIt(int x) { Func<int, Stone> f = y => new RareStone(y); return f(x).Room(x); }
    public static int ByAFunctionOfTwo(int x) { Func<Stone, int> f = x > 3 ? a => a.Room(1) : a => a.Name; return f(new RareStone(x)); }
    public static int ByALocalFunction(int x) { Stone a = new RareStone(x); return Inner(2); int Inner(int y) => a.Room(y) + x; }
    public static int BySum(int x) { var all = new List<Stone> { new RareStone(x), new Stone(x) }; return all.Sum(static a => a.Room(1)); }
    public static int ByWhere(int x) { Stone[] all = [new RareStone(x), new Stone(x)]; return all.Where(static a => a.Room(0) > 5).Count(); }
    public static int BySelect(int x) { int[] all = [x, 2]; return all.Select(static y => (Stone)new RareStone(y)).Sum(static a => a.Room(1)); }
    public static int ByFirst(int x) { Stone[] all = [new RareStone(x), new Stone(x)]; return all.First().Room(x); }
    public static bool ByAny(int x) { Stone[] all = [new RareStone(x), new Stone(x)]; return all.Any(a => a.Room(1) == x); }

    // ---- given ----
    public static int Given(Stone a, int x) => a.Room(x);
    public static int GivenAsTheClassBelow(RareStone a, int x) => ((Stone)a).Room(x);
    public static int GivenOrNew(Stone a, int x) => (x > 3 ? a : new RareStone(x)).Room(x);
    public static int GivenOrNewAbove(Stone a, int x) => (x > 3 ? a : new Stone(x)).Room(x);
    public static int OneOfTwoGiven(Stone a, Stone b, int x) => (x > 3 ? a : b).Room(x);
    public static int OneOfTwoClassesGiven(Stone a, RareStone b, int x) => (x > 3 ? a : b).Room(x);
    public static int GivenThatMayBeNull(Stone? a, int x) => a?.Room(x) ?? -1;
    public static int GivenThatMayBeNullWithoutAsking(Stone? a, int x) => a!.Room(x);
    public static int GivenInAnArray(Stone[] all, int x) => all.Length > 0 ? all[0].Room(x) : -1;
    public static int GivenInAnArrayWalked(Stone[] all) { int sum = 0; foreach (Stone a in all) sum += a.Room(1); return sum; }
    public static int GivenInAList(List<Stone> all, int x) => all.Count > 0 ? all[0].Room(x) : -1;
    public static int GivenInAnObject(Holder h, int x) => h.Kept.Room(x);
    public static int GivenInAnObjectThatAsks(Taker h, int x) => h.Ask(x);
    public static int GivenInAStruct(Small h, int x) => h.Kept.Room(x);
    public static int GivenInARecord(Note h, int x) => h.Kept.Room(x);
    public static int GivenInATuple((Stone A, int B) t) => t.A.Room(t.B);
    public static int GivenInABox(Box<Stone> h, int x) => h.Thing.Room(x);
    public static int GivenAndSummed(List<Stone> all) => all.Sum(static a => a.Room(1));
    public static int GivenAndSelected(Stone[] all) => all.Select(static a => a.Room(2)).Sum(static y => y ^ 1);
    public static int GivenAndCounted(Stone[] all, int x) => all.Count(a => a.Room(1) > x);
    public static int GivenAndFirst(Stone[] all) => all.Length > 0 ? all.First().Room(1) : -1;
    public static int GivenToAFunction(Stone a, int x) { Func<Stone, int> f = b => b.Room(x); return f(a); }
    public static int GivenInAFunction(Stone a, int x) { Func<int, int> f = y => a.Room(y); return f(x); }
    public static int GivenToAMethod(Stone a, int x) => AskOver(a, x);
    public static int GivenAndBack(Stone a, int x) => Back(a).Room(x);
    public static int GivenAndItself(Stone a, int x) => a.Itself().Room(x);
    public static int GivenByRef(ref Stone a, int x) => a.Room(x);
    public static int GivenAndItsOwnMethod(Stone a, int x) => a.RoomTwice(x);
    public static int GivenAndHandedOn(Stone a, int x) => a.ByAnother(x);
    public static int GivenInALoopLeftByGoto(Stone a, int x) { for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) if (i * j == x) goto after; return 1; after: return a.Room(x); }
    public static int GivenInAGenericMethod(Stone a, int x) => AskAny(a, x);
    public static int GivenAndOnlyRead(Stone a, int x) => a.Size + x;

    // ---- tested for the class ----
    public static int TestedAndAsked(object? o, int x) => o is Stone a ? a.Room(x) : -1;
    public static int TestedForNullToo(object? o, int x) => o is null ? -2 : o is Stone a ? a.Room(x) : -1;
    public static int TestedAndRead(object? o) => o is Stone a ? a.Size : -1;
    public static int TestedAndHandedOn(object? o, int x) => o is Stone a ? AskOver(a, x) : -1;
    public static int TestedAndItsOwnMethod(object? o, int x) => o is Stone a ? a.RoomTwice(x) : -1;
    public static int TestedAndBack(object? o, int x) => o is Stone a ? Back(a).Room(x) : -1;
    public static int MadeAndTested(int x) { Stone a = new RareStone(x); return TestedAndAsked(a, x); }
    public static int MadeAndTestedForNullToo(int x) => TestedForNullToo(new RareStone(x), x);
    public static int MadeAndTestedAndRead(int x) => TestedAndRead(new RareStone(x));
    public static int MadeOfTheClassAndTested(int x) => TestedAndAsked(new Stone(x), x);
    public static int MadeAndBackFromATest(int x) => WhenStone(new RareStone(x))?.Room(x) ?? -1;
    public static int GivenAndTested(Stone a, int x) => TestedAndAsked(a, x);
    public static int GivenBelowAndTested(RareStone a, int x) => TestedAndAsked(a, x);
    public static int GivenAndBackFromATest(Stone a, int x) => WhenStone(a)?.Room(x) ?? -1;
    private static Stone? WhenStone(object? o) => o as Stone;

    // ---- in a message of an exception. The class below throws another one while the message is made ----
    public static int InAMessage(Stone a, int x) { if (x < 0) throw new ArgumentException($"no room: {a.Weight(x)}"); return x; }
    public static int InAMessageOfOneMade(int x) { Stone a = new RareStone(x); if (x < 0) throw new ArgumentException($"no room: {a.Weight(x)}"); return x; }
    public static int InAMessageOfAMethod(Stone a, int x) => x < 0 ? throw NoRoom(a, x) : x;
    public static int InAMessageOfAMethodForOneMade(int x) => x < 0 ? throw NoRoom(new RareStone(x), x) : x;
    public static int InAMessageOfItsOwnMethod(Stone a, int x) => a.OrFail(x);
    public static int InAMessageOfItsOwnMethodForOneMade(int x) => new RareStone(x).OrFail(x);
    private static ArgumentException NoRoom(Stone a, int x) => new($"no room: {a.Weight(x)}");

    // ---- helpers ----
    private static int Ask(Stone a, int x) => a.Room(x);
    public static int AskFirst(IReadOnlyList<Stone> all) => all[0].Room(1);
    private static void Put(List<Stone> all, Stone a) => all.Add(a);
    private static int AskOver(Stone a, int x) => Ask(a, x) + 1;
    private static int AskBoth(Stone a, Stone b, int x) => a.Room(x) + b.Size;
    private static int AskIfThere(Stone? a, int x) => a is null ? -1 : a.Room(x);
    private static int AskIn(in Stone a, int x) => a.Room(x);
    private static int AskAll(params Stone[] all) => all[0].Room(1);
    private static int AskAny<T>(T a, int x) where T : Stone => a.Room(x);
    public static Stone Give(int x) => new RareStone(x);
    private static Stone GiveOne(int x) => x > 3 ? new RareStone(x) : new Stone(x);
    public static Stone? GiveOrNot(int x) => x > 3 ? new RareStone(x) : null;
    private static RareStone GiveExact(int x) => new(x);
    private static List<Stone> GiveAList(int x) => [new RareStone(x)];
    private static Stone[] GiveAnArray(int x) => [new RareStone(x)];
    private static (Stone A, int B) GiveATuple(int x) => (new RareStone(x), x);
    private static Stone Back(Stone a) => a;
    private static T BackOf<T>(T a) => a;
    private static void GiveOut(int x, out Stone a) => a = new RareStone(x);
    private static void Replace(ref Stone a, int x) => a = new RareStone(x);
    private static int Apply(Func<Stone, int, int> f, Stone a, int x) => f(a, x);

    internal sealed class Holder { public Stone Kept = new(1); }
    internal sealed class Taker(Stone kept) { public int Ask(int x) => kept.Room(x); }
    internal struct Small { public Stone Kept; }
    internal sealed record Note(Stone Kept, int Number);
    internal sealed class Box<T>(T thing) { public readonly T Thing = thing; }
}

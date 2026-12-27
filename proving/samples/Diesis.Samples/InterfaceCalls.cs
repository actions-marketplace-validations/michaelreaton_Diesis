// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;

namespace Diesis.Samples;

/// <summary>
/// Calls through an interface, or through a base class, in generic code. The types come to the method in every way that C# has, and many have a second method with the same name and types, which does not
/// fill the place. Each method gives a number of its own, so a test sees which one a model has taken.
/// </summary>
internal static class InterfaceCalls
{
    internal interface IArea { int Of(int x); }
    internal interface IOther { int Of(int x); }
    internal interface IBelow : IArea { int More(int x); }
    internal interface IGeneric<T> { int Of(T x); }
    internal interface IWithCode { int Of(int x) => 1000 + x; }
    internal interface IFillsBelow : IArea { int IArea.Of(int x) => 1100 + x; }
    internal interface IGives<out T> { int Of(int x); }
    internal interface ITakes<in T> { int Of(int x); }
    internal interface IHash { int GetHashCode(); }
    internal interface IHasNumber { int Number { get; } }
    internal interface IMakes<T> where T : IMakes<T> { static abstract int Make(int x); static virtual int Also(int x) => 1200 + x; }
    internal interface IGenericMethod { int Of<T>(int x); }

    // ---- a call for each kind of place ----
    private static int Area<T>(T a, int x) where T : IArea => a.Of(x);
    private static int Other<T>(T a, int x) where T : IOther => a.Of(x);
    private static int Below<T>(T a, int x) where T : IBelow => a.Of(x) + 7 * a.More(x);
    private static int Generic<T, TValue>(T a, TValue x) where T : IGeneric<TValue> => a.Of(x);
    private static int WithCode<T>(T a, int x) where T : IWithCode => a.Of(x);
    private static int Gives<T, TValue>(T a, int x) where T : IGives<TValue> => a.Of(x);
    private static int Takes<T, TValue>(T a, int x) where T : ITakes<TValue> => a.Of(x);
    private static int Hash<T>(T a) where T : IHash => a.GetHashCode();
    private static int HashOfObject<T>(T a) where T : notnull => a.GetHashCode();
    private static int Number<T>(T a) where T : IHasNumber => a.Number;
    private static int Make<T>(int x) where T : IMakes<T> => T.Make(x);
    private static int Also<T>(int x) where T : IMakes<T> => T.Also(x);
    private static int ByMethod<T>(T a, int x) where T : IGenericMethod => a.Of<long>(x);
    private static int OfShape<T>(T a, int x) where T : Shape => a.Of(x);
    private static int MoreOfShape<T>(T a, int x) where T : Shape => a.More(x);
    private static int PlainOfShape<T>(T a, int x) where T : Shape => a.Plain(x);
    private static bool AreEqual<T>(T a, int x) where T : IEquatable<int> => a.Equals(x);
    private static int Compared<T>(T a, int x) where T : IComparable<int> => a.CompareTo(x);
    private static bool ByComparer<T>(T a, T b) => EqualityComparer<T>.Default.Equals(a, b);

    // ---- the class itself ----
    internal sealed class Implicit(int x) : IArea { public readonly int X = x; public int Of(int x) => X * 2 + x; }
    internal sealed class Explicit(int x) : IArea { public readonly int X = x; int IArea.Of(int x) => X * 3 + x; }
    internal sealed class ExplicitAndAlike(int x) : IArea { public readonly int X = x; int IArea.Of(int x) => X * 3 + x; public int Of(int x) => X * 4 + x; }
    internal sealed class ForTwo(int x) : IArea, IOther { public readonly int X = x; public int Of(int x) => X * 5 + x; int IOther.Of(int x) => X * 6 + x; }
    internal sealed class OneForTwo(int x) : IArea, IOther { public readonly int X = x; public int Of(int x) => X * 5 + x; }
    internal sealed class BelowBoth(int x) : IBelow { public readonly int X = x; public int Of(int x) => X * 2 + x; public int More(int x) => X * 3 - x; }
    internal readonly struct ImplicitStruct(int x) : IArea { public readonly int X = x; public int Of(int x) => X * 2 + x; }
    internal readonly struct ExplicitStruct(int x) : IArea { public readonly int X = x; int IArea.Of(int x) => X * 3 + x; public int Of(int x) => X * 4 + x; }
    internal struct ChangingStruct(int x) : IArea { public int X = x; public int Of(int x) => X += x; }
    public static int OfImplicit(Implicit a, int x) => Area(a, x);
    public static int OfExplicit(Explicit a, int x) => Area(a, x);
    public static int OfExplicitAndAlike(ExplicitAndAlike a, int x) => Area(a, x) * 7 + a.Of(x);
    public static int OfForTwo(ForTwo a, int x) => Area(a, x) * 7 + Other(a, x);
    public static int OfOneForTwo(OneForTwo a, int x) => Area(a, x) * 7 + Other(a, x);
    public static int OfBelowBoth(BelowBoth a, int x) => Below(a, x);
    public static int OfImplicitStruct(ImplicitStruct a, int x) => Area(a, x);
    public static int OfExplicitStruct(ExplicitStruct a, int x) => Area(a, x) * 7 + a.Of(x);
    public static int OfChangingStruct(ChangingStruct a, int x) => Area(a, x) * 7 + a.X;

    // ---- a base class that fills the place with a public method ----
    internal class Below1(int x) : IArea { public readonly int X = x; public int Of(int x) => X * 2 + x; }
    internal sealed class Inherits(int x) : Below1(x);
    internal sealed class HidesForAnother(int x) : Below1(x), IOther { public new int Of(int x) => X * 3 + x; }
    internal sealed class HidesAndListsAgain(int x) : Below1(x), IArea { public new int Of(int x) => X * 4 + x; }
    internal sealed class ListsAgain(int x) : Below1(x), IArea;
    internal sealed class ExplicitAgain(int x) : Below1(x), IArea { int IArea.Of(int x) => X * 5 + x; }
    internal sealed class HidesByABelow(int x) : Below1(x), IBelow { public new int Of(int x) => X * 6 + x; public int More(int x) => x; }
    public static int OfInherits(Inherits a, int x) => Area(a, x);
    public static int OfHidesForAnother(HidesForAnother a, int x) => Area(a, x) * 7 + Other(a, x);
    public static int OfHidesAndListsAgain(HidesAndListsAgain a, int x) => Area(a, x);
    public static int OfListsAgain(ListsAgain a, int x) => Area(a, x);
    public static int OfExplicitAgain(ExplicitAgain a, int x) => Area(a, x) * 7 + a.Of(x);
    public static int OfHidesByABelow(HidesByABelow a, int x) => Area(a, x) * 7 + Below(a, x);

    // ---- a base class with a virtual method ----
    internal class Below2(int x) : IArea { public readonly int X = x; public virtual int Of(int x) => X * 2 + x; }
    internal sealed class Overrides(int x) : Below2(x) { public override int Of(int x) => X * 3 + x; }
    internal sealed class HidesVirtual(int x) : Below2(x), IOther { public new int Of(int x) => X * 4 + x; }
    internal class Between(int x) : Below2(x) { public override int Of(int x) => X * 5 + x; }
    internal sealed class AboveBetween(int x) : Between(x);
    internal sealed class OverridesAgain(int x) : Between(x) { public override int Of(int x) => X * 6 + x; }
    internal class SealsIt(int x) : Below2(x) { public sealed override int Of(int x) => X * 7 + x; }
    internal sealed class HidesSealed(int x) : SealsIt(x), IOther { public new int Of(int x) => X * 8 + x; }
    internal class NewPlace(int x) : Below2(x) { public new virtual int Of(int x) => X * 9 + x; }
    internal sealed class OverridesTheNewPlace(int x) : NewPlace(x) { public override int Of(int x) => X * 10 + x; }
    internal sealed class OverridesTheNewPlaceAndLists(int x) : NewPlace(x), IArea { public override int Of(int x) => X * 11 + x; }
    public static int OfOverrides(Overrides a, int x) => Area(a, x);
    public static int OfHidesVirtual(HidesVirtual a, int x) => Area(a, x) * 7 + Other(a, x);
    public static int OfAboveBetween(AboveBetween a, int x) => Area(a, x);
    public static int OfOverridesAgain(OverridesAgain a, int x) => Area(a, x);
    public static int OfHidesSealed(HidesSealed a, int x) => Area(a, x) * 7 + Other(a, x);
    public static int OfOverridesTheNewPlace(OverridesTheNewPlace a, int x) => Area(a, x);
    public static int OfOverridesTheNewPlaceAndLists(OverridesTheNewPlaceAndLists a, int x) => Area(a, x);
    public static int OfOneThatIsNotSealed(Below2 a, int x) => Area(a, x);

    // ---- a base class that names its method for the place, beside one that only looks like it ----
    internal class Below3(int x) : IArea { public readonly int X = x; int IArea.Of(int x) => X * 2 + x; public virtual int Of(int x) => X * 3 + x; }
    internal sealed class OverridesTheOther(int x) : Below3(x) { public override int Of(int x) => X * 4 + x; }
    internal sealed class OverridesTheOtherAndLists(int x) : Below3(x), IArea { public override int Of(int x) => X * 5 + x; }
    internal sealed class ListsWithoutAMethod(int x) : Below3(x), IArea;
    internal class Alike(int x) { public readonly int X = x; public int Of(int x) => X * 6 + x; }
    internal sealed class TakesAlike(int x) : Alike(x), IArea;
    internal class AlikeVirtual(int x) { public readonly int X = x; public virtual int Of(int x) => X * 7 + x; }
    internal sealed class TakesAlikeVirtual(int x) : AlikeVirtual(x), IArea;
    internal sealed class OverridesAlike(int x) : AlikeVirtual(x), IArea { public override int Of(int x) => X * 8 + x; }
    public static int OfOverridesTheOther(OverridesTheOther a, int x) => Area(a, x) * 7 + a.X;
    public static int OfOverridesTheOtherAndLists(OverridesTheOtherAndLists a, int x) => Area(a, x);
    public static int OfListsWithoutAMethod(ListsWithoutAMethod a, int x) => Area(a, x);
    public static int OfTakesAlike(TakesAlike a, int x) => Area(a, x);
    public static int OfTakesAlikeVirtual(TakesAlikeVirtual a, int x) => Area(a, x);
    public static int OfOverridesAlike(OverridesAlike a, int x) => Area(a, x);

    // ---- generic interfaces ----
    internal sealed class ForIntAndLong(int x) : IGeneric<int>, IGeneric<long> { public readonly int X = x; public int Of(int x) => X * 2 + x; public int Of(long x) => X * 3 + (int)x; }
    internal sealed class ForAny<T>(int x) : IGeneric<T> { public readonly int X = x; public int Of(T x) => X * 4; }
    internal sealed class ForAnyByName<T>(int x) : IGeneric<T> { public readonly int X = x; int IGeneric<T>.Of(T x) => X * 5; public int Of(T x) => X * 6; }
    internal sealed class ForAnyAndInt<T>(int x) : IGeneric<T> { public readonly int X = x; public int Of(T x) => X * 7; public int Of(int x) => X * 8; }
    internal class GenericBelow<T>(int x) : IGeneric<T> { public readonly int X = x; public virtual int Of(T x) => X * 9; }
    internal sealed class OverridesGeneric(int x) : GenericBelow<int>(x) { public override int Of(int x) => X * 10 + x; }
    internal sealed class HidesGeneric(int x) : GenericBelow<int>(x), IArea { public new int Of(int x) => X * 11 + x; }
    internal sealed class ListsAnotherArgument(int x) : GenericBelow<int>(x), IGeneric<long> { public int Of(long x) => X * 12 + (int)x; }
    public static int OfForInt(ForIntAndLong a, int x) => Generic(a, x) * 7 + Generic(a, (long)x);
    public static int OfForAny(ForAny<int> a, int x) => Generic(a, x);
    public static int OfForAnyByName(ForAnyByName<int> a, int x) => Generic(a, x);
    public static int OfForAnyAndInt(ForAnyAndInt<int> a, int x) => Generic(a, x);
    public static int OfForAnyAndIntWithLong(ForAnyAndInt<long> a, long x) => Generic(a, x);
    public static int OfOverridesGeneric(OverridesGeneric a, int x) => Generic(a, x);
    public static int OfHidesGeneric(HidesGeneric a, int x) => Generic(a, x) * 7 + Area(a, x);
    public static int OfListsAnotherArgument(ListsAnotherArgument a, int x) => Generic(a, x) * 7 + Generic(a, (long)x);

    // ---- interfaces that others can stand for, and interfaces with code ----
    internal sealed class GivesText(int x) : IGives<string> { public readonly int X = x; public int Of(int x) => X * 2 + x; }
    internal sealed class GivesTextAndObject(int x) : IGives<string>, IGives<object> { public readonly int X = x; int IGives<string>.Of(int x) => X * 3 + x; int IGives<object>.Of(int x) => X * 4 + x; }
    internal sealed class GivesObjectAndText(int x) : IGives<object>, IGives<string> { public readonly int X = x; int IGives<string>.Of(int x) => X * 3 + x; int IGives<object>.Of(int x) => X * 4 + x; }
    internal class GivesObject(int x) : IGives<object> { public readonly int X = x; public int Of(int x) => X * 5 + x; }
    internal sealed class GivesTextAboveObject(int x) : GivesObject(x), IGives<string> { int IGives<string>.Of(int x) => X * 6 + x; }
    internal class GivesTextBelow(int x) : IGives<string> { public readonly int X = x; int IGives<string>.Of(int x) => X * 7 + x; }
    internal sealed class GivesObjectAboveText(int x) : GivesTextBelow(x), IGives<object> { public int Of(int x) => X * 8 + x; }
    internal sealed class GivesObjectTwice(int x) : GivesObject(x), IGives<object>, IGives<string> { int IGives<object>.Of(int x) => X * 9 + x; int IGives<string>.Of(int x) => X * 10 + x; }
    internal class TakesObject(int x) : ITakes<object> { public readonly int X = x; public int Of(int x) => X * 5 + x; }
    internal class TakesText(int x) : ITakes<string> { public readonly int X = x; public int Of(int x) => X * 6 + x; }
    internal sealed class TakesObjectAboveText(int x) : TakesText(x), ITakes<object> { int ITakes<object>.Of(int x) => X * 7 + x; }
    internal sealed class TakesTextAboveObject(int x) : TakesObject(x), ITakes<string> { int ITakes<string>.Of(int x) => X * 8 + x; }
    internal sealed class LeavesTheCode(int x) : IWithCode { public readonly int X = x; }
    internal sealed class LeavesTheCodeAndLooksAlike(int x) : IFillsBelow { public readonly int X = x; internal int Of(int x) => X + x; }
    internal sealed class ReplacesTheCode(int x) : IWithCode { public readonly int X = x; public int Of(int x) => X * 7 + x; }
    internal sealed class ReplacesTheCodeBelow(int x) : IFillsBelow { public readonly int X = x; public int Of(int x) => X * 8 + x; }
    internal readonly struct LeavesTheCodeStruct(int x) : IWithCode { public readonly int X = x; }
    public static int OfGivesText(GivesText a, int x) => Gives<GivesText, string>(a, x);
    public static int OfGivesTextAsObject(GivesText a, int x) => Gives<GivesText, object>(a, x);
    public static int OfGivesTextAndObject(GivesTextAndObject a, int x) => Gives<GivesTextAndObject, string>(a, x) * 7 + Gives<GivesTextAndObject, object>(a, x);
    public static int OfGivesObjectAndText(GivesObjectAndText a, int x) => Gives<GivesObjectAndText, string>(a, x) * 7 + Gives<GivesObjectAndText, object>(a, x);
    public static int OfGivesObjectAboveText(GivesObjectAboveText a, int x) => Gives<GivesObjectAboveText, string>(a, x) * 7 + Gives<GivesObjectAboveText, object>(a, x);
    public static int OfGivesObjectAboveTextAsObject(GivesObjectAboveText a, int x) => Gives<GivesObjectAboveText, object>(a, x);
    public static int OfGivesObjectTwice(GivesObjectTwice a, int x) => Gives<GivesObjectTwice, string>(a, x) * 7 + Gives<GivesObjectTwice, object>(a, x);
    public static int OfTakesObjectAboveText(TakesObjectAboveText a, int x) => Takes<TakesObjectAboveText, string>(a, x);
    public static int OfTakesTextAboveObject(TakesTextAboveObject a, int x) => Takes<TakesTextAboveObject, object>(a, x);
    public static int OfTakesTextAboveObjectAsText(TakesTextAboveObject a, int x) => Takes<TakesTextAboveObject, string>(a, x);
    public static int OfGivesTextAboveObject(GivesTextAboveObject a, int x) => Gives<GivesTextAboveObject, string>(a, x) * 7 + Gives<GivesTextAboveObject, object>(a, x);
    public static int OfLeavesTheCode(LeavesTheCode a, int x) => WithCode(a, x);
    public static int OfLeavesTheCodeAndLooksAlike(LeavesTheCodeAndLooksAlike a, int x) => Area(a, x) + a.Of(x);
    public static int OfReplacesTheCode(ReplacesTheCode a, int x) => WithCode(a, x);
    public static int OfReplacesTheCodeBelow(ReplacesTheCodeBelow a, int x) => Area(a, x);
    public static int OfLeavesTheCodeStruct(LeavesTheCodeStruct a, int x) => WithCode(a, x);

    // ---- static methods ----
    internal class MakesOne : IMakes<MakesOne> { public static int Make(int x) => x + 1; }
    internal sealed class MakesByName : IMakes<MakesByName> { static int IMakes<MakesByName>.Make(int x) => x + 2; public static int Make(int x) => x + 3; static int IMakes<MakesByName>.Also(int x) => x + 4; }
    internal readonly struct MakesStruct : IMakes<MakesStruct> { public static int Make(int x) => x + 5; public static int Also(int x) => x + 6; }
    public static int OfMakesOne(int x) => Make<MakesOne>(x);
    public static int OfTheCodeOfMakesOne(int x) => Also<MakesOne>(x);
    public static int OfMakesByName(int x) => Make<MakesByName>(x) * 7 + Also<MakesByName>(x) * 3 + MakesByName.Make(x);
    public static int OfMakesStruct(int x) => Make<MakesStruct>(x) * 7 + Also<MakesStruct>(x);

    // ---- methods of object, and of a base class ----
    internal sealed class HashForAnother(int x) : IHash { public readonly int X = x; public new int GetHashCode() => X * 2; }
    internal sealed class OwnHash(int x) : IHash { public readonly int X = x; public override int GetHashCode() => X * 3; public override bool Equals(object? obj) => obj is OwnHash; }
    internal class HashBelow(int x) { public readonly int X = x; public override int GetHashCode() => X * 4; public override bool Equals(object? obj) => obj is HashBelow; }
    internal sealed class InheritsHash(int x) : HashBelow(x), IHash;
    internal sealed class HidesHash(int x) : HashBelow(x), IHash { public new int GetHashCode() => X * 5; }
    internal readonly struct StructHash(int x) { public readonly int X = x; public override int GetHashCode() => X * 6; public override bool Equals(object? obj) => obj is StructHash; }
    internal readonly struct StructHidesHash(int x) : IHash { public readonly int X = x; public new int GetHashCode() => X * 7; }
    internal abstract class Shape(int x) { public readonly int X = x; public abstract int Of(int x); public virtual int More(int x) => X * 2 + x; public int Plain(int x) => X * 3 + x; }
    internal sealed class Square(int x) : Shape(x) { public override int Of(int x) => X * 4 + x; public override int More(int x) => X * 5 + x; }
    internal sealed class Circle(int x) : Shape(x), IOther { public override int Of(int x) => X * 6 + x; public new int More(int x) => X * 7 + x; public new int Plain(int x) => X * 8 + x; }
    public static int OfHashForAnother(HashForAnother a) => Hash(a);
    public static int OfHashForAnotherAsObject(HashForAnother a) => HashOfObject(a) * 0 + 1;
    public static bool HashForAnotherIsNotThatOfTheObject(HashForAnother a) => HashOfObject(a) == a.X * 2;
    public static int OfOwnHash(OwnHash a) => Hash(a) * 7 + HashOfObject(a);
    public static int OfInheritsHash(InheritsHash a) => Hash(a) * 7 + HashOfObject(a);
    public static int OfHidesHash(HidesHash a) => Hash(a) * 7 + HashOfObject(a);
    public static int OfStructHash(StructHash a) => HashOfObject(a);
    public static int OfStructHidesHash(StructHidesHash a) => Hash(a);
    public static bool StructHashIsNotThatOfTheObject(StructHidesHash a) => HashOfObject(a) == a.X * 7;
    public static int OfSquare(Square a, int x) => OfShape(a, x) + 7 * MoreOfShape(a, x) + 3 * PlainOfShape(a, x);
    public static int OfCircle(Circle a, int x) => OfShape(a, x) + 7 * MoreOfShape(a, x) + 3 * PlainOfShape(a, x) + 11 * Other(a, x);

    // ---- the interfaces of .NET that compare, properties, and a generic method ----
    internal class EqualBelow(int x) : IEquatable<int> { public readonly int X = x; public bool Equals(int x) => X == x; }
    internal interface IAlsoEquals { bool Equals(int x); }
    internal sealed class EqualAndNot(int x) : EqualBelow(x), IAlsoEquals { public new bool Equals(int x) => X != x; }
    internal class ComparedBelow(int x) : IComparable<int> { public readonly int X = x; int IComparable<int>.CompareTo(int x) => X < x ? -1 : 1; public virtual int CompareTo(int x) => 5; }
    internal sealed class ComparedAbove(int x) : ComparedBelow(x) { public override int CompareTo(int x) => 6; }
    internal readonly struct OwnEquals(int x) : IEquatable<OwnEquals> { public readonly int X = x; public bool Equals(OwnEquals other) => X != other.X; public override bool Equals(object? obj) => obj is OwnEquals other && Equals(other); public override int GetHashCode() => X; }
    internal class NumberBelow(int x) : IHasNumber { public readonly int X = x; public virtual int Number => X * 2; }
    internal sealed class NumberAbove(int x) : NumberBelow(x) { public override int Number => X * 3; }
    internal sealed class HasGenericMethod(int x) : IGenericMethod { public readonly int X = x; public int Of<T>(int x) => X * 2 + x; }
    public static bool OfEqualAndNot(EqualAndNot a, int x) => AreEqual(a, x);
    public static int OfComparedAbove(ComparedAbove a, int x) => Compared(a, x);
    public static bool OfANumber(int a, int x) => AreEqual(a, x);
    public static int OfTwoNumbers(int a, int x) => Compared(a, x);
    public static bool OfOwnEquals(OwnEquals a, OwnEquals b) => ByComparer(a, b);
    public static bool OfComparedNumbers(int a, int b) => ByComparer(a, b);
    public static int OfNumberAbove(NumberAbove a) => Number(a);
    public static int OfHasGenericMethod(HasGenericMethod a, int x) => ByMethod(a, x);

    // ---- calls that name a class ----
    public static int DirectlyOfOverrides(Overrides a, int x) => a.Of(x);
    public static int DirectlyOfHidesVirtual(HidesVirtual a, int x) => a.Of(x) * 7 + ((Below2)a).Of(x);
    public static int DirectlyOfInherits(HidesForAnother a, int x) => a.Of(x) * 7 + ((Below1)a).Of(x);
    public static int DirectlyThroughTheInterface(HidesForAnother a, int x) => ((IArea)a).Of(x);
    public static int DirectlyOfSquare(Square a, int x) => a.Of(x) + a.More(x);
}

// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

namespace Diesis.Samples;

/// <summary>
/// Types with two methods that differ as they are written, <c>Of(T)</c> and <c>Of(int)</c>, and look the same when <c>T</c> is <c>int</c>. .NET has chosen between them before it knows what <c>T</c> is.
/// Each method gives a number of its own, so a test sees which one a model has taken.
/// </summary>
internal static class AlikeByArgument
{
    internal interface IHas<T> { int Of(T x) => 7000; }
    internal interface IHasInt { int Of(int x) => 8000; }
    internal interface IInt { int Of(int x); }
    internal interface IAny<T> { int Of(T x); }

    private static int Has<T>(T a, int x) where T : IHas<int> => a.Of(x);
    private static int HasInt<T>(T a, int x) where T : IHasInt => a.Of(x);
    private static int Int<T>(T a, int x) where T : IInt => a.Of(x);
    private static int Any<T>(T a, int x) where T : IAny<int> => a.Of(x);

    // ---- the method fills a place in one interface, and only seems to fill the one in the other ----
    internal readonly struct IntStruct<T>(int x) : IHas<T>, IInt { public readonly int X = x; public int Of(int x) => X + x; }
    internal readonly struct AnyStruct<T>(int x) : IHasInt, IAny<T> { public readonly int X = x; public int Of(T x) => X + 1; }
    internal readonly struct AnyForInt<T>(int x) : IHas<int>, IAny<T> { public readonly int X = x; public int Of(T x) => X + 2; }
    internal sealed class IntClass<T>(int x) : IHas<T>, IInt { public readonly int X = x; public int Of(int x) => X + x + 3; }
    internal sealed class AnyClass<T>(int x) : IHasInt, IAny<T> { public readonly int X = x; public int Of(T x) => X + 4; }
    public static int IntStructHas(IntStruct<int> a, int x) => Has(a, x);
    public static int IntStructInt(IntStruct<int> a, int x) => Int(a, x);
    public static int IntStructOfLong(IntStruct<long> a, int x) => Int(a, x);
    public static int AnyStructHas(AnyStruct<int> a, int x) => HasInt(a, x);
    public static int AnyStructAny(AnyStruct<int> a, int x) => Any(a, x);
    public static int AnyForIntHas(AnyForInt<int> a, int x) => Has(a, x);
    public static int AnyForIntAny(AnyForInt<int> a, int x) => Any(a, x);
    public static int IntClassHas(IntClass<int> a, int x) => Has(a, x);
    public static int IntClassInt(IntClass<int> a, int x) => Int(a, x);
    public static int AnyClassHas(AnyClass<int> a, int x) => HasInt(a, x);
    public static int AnyClassAny(AnyClass<int> a, int x) => Any(a, x);

    // ---- here the method does fill it ----
    internal readonly struct Right<T>(int x) : IHas<T>, IInt { public readonly int X = x; public int Of(T x) => X + 5; int IInt.Of(int x) => X + x + 6; }
    internal sealed class RightClass<T>(int x) : IHas<T>, IInt { public readonly int X = x; public int Of(T x) => X + 7; int IInt.Of(int x) => X + x + 8; }
    internal readonly struct NotGeneric(int x) : IHas<int>, IInt { public readonly int X = x; public int Of(int x) => X + x + 9; }
    public static int RightHas(Right<int> a, int x) => Has(a, x);
    public static int RightInt(Right<int> a, int x) => Int(a, x);
    public static int RightClassHas(RightClass<int> a, int x) => Has(a, x);
    public static int RightClassInt(RightClass<int> a, int x) => Int(a, x);
    public static int NotGenericHas(NotGeneric a, int x) => Has(a, x);

    // ---- the class that lists the interface gets one method from its base class, and another one from the class between ----
    internal class Top<T>(int x) { public readonly int X = x; public virtual int Of(T x) => X + 10; }
    internal class Between<T>(int x) : Top<T>(x) { public virtual int Of(int x) => X + x + 11; }
    internal sealed class Lists<T>(int x) : Between<T>(x), IAny<T>;
    internal class TopOfInt<T>(int x) { public readonly int X = x; public virtual int Of(int x) => X + x + 12; }
    internal class BetweenOfAny<T>(int x) : TopOfInt<T>(x) { public virtual int Of(T x) => X + 13; }
    internal sealed class ListsInt<T>(int x) : BetweenOfAny<T>(x), IAny<int>;
    public static int OfLists(Lists<int> a, int x) => Any(a, x);
    public static int OfListsInt(ListsInt<int> a, int x) => Any(a, x);

    // ---- the place is filled above, and one of two that look alike is an override ----
    internal class Fills<T>(int x) : IAny<T> { public readonly int X = x; public virtual int Of(T x) => X + 14; }
    internal class Alike<T>(int x) : Fills<T>(x) { public virtual int Of(int x) => X + x + 15; }
    internal class Overrides<T>(int x) : Alike<T>(x) { public override int Of(T x) => X + 16; }
    internal class OverridesOther<T>(int x) : Alike<T>(x) { public override int Of(int x) => X + x + 17; }
    internal sealed class Leaf(int x) : Overrides<int>(x);
    internal sealed class LeafOfOther(int x) : OverridesOther<int>(x);
    internal sealed class LeafAlike(int x) : Alike<int>(x);
    public static int OfLeaf(Leaf a, int x) => Any(a, x);
    public static int OfLeafOfOther(LeafOfOther a, int x) => Any(a, x);
    public static int OfLeafAlike(LeafAlike a, int x) => Any(a, x);
}

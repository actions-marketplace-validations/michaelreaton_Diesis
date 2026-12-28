// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Collections.Generic;

namespace Diesis.Samples;

/// <summary>
/// Calls of virtual methods on classes that have several of one name. An <c>override</c> takes the place of the nearest one above with the same types, and .NET compares them as the classes are written:
/// <c>F(T)</c> is not <c>F(int)</c>, also where <c>T</c> is <c>int</c>.
/// </summary>
internal static class AlikeOverrides
{
    public static int OpenByRoot(OpenLeaf a, int x) { FirstOpen<int> root = a; return root.F(x); }
    public static int OpenByMiddle(OpenLeaf a, int x) { FixedOverOpen<int> middle = a; return middle.F(x); }
    public static int OpenOtherByRoot(OpenOtherLeaf a, int x) { FirstOpen<int> root = a; return root.F(x); }
    public static int OpenOtherByMiddle(OpenOtherLeaf a, int x) { FixedOverOpen<int> middle = a; return middle.F(x); }
    public static int FixedByRoot(FixedLeaf a, int x) { FirstFixed<int> root = a; return root.F(x); }
    public static int FixedOtherByRoot(FixedOtherLeaf a, int x) { FirstFixed<int> root = a; return root.F(x); }
    public static int WrittenWithInt(WrittenLeaf a, int x) { FirstOpen<int> root = a; return root.F(x); }
    public static int SwappedByRoot(SwappedLeaf a, int x) { TwoKinds<int, int> root = a; return root.F(x); }
    public static int SwappedByMiddle(SwappedLeaf a, int x) { SwappedKinds<int, int> middle = a; return middle.F(x); }
    public static int AbstractByRoot(FilledLeaf a, int x) { ToFill<int> root = a; return root.F(x); }

    public static int HiddenByA(HiddenE a) { HiddenA of = a; return of.F() * 1000 + of.G() * 100 + of.H() * 10 + of.P(); }
    public static int HiddenByB(HiddenE a) { HiddenB of = a; return of.F() * 10 + of.H(); }
    public static int HiddenByC(HiddenE a) { HiddenC of = a; return of.F() * 1000 + of.G() * 100 + of.H() * 10 + of.P(); }
    public static int HiddenByE(HiddenE a) => a.F() * 1000 + a.G() * 100 + a.H() * 10 + a.P();

    public static int ExactByRoot(LastResult a) { FirstResult of = a; return of.Same().Kind * 10 + of.Worth(); }
    public static int ExactByMiddle(LastResult a) { NearerResult of = a; return of.Same().Kind * 10 + of.Worth(); }
    public static int ExactByHidden(LastResult a) { HiddenResult of = a; return of.Same().Kind * 10 + of.Worth(); }

    public static int WithParametersByRoot(ParametersLeaf a, int x) { Parameters<int> root = a; return root.F(x); }
    public static int WithParametersByMiddle(ParametersLeaf a, int x) { ParametersHidden<int> middle = a; return middle.F(x); }

    public static int RowsByRoot(RowsLeaf a, int[] x) { Rows<int> root = a; return root.F(x); }
}

/// <summary>Two methods that only the type argument makes the same.</summary>
internal class FirstOpen<T> { public virtual int F(T x) => 1; }
internal class FixedOverOpen<T> : FirstOpen<T> { public virtual int F(int x) => x + 2; }
internal class OverridesOpen<T> : FixedOverOpen<T> { public override int F(T x) => 3; }
internal sealed class OpenLeaf : OverridesOpen<int>;
internal class OverridesFixed<T> : FixedOverOpen<T> { public override int F(int x) => x + 4; }
internal sealed class OpenOtherLeaf : OverridesFixed<int>;

/// <summary>The same in the other order.</summary>
internal class FirstFixed<T> { public virtual int F(int x) => x + 1; }
internal class OpenOverFixed<T> : FirstFixed<T> { public virtual int F(T x) => 2; }
internal class OverridesTheFixed<T> : OpenOverFixed<T> { public override int F(int x) => x + 3; }
internal sealed class FixedLeaf : OverridesTheFixed<int>;
internal class OverridesTheOpen<T> : OpenOverFixed<T> { public override int F(T x) => 4; }
internal sealed class FixedOtherLeaf : OverridesTheOpen<int>;

/// <summary>Here they are the same already where the class is written.</summary>
internal class WrittenHere : FirstOpen<int> { public override int F(int x) => x + 5; }
internal sealed class WrittenLeaf : WrittenHere { public override int F(int x) => x + 6; }

/// <summary>Hidden for the outside, for all, by a method of the type, and hidden again.</summary>
internal class HiddenA { public virtual int F() => 1; public virtual int G() => 1; public virtual int H() => 1; public virtual int P() => 1; }
internal class HiddenB : HiddenA
{
    public int Own = 2;

    public new virtual int F() => 2;
    private new int G() => Own + 1;
    public new int H() => Own;
    private static new int P() => 2;
    public int Uses() => G() + P();
}
internal class HiddenC : HiddenB { public override int F() => 3; public override int G() => 3; public new virtual int H() => 3; public override int P() => 3; }
internal class HiddenD : HiddenC { public sealed override int F() => 4; public override int G() => 4; public override int H() => 4; public sealed override int P() => 4; }
internal sealed class HiddenE : HiddenD { public new int F() => Own + 5; public override int G() => 5; }

/// <summary>Results that are more exact, and one that is hidden after that.</summary>
internal class FirstResult { public int Kind; public virtual FirstResult Same() => new() { Kind = 1 }; public virtual object Item() => this; public virtual int Worth() => 1; }
internal class NearerResult : FirstResult { public override NearerResult Same() => new() { Kind = 2 }; public override FirstResult Item() => this; public override int Worth() => 2; }
internal class HiddenResult : NearerResult { public new virtual NearerResult Same() => new() { Kind = 3 }; public override NearerResult Item() => this; }
internal sealed class LastResult : HiddenResult { public override HiddenResult Same() => new() { Kind = 4 }; public override int Worth() => 3; }

/// <summary>A more exact result in a generic class, and next to it one that is alike.</summary>
internal class Replies<T> { public virtual object Get(T x) => "a"; public virtual object Other(int x) => "a"; }
internal class NearerReplies<T> : Replies<T> { public override string Get(T x) => "b"; public virtual string Other(T x) => "b"; }
internal class LastReplies<T> : NearerReplies<T> { public override string Get(T x) => "c"; public override string Other(T x) => "c"; public override object Other(int x) => "d"; }
internal sealed class RepliesLeaf : LastReplies<int>;

/// <summary>Methods with type parameters of their own.</summary>
internal class Parameters<T> { public virtual int F(T x) => 1; public virtual int F<TOwn>(TOwn x) => 2; public virtual int F<TOwn>(T x, TOwn y) => 3; }
internal class ParametersHidden<T> : Parameters<T> { public new virtual int F(T x) => 4; public override int F<TOwn>(TOwn x) => 5; public virtual int F<TOwn>(int x, TOwn y) => 6; }
internal class ParametersFilled<T> : ParametersHidden<T> { public override int F(T x) => 7; public override int F<TOwn>(T x, TOwn y) => 8; }
internal sealed class ParametersLeaf : ParametersFilled<int> { public override int F<TOwn>(TOwn x) => 9; }

/// <summary>References to places. A method can have both, one with <c>in</c> and one without.</summary>
internal class ByReference<T>
{
    public virtual int F(ref T x) => 1;
    public virtual int G(in T x) => 1;
    public virtual int H(out T x) { x = default!; return 1; }
    public virtual ref readonly T R(ref T x) => ref x;
}
internal class ByReferenceAlike<T> : ByReference<T>
{
    public virtual int F(ref int x) => 2;
    public virtual int G(in int x) => 2;
    public virtual int G(T x) => 2;
    public virtual int H(out int x) { x = 0; return 2; }
}
internal class ByReferenceFilled<T> : ByReferenceAlike<T>
{
    public override int F(ref T x) => 3;
    public override int G(in T x) => 3;
    public override int H(out T x) { x = default!; return 3; }
    public override ref readonly T R(ref T x) => ref x;
}
internal sealed class ByReferenceLeaf : ByReferenceFilled<int> { public override ref readonly int R(ref int x) => ref x; }

/// <summary>The type parameter stands in another type.</summary>
internal class Rows<T> { public virtual int F(T[] x) => 1; public virtual int G(List<T> x) => 1; public virtual int H((T, int) x) => 1; }
internal class RowsAlike<T> : Rows<T> { public virtual int F(int[] x) => 2; public virtual int G(List<int> x) => 2; public virtual int H((int, T) x) => 2; }
internal class RowsFilled<T> : RowsAlike<T> { public override int F(T[] x) => x.Length; public override int G(List<T> x) => 3; public override int H((T, int) x) => 3; }
internal sealed class RowsLeaf : RowsFilled<int>;

/// <summary>Two type parameters that change their places from class to class.</summary>
internal class TwoKinds<T, TOther> { public virtual int F(T x) => 1; }
internal class SwappedKinds<T, TOther> : TwoKinds<TOther, T> { public virtual int F(T x) => 2; }
internal class SwappedAgain<T, TOther> : SwappedKinds<TOther, T> { public override int F(T x) => 3; }
internal sealed class SwappedLeaf : SwappedAgain<int, int>;

/// <summary>Methods without a body, and those of every object.</summary>
internal abstract class ToFill<T> { public abstract int F(T x); }
internal abstract class ToFillAlike<T> : ToFill<T> { public abstract int F(int x); public override string ToString() => "b"; }
internal class Filled<T> : ToFillAlike<T> { public override int F(T x) => 3; public override int F(int x) => x + 4; public new virtual string ToString() => "c"; }
internal sealed class FilledLeaf : Filled<int> { public override string ToString() => "d"; public override int GetHashCode() => 1; }

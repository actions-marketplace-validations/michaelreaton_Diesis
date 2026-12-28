// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>Methods that keep an array or object, call a method that puts another one in its place, and go on with the one they kept.</summary>
internal static class ReplacedInACall
{
    internal sealed class Box(int x) { public int X = x; }
    internal readonly struct Fixed(Box? b) { public readonly Box? B = b; }
    internal readonly struct FixedArray(int[]? a) { public readonly int[]? A = a; }
    internal readonly struct FixedMemory(Memory<int> m) { public readonly Memory<int> M = m; }
    internal readonly struct Deep(Fixed inner) { public readonly Fixed Inner = inner; public readonly int N = 1; }
    internal struct Open(Box? b, int n) { public Box? B = b; public int N = n; public void Clear() => this = default; }
    internal sealed class Holder
    {
        public Fixed One; public FixedArray Numbers; public FixedMemory Part; public Deep Two; public Open Free; public Fixed? Perhaps; public (Box? B, int N) Pair; public Memory<int> Bare; public int Count;
        public void Clear() => One = default;
    }
    internal sealed class Outer(Holder h) { public readonly Holder H = h; }
    internal sealed class Plain { public int X; }
    internal class Owner(Plain b, int[] a) { public Plain B = b; public int[] A = a; public int N; public void Copy() { int x = B.X; B = new Plain { X = x }; } }
    internal sealed class Derived(Plain b, int[] a, Box more) : Owner(b, a) { public Box More = more; }
    internal class Counter { public int N; public Counter(int n) => N = n; }
    internal sealed class Twice : Counter { public int M; public Twice(int n, int m) : base(n) => M = m; }
    internal sealed class Circle(Owner o) { public readonly Owner O = o; }
    internal sealed class Kept(Box b, Fixed one) { public readonly Box B = b; public readonly Fixed One = one; public int N; }

    private static void ClearOne(Holder h) => h.One = default;
    private static void ClearNumbers(Holder h) => h.Numbers = default;
    private static void ClearPart(Holder h) => h.Part = default;
    private static void ClearTwo(Holder h) => h.Two = default;
    private static void ClearFree(Holder h) => h.Free = default;
    private static void ClearPerhaps(Holder h) => h.Perhaps = null;
    private static void ClearPair(Holder h) => h.Pair = default;
    private static void ClearInOuter(Outer o) => o.H.One = default;
    private static void ClearByReference(ref Fixed f) => f = default;
    private static void ClearElement(Fixed[] all) => all[0] = default;
    private static void ClearAll(Fixed[] all) => Array.Clear(all);
    private static void ClearInList(List<Fixed> all) => all[0] = default;
    private static void ClearList(List<Fixed> all) => all.Clear();
    private static void ClearBare(Holder h) => h.Bare = default;
    private static void ClearOut(out Fixed f) => f = default;
    private static Fixed Made() => default;
    private static void DropFirst(List<Box> all) => all.RemoveAt(0);
    private static void PutFirst(List<Box> all) => all.Insert(0, new Box(77));
    private static void Turn(List<Box> all) => all.Reverse();
    private static void ClearMaybes(List<Box?> all) => all.Clear();
    private static void ClearFirst(List<Box?> all) => all[0] = null;
    private static void AddOne(List<Box> all) => all.Add(new Box(77));
    private static void PutUnder(Dictionary<int, Box> all) => all[1] = new Box(77);
    // Another object with the same content. Nothing has another value after these.
    private static void Anew(Owner o) { int x = o.B.X; o.B = new Plain(); o.B.X = x; }
    private static void CopyBox(Owner o) { int x = o.B.X; o.B = new Plain { X = x }; }
    private static void CopyArray(Owner o) => o.A = o.A.AsSpan().ToArray();
    private static void CopyInACall(Owner o) => CopyBox(o);
    private static void CopyInACircle(Circle c) => CopyBox(c.O);
    private static void CopyAndCount(Owner o) { CopyBox(o); o.N++; }
    private static void PutBack(Owner o) { int x = o.B.X; o.B.X = 3; o.B.X = x; }
    private static void Count(Kept k) => k.N++;
    private static void CountIn(Holder h) => h.Count++;

    public static int One(Holder h) { Box? old = h.One.B; if (old is null) return -1; ClearOne(h); return old.X; }
    public static int OneByItself(Holder h) { Box? old = h.One.B; if (old is null) return -1; h.Clear(); return old.X; }
    public static int OneOnTheStack(Holder h) { Box? old = h.One.B; if (old is null) return -1; return Sum(old, Cleared(h)); }
    public static int Numbers(Holder h) { int[]? old = h.Numbers.A; if (old is null) return -1; ClearNumbers(h); return old.Length; }
    public static int Part(Holder h) { Span<int> old = h.Part.M.Span; ClearPart(h); return old.Length; }
    public static int Two(Holder h) { Box? old = h.Two.Inner.B; if (old is null) return -1; ClearTwo(h); return old.X; }
    public static int Free(Holder h) { Box? old = h.Free.B; if (old is null) return -1; ClearFree(h); return old.X; }
    public static int FreeByItself(Holder h) { Box? old = h.Free.B; if (old is null) return -1; h.Free.Clear(); return old.X; }
    public static int Perhaps(Holder h) { if (h.Perhaps is not { } f) return -1; Box? old = f.B; if (old is null) return -1; ClearPerhaps(h); return old.X; }
    public static int Pair(Holder h) { Box? old = h.Pair.B; if (old is null) return -1; ClearPair(h); return old.X; }
    public static int InOuter(Outer o) { Box? old = o.H.One.B; if (old is null) return -1; ClearInOuter(o); return old.X; }
    public static int ByReference(Holder h) { Box? old = h.One.B; if (old is null) return -1; ClearByReference(ref h.One); return old.X; }
    public static int OfAParameter(ref Fixed f) { Box? old = f.B; if (old is null) return -1; ClearByReference(ref f); return old.X; }
    public static int Element(Fixed[] all) { Box? old = all[0].B; if (old is null) return -1; ClearElement(all); return old.X; }
    public static int ElementByReference(Fixed[] all) { Box? old = all[0].B; if (old is null) return -1; ClearByReference(ref all[0]); return old.X; }
    public static int Elements(Fixed[] all) { Box? old = all[0].B; if (old is null) return -1; ClearAll(all); return old.X; }
    public static int InList(List<Fixed> all) { Box? old = all[0].B; if (old is null) return -1; ClearInList(all); return old.X; }
    public static int InClearedList(List<Fixed> all) { Box? old = all[0].B; if (old is null) return -1; ClearList(all); return old.X; }
    public static int Bare(Holder h) { Span<int> old = h.Bare.Span; ClearBare(h); return old.Length; }
    public static int PartOfAPart(Holder h) { Span<int> all = h.Part.M.Span; if (all.Length < 2) return -1; Span<int> old = all[1..]; ClearPart(h); return old.Length + old[0]; }
    public static int Given(Holder h) { Box? old = h.One.B; if (old is null) return -1; ClearOut(out h.One); return old.X; }
    public static int InARound(Holder h, int n) { int sum = 0; for (int i = 0; i < n; i++) { Box? old = h.One.B; if (old is null) return sum; ClearOne(h); sum += old.X; } return sum; }
    public static int WithoutACall(Holder h) { Box? old = h.One.B; if (old is null) return -1; h.One = default; return old.X; }
    public static int WithAMadeOne(Holder h) { Box? old = h.One.B; if (old is null) return -1; h.One = Made(); return old.X; }
    public static int WithANewOne(Holder h) { Box? old = h.One.B; if (old is null) return -1; h.One = new Fixed(null); return old.X; }
    public static int ALocalOne(int n) { var f = new Fixed(new Box(n)); Box? old = f.B; if (old is null) return -1; ClearByReference(ref f); return old.X; }
    public static int DroppedFromAList(List<Box> all) { Box old = all[0]; DropFirst(all); return old.X; }
    public static int MovedInAList(List<Box> all) { Box old = all[0]; PutFirst(all); return old.X; }
    public static int TurnedInAList(List<Box> all) { Box old = all[0]; Turn(all); return old.X; }
    public static int ClearedMaybes(List<Box?> all) { Box? old = all[0]; if (old is null) return -1; ClearMaybes(all); return old.X; }
    public static int ClearedMaybe(List<Box?> all) { Box? old = all[0]; if (old is null) return -1; ClearFirst(all); return old.X; }
    public static int DroppedHere(List<Box> all) { Box old = all[0]; all.RemoveAt(0); return old.X; }
    public static int UnderAKey(Dictionary<int, Box> all) { Box old = all[1]; PutUnder(all); return old.X; }
    public static int SameBox(Owner o) { Plain old = o.B; CopyBox(o); o.B.X = 999; return old.X; }
    public static int SameWrittenLater(Owner o) { Plain old = o.B; Anew(o); o.B.X = 999; return old.X; }
    public static int SameBoxWritten(Owner o) { Plain old = o.B; CopyBox(o); old.X = 777; return o.B.X; }
    public static int SameArray(Owner o) { int[] old = o.A; CopyArray(o); if (o.A.Length == 0) return -1; o.A[0] = 999; return old[0]; }
    public static int SameByItself(Owner o) { Plain old = o.B; o.Copy(); o.B.X = 999; return old.X; }
    public static int SameInACall(Owner o) { Plain old = o.B; CopyInACall(o); o.B.X = 999; return old.X; }
    public static int SameInACircle(Circle c) { Plain old = c.O.B; CopyInACircle(c); c.O.B.X = 999; return old.X; }
    public static int SameAndCounted(Owner o) { Plain old = o.B; CopyAndCount(o); o.B.X = 999; return old.X; }
    public static int SameInARound(Owner o, int n) { int sum = 0; for (int i = 0; i < n; i++) { Plain old = o.B; CopyBox(o); o.B.X = i; sum += old.X; } return sum; }
    public static int SameOfABase(Derived d) { Plain old = d.B; CopyBox(d); d.B.X = 999; return old.X; }
    private static int Cleared(Holder h) { h.One = default; return 1; }
    private static int Sum(Box b, int n) => b.X + n;

    // What nothing but a constructor can replace is the same one after the call.
    public static int KeptObject(Kept k) { Box old = k.B; Count(k); return old.X + k.N; }
    public static int KeptInAStruct(Kept k) { Box? old = k.One.B; if (old is null) return -1; Count(k); return old.X + k.N; }
    public static int AddedBehind(List<Box> all) { Box old = all[0]; AddOne(all); return old.X + all.Count; }
    // The base class does not know this field, and the other method changes nothing but a number.
    public static int KeptBesideABase(Derived d) { Box old = d.More; CopyBox(d); return old.X + d.B.X; }
    public static int KeptAndPutBack(Owner o) { Plain old = o.B; PutBack(o); o.B.X = 9; return old.X; }
    // A constructor of the base class writes to the same object, and a place that is only written has nothing in it before.
    public static int KeptInAConstructor(int n, int m) { var t = new Twice(n, m); return t.N * 3 + t.M; }
    public static int KeptGivenOn(int n) { Give(n, out int x); return x; }
    private static void Give(int n, out int x) => GiveFurther(n, out x);
    private static void GiveFurther(int n, out int x) => x = n + 1;
    // Nobody goes on with the old one.
    public static int NotKept(Holder h) { ClearOne(h); return h.One.B is null ? h.Count : -1; }
    public static int NotKeptCount(Holder h) { int x = h.Count; CountIn(h); return x + h.Count; }
}

public class ReplacedInACallTests
{
    private static readonly string Here = typeof(ReplacedInACallTests).Assembly.Location;

    private static CilMethod Find(CodeLibrary library, string method) => Assert.Single(CodeModels.Find(library.Open(Here), $"{typeof(ReplacedInACall).FullName}.{method}"));

    [Theory]
    [InlineData(nameof(ReplacedInACall.One))]
    [InlineData(nameof(ReplacedInACall.OneByItself))]
    [InlineData(nameof(ReplacedInACall.OneOnTheStack))]
    [InlineData(nameof(ReplacedInACall.Numbers))]
    [InlineData(nameof(ReplacedInACall.Part))]
    [InlineData(nameof(ReplacedInACall.Two))]
    [InlineData(nameof(ReplacedInACall.InOuter))]
    [InlineData(nameof(ReplacedInACall.InARound))]
    [InlineData(nameof(ReplacedInACall.Free))]
    [InlineData(nameof(ReplacedInACall.Bare))]
    [InlineData(nameof(ReplacedInACall.SameBox))]
    [InlineData(nameof(ReplacedInACall.SameBoxWritten))]
    [InlineData(nameof(ReplacedInACall.SameWrittenLater))]
    [InlineData(nameof(ReplacedInACall.SameArray))]
    [InlineData(nameof(ReplacedInACall.SameByItself))]
    [InlineData(nameof(ReplacedInACall.SameInACall))]
    [InlineData(nameof(ReplacedInACall.SameInACircle))]
    [InlineData(nameof(ReplacedInACall.SameAndCounted))]
    [InlineData(nameof(ReplacedInACall.SameInARound))]
    [InlineData(nameof(ReplacedInACall.SameOfABase))]
    public void What_a_call_may_have_replaced_is_not_known_any_more(string method)
    {
        using CodeLibrary library = CodeLibrary.Beside(Here);
        Assert.Equal("an array or object that a call may have replaced", Assert.Throws<NotModeledException>(() => new CodeModels().Add(Find(library, method))).Construct);
    }

    /// <summary>These have no model for other reasons. One that gets a model has to say what the old object has.</summary>
    [Theory]
    [InlineData(nameof(ReplacedInACall.FreeByItself))]
    [InlineData(nameof(ReplacedInACall.Perhaps))]
    [InlineData(nameof(ReplacedInACall.Pair))]
    [InlineData(nameof(ReplacedInACall.ByReference))]
    [InlineData(nameof(ReplacedInACall.OfAParameter))]
    [InlineData(nameof(ReplacedInACall.Element))]
    [InlineData(nameof(ReplacedInACall.ElementByReference))]
    [InlineData(nameof(ReplacedInACall.Elements))]
    [InlineData(nameof(ReplacedInACall.InList))]
    [InlineData(nameof(ReplacedInACall.InClearedList))]
    [InlineData(nameof(ReplacedInACall.PartOfAPart))]
    [InlineData(nameof(ReplacedInACall.Given))]
    [InlineData(nameof(ReplacedInACall.WithoutACall))]
    [InlineData(nameof(ReplacedInACall.WithAMadeOne))]
    [InlineData(nameof(ReplacedInACall.WithANewOne))]
    [InlineData(nameof(ReplacedInACall.ALocalOne))]
    [InlineData(nameof(ReplacedInACall.DroppedFromAList))]
    [InlineData(nameof(ReplacedInACall.MovedInAList))]
    [InlineData(nameof(ReplacedInACall.TurnedInAList))]
    [InlineData(nameof(ReplacedInACall.ClearedMaybes))]
    [InlineData(nameof(ReplacedInACall.ClearedMaybe))]
    [InlineData(nameof(ReplacedInACall.DroppedHere))]
    [InlineData(nameof(ReplacedInACall.UnderAKey))]
    public void What_is_replaced_in_another_way_is_not_known_either(string method)
    {
        using CodeLibrary library = CodeLibrary.Beside(Here);
        Assert.Throws<NotModeledException>(() => new CodeModels().Add(Find(library, method)));
    }

    [Theory]
    [InlineData(nameof(ReplacedInACall.AddedBehind), false)]
    [InlineData(nameof(ReplacedInACall.KeptObject), false)]
    [InlineData(nameof(ReplacedInACall.KeptBesideABase), false)]
    [InlineData(nameof(ReplacedInACall.KeptAndPutBack), false)]
    [InlineData(nameof(ReplacedInACall.KeptInAConstructor), false)]
    [InlineData(nameof(ReplacedInACall.KeptGivenOn), false)]
    [InlineData(nameof(ReplacedInACall.KeptInAStruct), false)]
    [InlineData(nameof(ReplacedInACall.NotKept), true)]
    [InlineData(nameof(ReplacedInACall.NotKeptCount), true)]
    public void What_a_call_can_not_replace_is_the_same_one(string method, bool memoryCanShowIt)
    {
        using CodeLibrary library = CodeLibrary.Beside(Here);
        var models = new CodeModels();
        // The memory in a holder can be one over its own count, by a MemoryManager<int>.
        if (memoryCanShowIt) models.AddWithCondition(Find(library, method));
        else models.Add(Find(library, method));
        MethodModel model = models.Methods.Single(m => m.Model.Method.Name == method).Model;
        Assert.Equal(memoryCanShowIt ? [("h", "h.Bare")] : [], model.DifferentPlaces().Where(static p => p.Second.EndsWith("Bare", StringComparison.Ordinal)));
        var runner = new ModelRunner(models);
        MethodInfo compiled = typeof(ReplacedInACall).GetMethod(method)!;
        int gave = 0;
        foreach (object?[] input in CompiledCodeSupport.Inputs(CompiledCodeSupport.LeavesOf(model, compiled), new Random(5), 100))
        {
            (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, input, Assert.Fail);
            Assert.True(runner.Agrees(model, given, result, exception, out string ends), $"{method}({string.Join(", ", input)}): model {ends}, .NET {exception ?? result?.ToString()}");
            if (exception is null) gave++;
        }
        Assert.True(gave > 20, $"{gave} runs with a result");
    }
}

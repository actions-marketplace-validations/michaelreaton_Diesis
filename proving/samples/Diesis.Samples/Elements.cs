// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;

namespace Diesis.Samples;

/// <summary>Everything that writes elements of arrays, or makes new ones, for any type of element. A test chooses the type.</summary>
internal static class ElementsOf<T>
{
    public static void Put(T[] a, int at, T value) => a[at] = value;
    public static void PutTwice(T[] a, T first, T second) { a[0] = first; a[^1] = second; }
    public static void PutOnOneWay(T[] a, bool way, T value) { if (way) a[0] = value; }
    public static void PutByReference(T[] a, int at, T value) { ref T place = ref a[at]; place = value; }
    public static void HandAReference(T[] a, int at, T value) => Into(ref a[at], value);
    public static void HandAnOut(T[] a, int at, T value) => Give(out a[at], value);
    public static T ReadByReference(T[] a, int at) { ref readonly T place = ref a[at]; return place; }
    public static T HandAnIn(T[] a, int at) => From(in a[at]);
    public static void Turn(T[] a) => (a[0], a[^1]) = (a[^1], a[0]);
    public static void TurnWithOneVariable(T[] a) { T kept = a[0]; a[0] = a[^1]; a[^1] = kept; }
    public static void MoveOne(T[] a, T[] b) => b[0] = a[0];
    public static void PutTheSame(T[] a) => a[0] = a[0];
    public static void PutDefault(T[] a, int at) => a[at] = default!;
    public static T Default() => default!;
    public static void PutNew(T[] a) { var made = new T[1]; a[0] = made[0]; }
    public static void PutInALoop(T[] a, T value) { for (int i = 0; i < a.Length; i++) a[i] = value; }

    public static void Fill(T[] a, T value) => Array.Fill(a, value);
    public static void FillAPart(T[] a, T value, int start, int count) => Array.Fill(a, value, start, count);
    public static void Clear(T[] a) => Array.Clear(a);
    public static T ClearAndRead(T[] a) { Array.Clear(a); return a[0]; }
    public static void ClearAPart(T[] a, int start, int count) => Array.Clear(a, start, count);
    public static void Copy(T[] a, T[] b, int count) => Array.Copy(a, b, count);
    public static void CopyAPart(T[] a, int start, T[] b, int place, int count) => Array.Copy(a, start, b, place, count);
    public static void CopyInside(T[] a, int start, int place, int count) => Array.Copy(a, start, a, place, count);
    public static void CopyTo(T[] a, T[] b, int place) => a.CopyTo(b, place);
    public static void Constrained(T[] a, T[] b, int count) => Array.ConstrainedCopy(a, 0, b, 0, count);
    public static void Resize(ref T[] a, int length) => Array.Resize(ref a, length & 7);
    public static T[] Resized(T[] a, int length) { Array.Resize(ref a, length & 7); return a; }
    public static void Reverse(T[] a) => Array.Reverse(a);
    public static void ReverseAPart(T[] a, int start, int count) => Array.Reverse(a, start, count);
    public static void Sort(T[] a) => Array.Sort(a);
    public static object Clone(T[] a) => a.Clone();
    public static void SetValue(T[] a, T value) => a.SetValue(value, 0);
    public static void Initialize(T[] a) => a.Initialize();

    public static T[] New(int length) => new T[length & 7];
    public static T[] NewAndPut(T value) { var made = new T[3]; made[1] = value; return made; }
    public static T[] NewOfTwo(T first, T second) => [first, second];
    public static T[] NewAndCopy(T[] a) { var made = new T[a.Length]; Array.Copy(a, made, a.Length); return made; }
    public static T[] NewAndFill(T value) { var made = new T[2]; Array.Fill(made, value); return made; }
    public static void Empty(T value) => Array.Fill(Array.Empty<T>(), value);
    public static T[] Spread(T[] a, T value) => [.. a, value];

    public static void PutInASpan(T[] a, int at, T value) => a.AsSpan()[at] = value;
    public static int LengthOfASpan(T[] a) => a.AsSpan().Length;
    public static int LengthOfANewSpan(T[] a) => new Span<T>(a).Length;
    public static int LengthOfAPart(T[] a, int start) => a.AsSpan(start).Length;
    public static int LengthOfANewPart(T[] a, int start, int count) => new Span<T>(a, start, count).Length;
    public static int LengthOfConverted(T[] a) { Span<T> all = a; return all.Length; }
    public static T ReadASpan(T[] a, int at) { ReadOnlySpan<T> all = a; return all[at]; }
    public static T ReadANewSpan(T[] a, int at) => new ReadOnlySpan<T>(a)[at];
    public static T ReadAPart(T[] a, int start) => new ReadOnlySpan<T>(a, start, 1)[0];
    public static void ClearASpan(T[] a) => a.AsSpan().Clear();
    public static void ClearAPartOfASpan(T[] a, int start) => a.AsSpan(start).Clear();
    public static void FillASpan(T[] a, T value) => a.AsSpan().Fill(value);
    public static void CopyASpan(T[] a, T[] b) => new ReadOnlySpan<T>(a).CopyTo(b);
    public static bool TryCopyASpan(T[] a, T[] b) => new ReadOnlySpan<T>(a).TryCopyTo(b);
    public static void CopyToASpan(T[] a, T[] b) => a.CopyTo(b.AsSpan());
    public static void ReverseASpan(T[] a) => a.AsSpan().Reverse();
    public static T[] ArrayOfASpan(T[] a, T value) { T[] made = new ReadOnlySpan<T>(a).ToArray(); made[0] = value; return made; }
    public static void ClearGiven(Memory<T> a) => a.Span.Clear();
    public static void FillGiven(Memory<T> a, T value) => a.Span.Fill(value);
    public static void PutInGiven(Memory<T> a, T value) => a.Span[0] = value;
    public static void CopyGiven(ReadOnlyMemory<T> a, Memory<T> b) => a.Span.CopyTo(b.Span);
    public static int LengthOfMemory(T[] a) => a.AsMemory().Length;
    public static int LengthOfNewMemory(T[] a) => new Memory<T>(a).Length;
    public static int LengthOfConvertedMemory(T[] a) { Memory<T> all = a; return all.Length; }
    public static T ReadMemory(T[] a) { ReadOnlyMemory<T> all = a; return all.Span[0]; }

    public static List<T> ListOf(T[] a) => new(a);
    public static List<T> AddAll(T[] a, T value) { var all = new List<T> { value }; all.AddRange(a); return all; }
    public static void AddToGiven(List<T> all, T[] a) => all.AddRange(a);
    public static void PutInAList(List<T> all, int at, T value) => all[at] = value;
    public static void ClearAList(List<T> all, T value) { all.Clear(); all.Add(value); }
    public static void CopyAList(List<T> all, T[] a) => all.CopyTo(a);
    public static void CopyAListTo(List<T> all, T[] a, int place) => all.CopyTo(a, place);
    public static T[] ArrayOfAList(List<T> all, T value) { T[] made = all.ToArray(); made[0] = value; return made; }
    public static T[] ArrayOfAListFilled(List<T> all, T value) { T[] made = all.ToArray(); Array.Fill(made, value); return made; }
    public static T[] ArrayOfAListCleared(List<T> all) { T[] made = all.ToArray(); Array.Clear(made); return made; }
    public static void ArrayOfAListCopied(List<T> all, T[] a) => all.ToArray().CopyTo(a, 0);
    public static T[] CopiedIntoTheArrayOfAList(List<T> all, T[] a) { T[] made = all.ToArray(); Array.Copy(a, made, 1); return made; }
    public static int SpanOfTheArrayOfAList(List<T> all) => all.ToArray().AsSpan().Length;
    public static T[] EitherArray(List<T> all, T[] a, bool way, T value) { T[] some = way ? all.ToArray() : a; some[0] = value; return some; }

    public static T Last(T[] a, T value) { foreach (T one in a) value = one; return value; }
    public static T LastOfAny(IEnumerable<T> a, T value) { foreach (T one in a) value = one; return value; }
    public static T LastByIndex(IReadOnlyList<T> a) => a[a.Count - 1];
    public static void PutByAnInterface(IList<T> a, T value) => a[0] = value;
    public static void PutInTheViewOfAnArray(T[] a, T value) => PutByAnInterface(a, value);
    public static void CopyByAnInterface(ICollection<T> a, T[] b) => a.CopyTo(b, 0);

    public static T[] ArrayByAQuery(T[] a) => a.ToArray();
    public static T[] ArrayByAQueryChanged(T[] a, T value) { T[] made = a.ToArray(); made[0] = value; return made; }
    public static List<T> ListByAQuery(T[] a) => a.ToList();
    public static T FirstOrDefault(T[] a) => a.FirstOrDefault()!;

    private static void Into(ref T place, T value) => place = value;
    private static void Give(out T place, T value) => place = value;
    private static T From(in T place) => place;
}

/// <summary>The types of elements, each as the type of a field. An array of the type can really be one of <c>And…</c>, if there is such a field.</summary>
internal static class KindsOfElement
{
    public static int Number;
    public static double Real;
    public static string Text = "";
    public static int? NumberOrNull;
    public static DayOfWeek Named;
    public static decimal Exact;
    public static Plain Struct;
    public static WithObject StructWithAnObject;
    public static WithObjectOrNull StructWithAnObjectOrNull;
    public static WithNumbers StructWithAnArray;
    public static Last Sealed = new(0);
    public static LastRecord SealedRecord = new(0);
    public static Open OpenClass = new(0);
    public static MoreThanOpen AndOpenClass = new(0, 0);
    public static OpenRecord OpenRecordClass = new(0);
    public static MoreThanOpenRecord AndOpenRecordClass = new(0, 0);
    private static readonly Hidden OfAPrivateClass = new(0);
    private static readonly HiddenBase OfAPrivateClassWithAnother = new(0);
    public static IValued Interface = new Valued(0);
    public static Valued AndInterface = new(0);
    public static Generic<int> OpenGeneric = new(0);
    public static MoreThanGeneric AndOpenGeneric = new(0);
    public static Changing SealedThatChanges = new();
    public static OpenChanging OpenThatChanges = new();
    public static MoreThanChanging AndOpenThatChanges = new();
    public static int[] Row = [];
    public static Open[] RowOfOpen = [];
    public static MoreThanOpen[] AndRowOfOpen = [];
    public static List<int> List = [];

    public static MoreThanOpen Derived(Open of) => new(of.Value, 7);
    public static MoreThanOpenRecord Derived(OpenRecord of) => new(of.Value, 7);
    private static HiddenAnother Derived(HiddenBase of) => new(of.Value);
    public static int Uses() => OfAPrivateClass.Value + Derived(OfAPrivateClassWithAnother).Value;
    public static Valued Derived(IValued of) => new(of.Value);
    public static MoreThanGeneric Derived(Generic<int> of) => new(of.Value);
    public static MoreThanChanging Derived(OpenChanging of) => new() { Value = of.Value };
    public static MoreThanOpen[] Derived(Open[] of) => [.. of.Select(Derived)];

    public struct Plain { public int A; public long B; }
    public struct WithObject { public int A; public Last Object; }
    public struct WithObjectOrNull { public int A; public Last? Object; }
    public struct WithNumbers { public int A; public int[] Numbers; }
    public sealed class Last(int value) { public int Value { get; } = value; }
    public sealed record LastRecord(int Value);
    public class Open(int value) { public int Value { get; } = value; }
    public sealed class MoreThanOpen(int value, int more) : Open(value) { public int More { get; } = more; }
    public record OpenRecord(int Value);
    public sealed record MoreThanOpenRecord(int Value, int More) : OpenRecord(Value);
    private class Hidden(int value) { public int Value { get; } = value; }
    private class HiddenBase(int value) { public int Value { get; } = value; }
    private class HiddenAnother(int value) : HiddenBase(value);
    public interface IValued { int Value { get; } }
    public sealed class Valued(int value) : IValued { public int Value { get; } = value; }
    public class Generic<TOf>(TOf value) { public TOf Value { get; } = value; }
    public sealed class MoreThanGeneric(int value) : Generic<int>(value);
    public sealed class Changing { public int Value; }
    public class OpenChanging { public int Value; }
    public sealed class MoreThanChanging : OpenChanging;
}

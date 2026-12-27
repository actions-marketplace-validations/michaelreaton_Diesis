// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;

namespace Diesis.Samples;

/// <summary>
/// Every way in which .NET makes a value of zeros that a program can see, for any struct. Where the struct has a field for an object, null is in it. A test chooses the struct.
/// </summary>
internal static class ZerosOf<T> where T : struct
{
    // The value behind a null.
    public static T ValueOrZeros(T? a) => a.GetValueOrDefault();
    public static T ValueOrAnother(T? a, T other) => a.GetValueOrDefault(other);
    public static T Chosen(T? a, T other) => a ?? other;
    public static T Value(T? a) => a!.Value;
    public static bool HasValue(T? a) => a.HasValue;
    public static bool IsNull(T? a) => a is null;
    public static T AfterAQuestion(T? a, T other) => a.HasValue ? a.GetValueOrDefault() : other;
    public static T AfterTheOtherQuestion(T? a, T other) { if (!a.HasValue) return other; return a.GetValueOrDefault(); }
    public static T AfterAWrongQuestion(T? a, T other) => a.HasValue ? other : a.GetValueOrDefault();
    public static T AfterAQuestionOfAnother(T? a, T? b, T other) => b.HasValue ? a.GetValueOrDefault() : other;
    public static T AfterTwoQuestions(T? a, T? b, T other) { if (a is null || b is null) return other; return b.GetValueOrDefault(); }
    public static T AfterEitherQuestion(T? a, T? b, T other) => a.HasValue || b.HasValue ? b.GetValueOrDefault() : other;
    public static T ByAPattern(T? a, T other) => a is { } there ? there : other;
    public static T InALoop(T? a, T other, int n) { for (int i = 0; i < (n & 3); i++) if (a.HasValue) other = a.GetValueOrDefault(); return other; }
    public static T AskedBeforeALoop(T? a, T other, int n) { if (a is null) return other; for (int i = 0; i < (n & 3); i++) other = a.GetValueOrDefault(); return other; }
    public static T AskedAndThenChanged(T? a, T? b, T other) { if (a is null) return other; a = b; return a.GetValueOrDefault(); }
    public static T OfOneInAVariable(T? a) { T? kept = a; return kept.GetValueOrDefault(); }
    public static T OfOneOfTwo(T? a, T? b, bool way) => (way ? a : b).GetValueOrDefault();
    public static T OfOneThatIsThere(T a) { T? kept = a; return kept.GetValueOrDefault(); }
    public static T OfNull() { T? kept = null; return kept.GetValueOrDefault(); }
    public static T OfOneThatIsPerhapsThere(T a, bool way) => (way ? a : (T?)null).GetValueOrDefault();
    public static T OfAnElement(T?[] a) => a[0].GetValueOrDefault();
    public static T OfAPlace(ref T? a) => a.GetValueOrDefault();
    public static T ByAReference(in T? a) => Nullable.GetValueRefOrDefaultRef(in a);
    public static T OverACall(T? a) => ValueOrZeros(a);
    public static T OverACallAfterAQuestion(T? a, T other) => a.HasValue ? ValueOrZeros(a) : other;
    public static bool Equal(T? a, T? b) => a.Equals(b);
    public static T? Same(T? a) => a;
    public static T? Null() => null;
    public static T? NullOnOneWay(T a, bool way) => way ? a : null;

    // Zeros that a program writes.
    public static T Default() => default;
    public static T New() => new();
    public static T DefaultOnOneWay(T a, bool way) => way ? a : default;
    public static void PutDefault(ref T a) => a = default;
    public static void PutDefaultInAnOut(out T a) => a = default;
    public static T DefaultFromAnOut() { PutDefaultInAnOut(out T a); return a; }
    public static T OutOnOneWay(T a, bool way) => Try(a, way, out T found) ? found : a;
    public static T OutWithoutAQuestion(T a, bool way) { Try(a, way, out T found); return found; }
    public static bool Try(T a, bool way, out T found) { found = way ? a : default; return way; }
    public static T KeptOverALoop(T[] a) { T last = default; foreach (T one in a) last = one; return last; }
    public static (T, int) InAPair(int n) => (default, n);
    public static T FirstOfAPair(T a, int n) { (T One, int Number) pair = (a, n); pair = default; return pair.One; }
    public static T FromACreator() => Activator.CreateInstance<T>();
    public static T WithoutABeginning() { System.Runtime.CompilerServices.Unsafe.SkipInit(out T a); return a; }

    // Zeros in new arrays and lists.
    public static T[] NewArray(int n) => new T[n & 3];
    public static T OfANewArray(T a) { var some = new T[2]; some[0] = a; return some[1]; }
    public static T?[] NewArrayOfNulls(int n) => new T?[n & 3];
    public static T[] Longer(T[] a) { Array.Resize(ref a, 4); return a; }
    public static T[] Uninitialized() => GC.AllocateUninitializedArray<T>(2);
    public static void Cleared(T[] a) => Array.Clear(a);
    public static void ClearedNulls(T?[] a) => Array.Clear(a);
    public static void PutNull(T?[] a) => a[0] = null;
    public static List<T> NewList() => new(4);
    public static T OfAListThatWasCleared(List<T> a) { a.Clear(); return a.Count == 0 ? default : a[0]; }

    // Zeros that a method of .NET gives when it finds nothing.
    public static T First(T[] a) => a.FirstOrDefault();
    public static T FirstOr(T[] a, T other) => a.FirstOrDefault(other);
    public static T FirstWhere(T[] a) => a.FirstOrDefault(static one => false);
    public static T Last(T[] a) => a.LastOrDefault();
    public static T Single(T[] a) => a.SingleOrDefault();
    public static T At(T[] a, int n) => a.ElementAtOrDefault(n);
    public static T FirstOfAList(List<T> a) => a.FirstOrDefault();
    public static T FirstInAList(List<T> a) => a.Find(static one => false);
    public static T FirstInAnArray(T[] a) => Array.Find(a, static one => false);
    public static T[] NoneOrOne(T[] a) => a.DefaultIfEmpty().ToArray();
    public static T OfADictionary(Dictionary<int, T> a, int key) => a.TryGetValue(key, out T found) ? found : default;
    public static T OfADictionaryWithoutAQuestion(Dictionary<int, T> a, int key) { a.TryGetValue(key, out T found); return found; }
    public static T OfADictionaryOrDefault(Dictionary<int, T> a, int key) => a.GetValueOrDefault(key);
    public static T OfAQueue(Queue<T> a) { a.TryPeek(out T found); return found; }
}

/// <summary>The structs that <see cref="ZerosOf{T}"/> is asked about, beside those of <see cref="KindsOfElement"/>.</summary>
internal static class KindsOfStruct
{
    public static int Number;
    public static bool Truth;
    public static decimal Exact;
    public static KindsOfElement.Plain Struct;
    public static KindsOfElement.WithObject StructWithAnObject;
    public static KindsOfElement.WithObjectOrNull StructWithAnObjectOrNull;
    public static KindsOfElement.WithNumbers StructWithAnArray;
    public static WithText StructWithAText;
    public static WithTextOrNull StructWithATextOrNull;
    public static Around StructInAStruct;
    public static AroundNull NullInAStruct;
    public static WithBeginning StructWithABeginning = new();
    public static OfARecord RecordStruct;
    public static (int, KindsOfElement.LastRecord) Pair;
    public static Memory<byte> Memory;
    public static WithMemory StructWithMemory;

    public struct WithText { public int A; public string Text; }
    public struct WithTextOrNull { public int A; public string? Text; }
    public struct WithMemory { public int A; public ReadOnlyMemory<int> Some; }
    public struct Around { public int A; public KindsOfElement.WithObject Inside; }
    public struct AroundNull { public int A; public KindsOfElement.WithObject? Inside; }
    public struct WithBeginning { public WithBeginning() { } public int A = 5; public KindsOfElement.LastRecord Object = new(7); }
    public readonly record struct OfARecord(int A, KindsOfElement.LastRecord Object);
}

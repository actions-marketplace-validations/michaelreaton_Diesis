// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Text;
using System.Threading;

namespace Diesis.Samples;

/// <summary>
/// Types with one more thing in their static constructor than the number that a method reads. Where that thing fails, .NET ends every use of the type with an exception, also of the number. A test runs
/// each public method beside its model.
/// </summary>
internal static class Initializers
{
    // ---- delegates ----
    internal static class DelegateOfNull { public static readonly Func<string> Bad = ((string?)null)!.Trim; public static readonly int X = 42; public static int Of() => X; }
    internal static class DelegateOfNullBehindTheNumber { public static readonly int X = 42; public static readonly Func<string> Bad = ((string?)null)!.Trim; public static int Of() => X; }
    internal static class DelegateOfNullInAConstructor { private static readonly Func<string> s_bad; static DelegateOfNullInAConstructor() { s_bad = ((string?)null)!.Trim; } public static int Of() => 7; public static bool Is() => s_bad is null; }
    internal static class DelegateOfAnOwnNull { private static readonly Func<int> Bad = ((Counter?)null)!.Next; private static readonly int X = 42; public static int Of() => X; public static int Call() => Bad(); }
    internal static class DelegateOfAVirtualMethodOfNull { private static readonly Func<string?> Bad = ((object?)null)!.ToString; private static readonly int X = 42; public static int Of() => X; public static bool Is() => Bad is null; }
    internal static class DelegateOfANullDelegate { private static readonly Func<int> Bad = ((Func<int>?)null)!.Invoke; private static readonly int X = 42; public static int Of() => X; public static bool Is() => Bad is null; }
    internal static class DelegateOfAnExtensionOfNull { private static readonly Func<int> Fine = ((string?)null).Letters; private static readonly int X = 42; public static int Of() => X; public static bool Is() => Fine is null; }
    internal static class DelegateOfAnExtension { private static readonly Func<int> Fine = "text".Letters; private static readonly int X = 42; public static int Of() => X; public static bool Is() => Fine is null; }
    internal static class DelegateOfAText { private static readonly Func<string> Fine = "text".Trim; private static readonly int X = 42; public static int Of() => X; public static bool Is() => Fine is null; }
    internal static class DelegateOfANewObject { private static readonly Func<Type> Fine = new object().GetType; private static readonly int X = 42; public static int Of() => X; public static bool Is() => Fine is null; }
    internal static class DelegateOfAStruct { private static readonly Func<int> Fine = new Tally().Twice; private static readonly int X = 42; public static int Of() => X; public static bool Is() => Fine is null; }
    internal static class DelegateOfAStaticMethod { private static readonly Func<int, int> Fine = Math.Abs; private static readonly int X = 42; public static int Of() => X; public static bool Is() => Fine is null; }
    internal static class DelegateOfAGenericMethod { private static readonly Func<int, int> Fine = Same; private static T Same<T>(T a) => a; private static readonly int X = 42; public static int Of() => X; public static bool Is() => Fine is null; }
    internal static class DelegateOfAMethodOfAFailingType { private static readonly Func<int> Fine = Failing.Number; private static readonly int X = 42; public static int Of() => X; public static bool Is() => Fine is null; }
    internal static class Lambda { private static readonly Func<int, int> Fine = static a => a + 1; private static readonly int X = 42; public static int Of() => X; public static bool Is() => Fine is null; }
    internal static class LambdaThatWouldFail { private static readonly Func<int> Fine = static () => Failing.Number(); private static readonly int X = 42; public static int Of() => X; public static bool Is() => Fine is null; }
    internal static class LambdaInAConstructor { private static readonly Func<int, int> Fine; private static readonly int X; static LambdaInAConstructor() { Fine = static a => a + 1; X = 42; } public static int Of() => X; public static bool Is() => Fine is null; }
    internal static class TwoLambdas { private static readonly Func<int, int> Fine = static a => a + 1; private static readonly Action Other = static () => { }; private static readonly int X = 42; public static int Of() => X; public static bool Is() => Fine is null || Other is null; }

    // ---- fields of other types ----
    internal static class WritesAFailingType { private static readonly int X; static WritesAFailingType() { Failing.Count = 5; X = 42; } public static int Of() => X; public static int Pure() => 7; }
    internal static class WritesAFailingTypeWithAnObject { private static readonly object Gate; private static readonly int X; static WritesAFailingTypeWithAnObject() { Gate = Failing.Shared = new object(); X = 42; } public static int Of() => X; public static bool Is() => Gate is null; }
    internal static class WritesAHarmlessType { private static readonly int X; static WritesAHarmlessType() { Harmless.Shared = new object(); X = 42; } public static int Of() => X; public static int Pure() => 7; }
    internal static class WritesATypeWithoutAConstructor { private static readonly int X; static WritesATypeWithoutAConstructor() { Bare.Shared = new object(); X = 42; } public static int Of() => X; public static int Pure() => 7; }
    internal static class WritesAGenericType { private static readonly int X; static WritesAGenericType() { FailingOf<int>.Shared = new object(); X = 42; } public static int Of() => X; public static int Pure() => 7; }
    internal static class WritesTwoOwnFields { private static readonly object First, Second; static WritesTwoOwnFields() { First = Second = new object(); X = 42; } private static readonly int X; public static int Of() => X; public static bool Is() => First is null || Second is null; }
    internal static class ReadsAFailingType { private static readonly int Y = Failing.Count; private static readonly int X = 42; public static int Of() => X; public static int Other() => Y; }
    internal static class ReadsAFailingNumber { private static readonly int X = FailingWithANumber.Number; public static int Of() => X; }
    internal static class CallsAFailingType { private static readonly int Y = Failing.Number(); private static readonly int X = 42; public static int Of() => X; public static int Other() => Y; }
    internal static class MakesAnObjectOfAFailingType { private static readonly object Y = new FailingObject(); private static readonly int X = 42; public static int Of() => X; public static bool Is() => Y is null; }
    internal static class AsksForAFailingType { private static readonly Type Y = typeof(Failing); private static readonly int X = 42; public static int Of() => X; public static bool Is() => Y is null; }
    internal static class ReadsAConstantOfAFailingType { private static readonly int X = Failing.Constant; public static int Of() => X; }
    internal static class InACircle { private static readonly int X = InACircleToo.Y + 1; public static int Of() => X; }
    internal static class InACircleToo { public static readonly int Y = InACircle.Of() + 1; public static int Of() => Y; }

    internal static class GivesOneArrayTwice { private static readonly int Y = Twice(); private static int Twice() { int[] some = [1]; return Both(some, some); } private static int Both(int[] a, int[] b) { a[0] = 5; return b[0]; } private static readonly int X = 42; public static int Of() => X; public static int Other() => Y; }
    internal static class WritesItsSister { private static readonly int X; static WritesItsSister() { FailingLater.Shared = new object(); X = 42; } public static int Of() => X; public static int Pure() => 7; }

    // ---- types of which a use runs the constructor of another ----
    internal static class UsesOthers
    {
        public static int OfANewObject() => new FailingObject().Number;
        public static int OfADerivedObject() => new DerivedOfFailing().Own;
        public static int OfADerivedObjectWithoutAUse() { _ = new DerivedOfFailing(); return 3; }
        public static int OfAStaticMethodBesideAFailingBase() => DerivedOfFailing.Static();
        public static int OfAStruct() => new FailingStruct(3).Get();
        public static int OfAStructOfZeros() => default(FailingStruct).Get();
        public static int OfAStructThatIsNotAsked() { FailingStruct some = default; return some.Number; }
        public static int OfAConstant() => Failing.Constant;
        public static int OfAnException(int a) => a > 0 ? a : throw new FailingException();
        public static int OfAGenericType() => FailingOf<int>.Get();
        public static int OfAnInterface() => IFailing.Get();
        public static int OfAnInterfaceThatIsFine() => IFine.Get();
        public static int OnOneWay(bool way) => way ? 3 : Failing.Number();
        public static int OfAFieldOnOneWay(bool way) => way ? 3 : FailingEarly.X;
        public static int OfAFieldThatIsNotUsed() { _ = FailingEarly.X; return 3; }
        public static bool OfTheType(object a) => a is FailingObject;
        public static int OfAnArray() => new FailingObject[3].Length;
        public static void Writes() => Failing.Count = 3;
    }

    // ---- numbers ----
    internal static class DividesByZero { private static readonly int Zero = Math.Abs(0); private static readonly int Y = 7 / Zero; private static readonly int X = 42; public static int Of() => X; public static int Other() => Y; }
    internal static class RemainderOfZero { private static readonly int Zero = Math.Abs(0); private static readonly int Y = 7 % Zero; private static readonly int X = 42; public static int Of() => X; public static int Other() => Y; }
    internal static class DividesTheLeast { private static readonly int Least = int.MinValue; private static readonly int One = Math.Sign(-3); private static readonly int Y = Least / One; private static readonly int X = 42; public static int Of() => X; public static int Other() => Y; }
    internal static class Overflows { private static readonly int Most = int.MaxValue; private static readonly int Y = checked(Most + 1); private static readonly int X = 42; public static int Of() => X; public static int Other() => Y; }
    internal static class Wraps { private static readonly int Most = int.MaxValue; private static readonly int Y = unchecked(Most + 1); private static readonly int X = 42; public static int Of() => X; public static int Other() => Y; }
    internal static class OverflowsAByte { private static readonly int Most = 256; private static readonly byte Y = checked((byte)Most); private static readonly int X = 42; public static int Of() => X; public static int Other() => Y; }
    internal static class OverflowsWithoutASign { private static readonly int Below = Math.Sign(-3); private static readonly uint Y = checked((uint)Below); private static readonly int X = 42; public static int Of() => X; public static uint Other() => Y; }
    internal static class OverflowsFromADouble { private static readonly double Much = Math.Sqrt(1e40); private static readonly int Y = checked((int)Much); private static readonly int X = 42; public static int Of() => X; public static int Other() => Y; }
    internal static class LeastWithoutItsSign { private static readonly int Y = Math.Abs(NeverWritten.Number + int.MinValue); private static readonly int X = 42; public static int Of() => X; public static int Other() => Y; }
    internal static class ReadsWrongText { private static readonly int Y = int.Parse("seven", null); private static readonly int X = 42; public static int Of() => X; public static int Other() => Y; }

    // ---- casts, boxes and nulls ----
    internal static class CastsAnother { private static readonly string Y = (string)Boxes.Any(); private static readonly int X = 42; public static int Of() => X; public static bool Is() => Y is null; }
    internal static class CastsNull { private static readonly string? Y = (string?)Boxes.Nothing(); private static readonly int X = 42; public static int Of() => X; public static bool Is() => Y is null; }
    internal static class AsksWithAs { private static readonly string? Y = Boxes.Any() as string; private static readonly int X = 42; public static int Of() => X; public static bool Is() => Y is null; }
    internal static class Boxed { private static readonly object Y = 5; private static readonly int X = 42; public static int Of() => X; public static bool Is() => Y is null; }
    internal static class UnboxesAnother { private static readonly long Y = (long)(object)5; private static readonly int X = 42; public static int Of() => X; public static long Other() => Y; }
    internal static class UnboxesNull { private static readonly int Y = (int)(object?)null!; private static readonly int X = 42; public static int Of() => X; public static int Other() => Y; }
    internal static class ValueOfNothing { private static readonly int? None = Boxes.NoNumber(); private static readonly int Y = None!.Value; private static readonly int X = 42; public static int Of() => X; public static int Other() => Y; }
    internal static class LengthOfNull { private static readonly int Y = ((string?)null)!.Length; private static readonly int X = 42; public static int Of() => X; public static int Other() => Y; }
    internal static class PartOfNull { private static readonly string Y = ((string?)null)!.Substring(1); private static readonly int X = 42; public static int Of() => X; public static bool Is() => Y is null; }
    internal static class PartBehindTheEnd { private static readonly string Y = "text".Substring(5); private static readonly int X = 42; public static int Of() => X; public static bool Is() => Y is null; }
    internal static class LetterBehindTheEnd { private static readonly char Y = "text"[4 + NeverWritten.Number]; private static readonly int X = 42; public static int Of() => X; public static char Other() => Y; }
    internal static class NullsTogether { private static readonly string Y = (string?)null + NullText.Value; private static readonly int X = 42; public static int Of() => X; public static bool Is() => Y is null; }
    internal static class MethodOfNull { private static readonly int Y = ((Counter?)null)!.Next(); private static readonly int X = 42; public static int Of() => X; public static int Other() => Y; }
    internal static class FieldOfNull { private static readonly int Y = ((Counter?)null)!.Number; private static readonly int X = 42; public static int Of() => X; public static int Other() => Y; }
    internal static class TextAsAnObject { private static readonly object Y = "text"; private static readonly int X = 42; public static int Of() => X; public static bool Is() => Y is null; public static bool IsAText() => Y is string; }

    // ---- arrays ----
    internal static class ElementBehindTheEnd { private static readonly int[] Three = [1, 2, 3]; private static readonly int Y = Three[3]; private static readonly int X = 42; public static int Of() => X; public static int Other() => Y; }
    internal static class ArrayBelowZero { private static readonly int Below = Math.Sign(-3); private static readonly int[] Y = new int[Below]; private static readonly int X = 42; public static int Of() => X; public static int Other() => Y.Length; }
    internal static class TextsBelowZero { private static readonly string[] Y; private static readonly int X; static TextsBelowZero() { int below = -1; Y = new string[below]; X = 42; } public static int Of() => X; public static int Other() => Y.Length; }
    internal static class TooManyTexts { private static readonly string[] Y = new string[int.MaxValue]; private static readonly int X = 42; public static int Of() => X; public static int Other() => Y.Length; }
    internal static class OneTextTooMany { private static readonly string[] Y = new string[0x7fffffc8]; private static readonly int X = 42; public static int Of() => X; public static int Other() => Y.Length; }
    internal static class TooManyNumbers { private static readonly int[] Y = new int[int.MaxValue]; private static readonly int X = 42; public static int Of() => X; public static int Other() => Y.Length; }
    internal static class TooManyObjects { private static readonly object[] Y = new object[int.MaxValue]; private static readonly int X = 42; public static int Of() => X; public static int Other() => Y.Length; }
    internal static class Texts { private static readonly string?[] Y = ["a", null, "b"]; private static readonly int X = 42; public static int Of() => X; public static int Other() => Y.Length; }
    internal static class NoTexts { private static readonly string[] Y = new string[2000]; private static readonly int X = 42; public static int Of() => X; public static int Other() => Y.Length; }
    internal static class TextsOfAnotherString { private static readonly String[] Y = new String[2]; private static readonly int X = 42; public static int Of() => X; public static int Other() => Y.Length; private sealed class String; }
    internal static class WrongElement { private static readonly object[] Y; private static readonly int X; static WrongElement() { object[] some = new string[1]; some[0] = new object(); Y = some; X = 42; } public static int Of() => X; public static int Other() => Y.Length; }

    // ---- what the list of harmless calls names ----
    internal static class Collections
    {
        private static readonly List<string> List = new() { "a", "b" };
        private static readonly List<int> Numbers = new() { 1, 2 };
        private static readonly HashSet<string> Set = new(StringComparer.OrdinalIgnoreCase) { "a", "A" };
        private static readonly HashSet<DayOfWeek> Days = [DayOfWeek.Monday, DayOfWeek.Monday];
        private static readonly Dictionary<string, int> Map = new(StringComparer.InvariantCulture);
        private static readonly Dictionary<int, string> Other = [];
        private static readonly Queue<int> Queue = new();
        private static readonly System.Collections.Generic.Stack<int> Stack = new();
        private static readonly ConcurrentQueue<int> Shared = new();
        private static readonly ConcurrentBag<int> Bag = [];
        private static readonly ConcurrentDictionary<string, int> All = new();
        private static readonly int X = 42;
        public static int Of() => X;
        public static int Others() => List.Count + Numbers.Count + Set.Count + Days.Count + Map.Count + Other.Count + Queue.Count + Stack.Count + Shared.Count + Bag.Count + All.Count;
    }

    internal static class NullComparers
    {
        private static readonly Dictionary<string, int> Map = new((IEqualityComparer<string>?)null);
        private static readonly HashSet<string> Set = new((IEqualityComparer<string>?)null) { "a" };
        private static readonly ConcurrentDictionary<string, int> All = new((IEqualityComparer<string>?)null);
        private static readonly int X = 42;
        public static int Of() => X;
        public static int Others() => Map.Count + Set.Count + All.Count;
    }

    internal static class Objects
    {
        private static readonly object Gate = new();
        private static readonly Lock Door = new();
        private static readonly StringBuilder Text = new();
        private static readonly UTF8Encoding Encoding = new(false, true);
        private static readonly Encoding[] None = Array.Empty<Encoding>();
        private static readonly Encoding Letters = System.Text.Encoding.ASCII;
        private static readonly Type Kind = typeof(string);
        private static readonly IFormatProvider Culture = System.Globalization.CultureInfo.InvariantCulture;
        private static readonly int X = 42;
        public static int Of() => X;
        public static bool Is() => Gate is null || Door is null || Text is null || Encoding is null || None is null || Letters is null || Kind is null || Culture is null;
    }

    internal static class NullInAList { private static readonly List<string?> Y = ["a", null]; private static readonly int X = 42; public static int Of() => X; public static int Other() => Y.Count; }
    internal static class ListOfNull { private static readonly int X; static ListOfNull() { ((List<string>?)null)!.Add("a"); X = 42; } public static int Of() => X; }
    internal static class SetOfNull { private static readonly HashSet<string> Y = new((IEnumerable<string>?)null!); private static readonly int X = 42; public static int Of() => X; public static int Other() => Y.Count; }
    internal static class ListOfFewer { private static readonly List<int> Y = new(Math.Sign(-3)); private static readonly int X = 42; public static int Of() => X; public static int Other() => Y.Count; }
    internal static class KeyTwice { private static readonly Dictionary<string, int> Y = new() { { "a", 1 }, { "a", 2 } }; private static readonly int X = 42; public static int Of() => X; public static int Other() => Y.Count; }
    internal static class KeysWritten { private static readonly Dictionary<string, int> Y = new() { ["a"] = 1, ["b"] = 2 }; private static readonly int X = 42; public static int Of() => X; public static int Other() => Y.Count; }
    internal static class LambdaIsCalled { private static readonly int Y = new Func<int>(static () => Failing.Number())(); private static readonly int X = 42; public static int Of() => X; public static int Other() => Y; }

    // ---- constructors that somebody has written ----
    internal static class Throws { static Throws() { throw new InvalidOperationException(); } public static int Of() => 7; }
    internal static class ThrowsOnOneWay { private static readonly int X; static ThrowsOnOneWay() { X = 42; if (X > 3) throw new InvalidOperationException(); } public static int Of() => X; public static int Pure() => 7; }
    internal static class ThrowsAndCatches { private static readonly int X; static ThrowsAndCatches() { try { throw new InvalidOperationException(); } catch (InvalidOperationException) { X = 42; } } public static int Of() => X; public static int Pure() => 7; }
    internal static class DoesNothing { static DoesNothing() { } private static readonly int X = 42; public static int Of() => X; public static int Pure() => 7; }
    internal static class FailsAtTheEnd { private static readonly int X; static FailsAtTheEnd() { X = 42; Failing.Number(); } public static int Of() => X; public static int Pure() => 7; }
    internal static class FailsOnlyInAField { private static readonly int Y = Failing.Number(); public static int Pure() => 7; public static int Other() => Y; }

    /// <summary>A delegate of a method, made in a method that is given the object.</summary>
    internal static class DelegatesInMethods
    {
        public static int OfWhatMayBeNull(string? a) { Func<string> some = a!.Trim; return some is null ? 0 : 3; }
        public static int OfWhatIsNotNull(string a) { Func<string> some = a.Trim; return some is null ? 0 : 3; }
        public static int OfWhatIsAskedFor(string? a) { if (a is null) return -1; Func<string> some = a.Trim; return some is null ? 0 : 3; }
        public static int OfAConstantText() { Func<string> some = "text".Trim; return some is null ? 0 : 3; }
        public static int OfATextInALoop(string?[] a) { int n = 0; foreach (string? one in a) { Func<string> some = one!.Trim; n += some is null ? 0 : 1; } return n; }
        public static int OfAFunctionOfText(Func<int> a) => a();
        public static int GivenToAnother(string? a) => OfAFunctionOfText(a!.GetHashCode);
        public static int OfNull() { Func<string> some = ((string?)null)!.Trim; return some is null ? 0 : 3; }
        public static int OfAnOwnNull() { Func<int> some = ((Counter?)null)!.Next; return some is null ? 0 : 3; }
        public static int OfAnObject(Counter a) { Func<int> some = a.Next; return some is null ? 0 : 3; }
        public static int OfAnObjectOrNull(Counter? a) { Func<int> some = a!.Next; return some is null ? 0 : 3; }
        public static int OfAnObjectThatIsCalled(Counter? a) { Func<int> some = a!.Next; return some(); }
        public static int OfAnExtension(string? a) { Func<int> some = a.Letters; return some is null ? 0 : 3; }
        public static int OfAnExtensionThatIsCalled(string? a) { Func<int> some = a.Letters; return some(); }
        public static int OfOneOfTwo(Counter a, bool way) { Func<int> some = (way ? a : null!).Next; return some is null ? 0 : 3; }
    }

    // ---- the others ----
    internal static class Failing { public const int Constant = 42; public static int Count; public static object? Shared; static Failing() { throw new InvalidOperationException(); } public static int Number() => 7; }
    internal static class FailingWithANumber { public static readonly int Number = 3; private static readonly int s_other = int.Parse("seven", null); public static int Other => s_other; }
    internal static class FailingEarly { public static readonly int X = int.Parse("seven", null); }
    internal static class Harmless { public static object? Shared; public static readonly int Number; static Harmless() { Number = 5; } }
    internal static class Bare { public static object? Shared; }
    internal static class FailingLater { public static object? Shared; private static readonly int s_other = int.Parse("seven", null); public static int Other => s_other; }
    internal static class FailingOf<T> { public static object? Shared; static FailingOf() { throw new InvalidOperationException(); } public static int Get() => 7; }
    internal class FailingObject { public readonly int Number = 7; static FailingObject() { throw new InvalidOperationException(); } }
    internal sealed class DerivedOfFailing : FailingObject { public readonly int Own = 9; public static int Static() => 8; }
    internal readonly struct FailingStruct { public readonly int Number; static FailingStruct() { throw new InvalidOperationException(); } public FailingStruct(int number) { Number = number; } public int Get() => Number + 7; }
    internal sealed class FailingException : Exception { static FailingException() { throw new InvalidOperationException(); } }
    internal interface IFailing { static readonly int X = 42; static readonly int Y = int.Parse("seven", null); static int Get() => X; }
    internal interface IFine { static readonly int X = 42; static int Get() => X; }
    internal static class NullText { public static readonly string? Value = (string?)Boxes.Nothing(); }
    internal static class Boxes { public static object Any() => new(); public static object? Nothing() => null; public static int? NoNumber() => null; }
    internal sealed class Counter { public int Number; public int Next() => ++Number; }
    internal static int Letters(this string? a) => a is null ? -1 : a.Length;
}

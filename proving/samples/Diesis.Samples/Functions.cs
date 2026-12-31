// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using static Diesis.Samples.Takers;

namespace Diesis.Samples;

internal delegate int Measure(int[] values, int at);

/// <summary>Methods that are given a delegate. Which model such a method has depends on the delegate.</summary>
internal static class Takers
{
    internal static int[] Window(int[] values, int period, Func<int[], int, int> reduce)
    {
        var output = new int[values.Length];
        for (int end = period - 1; end >= 0 && end < values.Length; end++) output[end] = reduce(values, end - period + 1);
        return output;
    }

    internal static T[] Of<T>(List<Spot> spots, Func<Spot, T> pick)
    {
        var output = new T[spots.Count];
        for (int i = 0; i < output.Length; i++) output[i] = pick(spots[i]);
        return output;
    }

    internal static int Twice(int x, Func<int, int> f) => f(f(x));
    internal static int Both(int x, Func<int, int> first, Func<int, int> second) => second(first(x)) ^ first(second(x));
    internal static bool AnyIs(int[] values, Predicate<int> test) { foreach (int value in values) if (test(value)) return true; return false; }
    internal static void Each(int[] values, Action<int> act) { foreach (int value in values) act(value); }
    internal static int Checked(int x, Func<int, int> f) { ArgumentNullException.ThrowIfNull(f); if (f == null) throw new InvalidOperationException(); return f?.Invoke(x) ?? 0; }
    internal static int Through(int x, Func<int, int> f) => Twice(x, f) + 1;
    internal static int AtTwoPlaces(int x, Func<int, int> f) => f(x) + f(x + 1);
    internal static T Next<T>(T item, Func<T, T> next) => next(item);
    internal static int OfAText(string text, Func<string, int> f) => f(text);
    internal static int OfATextOrNull(string? text, Func<string?, int> f) => f(text);
    internal static T Itself<T>(T item) => item;
    /// <summary>The compiler keeps one delegate for each T, and names its field twice here.</summary>
    internal static T NextTwice<T>(T item) => Next(Next(item, Itself), Itself);
}

/// <summary>Methods that hand a lambda, a local function or the name of a method to another one.</summary>
internal static class Functions
{
    // ---- without captured variables ----
    public static int[] Heights(List<Spot> spots) => Of(spots, s => s.Across + s.Height);
    public static long[] Downs(List<Spot> spots) => Of(spots, static s => (long)s.Down * s.Down);
    public static int AddTwo(int x) => Twice(x, y => y + 1);
    public static int Mixed(int x) => Both(x, y => y * 3, y => y - 7);
    public static int Named(int x) => Twice(x, Half) + Twice(x, Math.Abs);
    private static int Half(int x) => x / 2;
    public static long NamedTwice(int x, long y) => NextTwice(x) ^ NextTwice(y);
    /// <summary>The compiler has one field for both delegates, and the code around it is another one for <c>Func&lt;string?, int&gt;</c>.</summary>
    public static int LettersOf(string text) => OfAText(text, Letters);
    public static int LettersOrNone(string? text) => OfATextOrNull(text, Letters);
    private static int Letters(string? text) => text is null ? -1 : text.Length;
    public static bool AnyIsNegative(int[] values) => AnyIs(values, v => v < 0);
    public static int Fails(int x) => Twice(x, y => 100 / y);
    public static int Asked(int x) => Checked(x, y => ~y);
    public static int Deeper(int x) => Through(x, y => y ^ 5);
    public static int OwnType(int[] values, int at) { Measure measure = (v, i) => v.Length > i && i >= 0 ? v[i] : -1; return measure(values, at) + measure(values, 0); }
    public static int InARound(int x, int n) { int sum = 0; for (int i = 0; i < (n & 7); i++) sum += Twice(x + i, y => y * 2); return sum; }
    public static int Kept(int x, int n) { Func<int, int> step = y => y + 3; for (int i = 0; i < (n & 7); i++) x = step(x); return x; }

    // ---- with captured variables ----
    public static int[] Sums(int[] values, int period)
        => Window(values, period, (window, start) => { int sum = 0; for (int i = start; i < start + period; i++) sum += window[i]; return sum; });
    public static int AddTwice(int x, int by) => Twice(x, y => y + by);
    public static int Total(int[] values) { int total = 0; Each(values, v => total += v); return total; }
    public static int LastAndCount(int[] values) { int last = -1, count = 0; Each(values, v => { last = v; count++; }); return last ^ count; }
    public static int ChangedAfterwards(int x, int by) { Func<int, int> add = y => y + by; int first = add(x); by *= 2; return first ^ add(x); }
    public static int TwoShareOne(int x) { int calls = 0; int result = Both(x, y => { calls++; return y + calls; }, y => { calls += 10; return y * calls; }); return result + calls; }
    public static int EachRoundItsOwn(int x, int n) { for (int i = 0; i < (n & 7); i++) { int by = i * x; x ^= Twice(i, y => y + by); } return x; }
    public static int[] IntoANewArray(int[] values) { var copy = new int[values.Length]; int next = 0; Each(values, v => copy[next++] = v ^ 1); return copy; }
    public static int StopsInside(int[] values, int by) { int sum = 0; Each(values, v => sum += v / by); return sum; }
    public static int Local(int x, int by) { return Twice(x, Add) + Add(1); int Add(int y) => y + by; }
    /// <summary>A loop with more than ten variables, and a local function for two of its branches that changes five of them.</summary>
    public static int[] Turns(int[] highs, int[] lows, int step)
    {
        var turns = new int[highs.Length];
        bool isUp = false, isOn = false;
        int top = 0, bottom = 0, speed = 0, last = 0, count = 0, sum = 0;
        for (int i = 0; i < highs.Length && i < lows.Length; i++)
        {
            int high = highs[i], low = lows[i];
            if (i == 0 || (isOn && (high > top || low < bottom))) Turn(!isUp, high);
            else if (high < last) Turn(isUp, low);
            else { count++; sum += speed ^ count; }
            isOn = low != last;
            last = isUp ? bottom : top;
            turns[i] = last + sum;
        }
        return turns;

        void Turn(bool up, int from) { isUp = up; top = from + step; bottom = from - step; speed = step; count = 0; }
    }

    public static int Overloaded(int x) => Twice(x, y => y + 1);
    public static int Overloaded(int x, int z) => Twice(x, y => y + z);
}

/// <summary>An object whose methods are handed on.</summary>
internal sealed class Dial
{
    private int _turns;
    private readonly int _step;

    public Dial(int step) { _step = step; }

    private int Turn(int by) { _turns += by; return _turns * _step; }
    public int Use(int x) => AtTwoPlaces(x, Turn);
    public int UseField(int x) => AtTwoPlaces(x, y => y * _step + _turns);
}

/// <summary>An object that never changes, whose method is handed on. Which of two objects it is makes no difference then.</summary>
internal sealed class Scale(int by)
{
    private readonly int _by = by;
    private int Times(int x) => x * _by;
    public int Use(int x) => AtTwoPlaces(x, Times);
    public static int Either(Scale one, Scale other, bool first, int x) => AtTwoPlaces(x, (first ? one : other).Times);
    public static int Later(Scale one, Scale other, int x) { Func<int, int> times = one.Times; one = other; return Twice(x, times) + one.Use(x); }
}

internal static class RefusedFunctions
{
    private static Func<int, int>? s_kept;
    public static int KeptForLater(int x) { Func<int, int> f = s_kept ??= Halve; return Twice(x, f); }
    internal static Func<int, int>? Shared;
    public static int SharedByAll(int x) { Func<int, int> f = Shared ??= Halve; return Twice(x, f); }
    public static void Replace(Func<int, int> f) => s_kept = f;
    private static int Halve(int x) => x / 2;
    private static readonly Func<int, int> Field = x => x + 1;
    public static int OfTheCaller(Func<int, int> f) => f(1);
    public static int OutOfAField(int x) => Field(x);
    public static Func<int, int> Given() => x => x;
    public static int ChangesInTheLoop(int x, int n) { Func<int, int> f = y => y + 1; for (int i = 0; i < n; i++) { x = f(x); f = y => y - 1; } return x; }
    public static int WithAnArrayOfTheCaller(int[] values, int x) { Func<int, int> f = y => values[y]; values[0] = x; return f(x); }
    public static int OfAStruct(Money money) { Func<int> f = money.Twice; return f(); }
}

/// <summary>Its own method is handed to another one of it: both change one object.</summary>
internal sealed class Turner
{
    private int _turns;
    public int Turn(int by) => _turns += by;
    public int Twice(int x, Func<int, int> f) { _turns++; return f(x) + _turns; }
    public int TwiceItself(int x) => Twice(x, Turn);
    public int Alternates(Turner other, int x) => Twice(x, other.Turn);
}

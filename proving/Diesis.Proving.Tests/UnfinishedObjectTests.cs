// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Diesis.Cli;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>Objects that somebody has while their constructor or an <c>init</c> setter still writes <c>readonly</c> fields.</summary>
internal static class Unfinished
{
    internal sealed class Held
    {
        private readonly int[] _items = new int[2];
        private readonly Number _number = new(4);
        public int Seen;
        public int Size { get => _items.Length; init => _items = new int[value & 7]; }
        public Number Other { get => _number; init => _number = new Number(value.X); }
        public int[] Items { get => _items; init => _items = value; }
        public int Length { get => Seen; init { int[] old = _items; Size = 3; Seen = (old.Length * 10) + _items.Length; } }
        public int Written { get => Seen; init { int[] old = _items; Size = 3; old[0] = value; Seen = _items[0]; } }
        public int InAnObject { get => Seen; init { Number old = _number; Other = new Number(value); Seen = old.X; } }
        public int ByItself { get => Seen; init { int[] old = _items; _items = new int[3]; old[0] = value; Seen = (old[0] * 10) + _items.Length; } }
        public int ByAPlainProperty { get => Seen; init { int[] old = _items; Items = new int[3]; old[0] = value; Seen = (old[0] * 10) + _items.Length; } }
        public int AfterTheCall { get => Seen; init { Size = 3; int[] now = _items; now[0] = value; Seen = _items[0]; } }
        public int WithACount { get => Seen; init { int[] old = _items; Count(); old[0] = value; Seen += _items[0]; } }
        private void Count() => Seen++;
    }

    internal class Low { protected readonly int[] _items = new int[2]; public int Seen; public virtual int Size { get => _items.Length; init => _items = new int[value & 7]; } }
    internal sealed class High : Low { public override int Size { get => Seen; init { int[] old = _items; base.Size = value; Seen = (old.Length * 10) + _items.Length; } } }
    internal class Under { protected readonly int[] _items = new int[2]; public int Size { get => _items.Length; init => _items = new int[value & 7]; } }
    internal sealed class Over : Under { public int Seen; public int Length { get => Seen; init { int[] old = _items; Size = value; Seen = (old.Length * 10) + _items.Length; } } }
    internal sealed class Of<T> { private readonly T[] _items = new T[2]; public int Seen; public int Size { get => _items.Length; init => _items = new T[value & 7]; } public int Length { get => Seen; init { T[] old = _items; Size = 3; Seen = (old.Length * 10) + _items.Length; } } }
    internal sealed class Number(int x) { public int X = x; }

    internal sealed class Place { public Early Item = new(); public Base Lower = new(); public int Count; }

    internal sealed class Early
    {
        private readonly int _a;
        public readonly int Seen;
        public Early() { }
        public Early(Place p, int n) { Register(p); _a = n; }
        public Early(int n) { Early me = Self(); _a = n; Seen = me._a; }
        public Early(int n, bool isOwn) { Early me = isOwn ? Self() : new Early(); _a = n; Seen = me._a; }
        public Early(Place p, short n) { RegisterInACall(p); _a = n; }
        public Early(Place p, long n) { (Early me, int two) = Two(p); _a = (int)n; Seen = me._a + two; }
        public Early(byte n) { _a = n; Seen = Twice() + Another(n).X; }
        public Early(Place p, byte n) { _a = n; Count(p); }
        public Early(Number number, byte n) { _a = n; Add(number); }
        public int A { get => _a; init => _a = value; }
        public Place Told { get => new(); init { Register(value); _a = 7; } }
        public int Given { get => Seen; init { Early me = Self(); _a = value; Seen = me._a; } }
        private void Register(Place p) => p.Item = this;
        private void RegisterInACall(Place p) => Register(p);
        private Early Self() => this;
        private (Early Me, int Two) Two(Place p) => (this, p.Count);
        private int Twice() => 2 * _a;
        private Number Another(int n) => new(n + _a);
        private void Count(Place p) => p.Count += _a;
        private void Add(Number number) => number.X += _a;
    }

    internal class Base { public readonly int B; public Base() { } public Base(Place p, int n) { Tell(p); B = n; } private void Tell(Place p) => p.Lower = this; }
    internal sealed class Derived(Place p, int n) : Base(p, n) { public readonly int D = n; }

    /// <summary>No field of it can be written after it is made, so it is a value in a model. The class below has one that can, and hands itself to these methods.</summary>
    internal class Still
    {
        public readonly int X;
        public int Set { get => X; init => X = value; }
        protected void Put(Shelf shelf) => shelf.Item = this;
        protected void PutPerhaps(Shelf shelf, bool isThere) => shelf.Perhaps = isThere ? this : null;
        protected void AddTo(Shelf shelf) => shelf.Rows.Add(this);
        protected Still Self() => this;
        protected Still? SelfPerhaps(bool isThere) => isThere ? this : null;
        protected (Still Me, int One) SelfAndOne() => (this, 1);
        protected int Read() => X;
    }

    internal sealed class Shelf { public Still Item = new(); public Still? Perhaps; public List<Still> Rows = []; }

    internal sealed class Moving : Still
    {
        public int Y;
        public Moving() { }
        public Moving(Shelf shelf, int n) { Put(shelf); Set = n; Y = n; }
        public Moving(Shelf shelf, short n) { PutPerhaps(shelf, true); Set = n; Y = n; }
        public Moving(Shelf shelf, byte n) { AddTo(shelf); Set = n; Y = n; }
        public Moving(int n) { Still me = Self(); Set = n; Y = me.X; }
        public Moving(int n, bool isThere) { Still? me = SelfPerhaps(isThere); Set = n; Y = me is null ? 0 : me.X; }
        public Moving(short n) { (Still me, int one) = SelfAndOne(); Set = n; Y = me.X + one; }
        public Moving(ushort n) { int before = Read(); Set = n; Y = (before * 10) + Read(); }
        public Moving(ulong n) { Func<int> later = () => X; Set = (int)n; Y = later(); }
        public Shelf In { init { Put(value); Set = 7; } }
        public Shelf PutIn { set => Put(value); }
    }

    public static int ReplacedLength(int n) => new Held { Length = n }.Seen;
    public static int ReplacedAndWritten(int n) => new Held { Written = n }.Seen;
    public static int ReplacedObject(int n) => new Held { InAnObject = n }.Seen;
    public static int ReplacedByABase(int n) => new High { Size = n }.Seen;
    public static int ReplacedInABase(int n) => new Over { Length = n }.Seen;
    public static int ReplacedInAGenericClass(int n) => new Of<int> { Length = n }.Seen;

    public static int Registered(int n) { var p = new Place(); _ = new Early(p, n); return p.Item.A; }
    public static int RegisteredInACall(short n) { var p = new Place(); _ = new Early(p, n); return p.Item.A; }
    public static int RegisteredInASetter() { var p = new Place(); _ = new Early { Told = p }; return p.Item.A; }
    public static int RegisteredByABase(int n) { var p = new Place(); _ = new Derived(p, n); return p.Lower.B; }
    public static int GivenBack(int n) => new Early(n).Seen;
    public static int GivenBackPerhaps(int n, bool isOwn) => new Early(n, isOwn).Seen;
    public static int GivenBackBeside(long n) => new Early(new Place(), n).Seen;
    public static int GivenBackInASetter(int n) => new Early { Given = n }.Seen;

    public static int BasePut(int n) { var shelf = new Shelf(); _ = new Moving(shelf, n); return shelf.Item.X; }
    public static int BasePutPerhaps(short n) { var shelf = new Shelf(); _ = new Moving(shelf, n); return shelf.Perhaps is null ? 0 : shelf.Perhaps.X; }
    public static int BaseAdded(byte n) { var shelf = new Shelf(); _ = new Moving(shelf, n); return shelf.Rows[0].X; }
    public static int BaseGivenBack(int n) => new Moving(n).Y;
    public static int BaseGivenBackPerhaps(int n, bool isThere) => new Moving(n, isThere).Y;
    public static int BaseGivenBackBeside(short n) => new Moving(n).Y;
    public static int BasePutInASetter() { var shelf = new Shelf(); _ = new Moving { In = shelf }; return shelf.Item.X; }
    public static int BasePutBetweenSetters(int n) { var shelf = new Shelf(); _ = new Moving { PutIn = shelf, Set = n }; return shelf.Item.X; }

    // This one only counts, but it could have put the object there.
    public static int CountedInAPlace(byte n) { var p = new Place(); _ = new Early(p, n); return p.Count; }

    // The setter replaces the array itself, takes it after the call, or calls what replaces nothing. And nobody gets an object too early.
    public static int WrittenByItself(int n) => new Held { ByItself = n }.Seen;
    public static int WrittenByAPlainProperty(int n) => new Held { ByAPlainProperty = n }.Seen;
    public static int TakenAfterTheCall(int n) => new Held { AfterTheCall = n }.Seen;
    public static int HeldInAnotherCall(int n) => new Held { WithACount = n }.Seen;
    public static int AskedForANumber(byte n) => new Early(n).Seen;
    public static int AddedToANumber(byte n) { var number = new Number(5); _ = new Early(number, n); return number.X; }
    public static int InBraces(int n) => new Early { A = n }.A;
    public static int BaseRead(ushort n) => new Moving(n).Y;
    public static int BaseReadLater(ulong n) => new Moving(n).Y;

    /// <summary>Wrong for every number but 0.</summary>
    public static bool TheRegisteredOneStaysEmpty(int n) => Registered(n) == 0;

    /// <summary>Wrong for every number: the old array has two elements.</summary>
    public static bool TheOldArrayHasTheNewLength(int n) => ReplacedLength(n) == 33;

    public static bool WhatIsWrittenByItselfIsSeen(int n) => WrittenByItself(n) == unchecked((n * 10) + 3);
}

public class UnfinishedObjectTests
{
    private static readonly string Here = typeof(UnfinishedObjectTests).Assembly.Location;

    private static CilMethod Find(CodeLibrary library, string method) => Assert.Single(CodeModels.Find(library.Open(Here), $"{typeof(Unfinished).FullName}.{method}"));

    [Theory]
    [InlineData(nameof(Unfinished.ReplacedLength))]
    [InlineData(nameof(Unfinished.ReplacedAndWritten))]
    [InlineData(nameof(Unfinished.ReplacedObject))]
    [InlineData(nameof(Unfinished.ReplacedInABase))]
    [InlineData(nameof(Unfinished.ReplacedInAGenericClass))]
    public void A_setter_with_init_can_replace_what_a_readonly_field_has(string method) => IsRefused(method, "an array or object that a call may have replaced");

    /// <summary>A setter that a derived class can replace has no model at all.</summary>
    [Fact]
    public void A_virtual_setter_with_init_is_refused_before_that() => IsRefused(nameof(Unfinished.ReplacedByABase), "a call that may be of another method");

    [Theory]
    [InlineData(nameof(Unfinished.Registered))]
    [InlineData(nameof(Unfinished.RegisteredInACall))]
    [InlineData(nameof(Unfinished.RegisteredInASetter))]
    [InlineData(nameof(Unfinished.RegisteredByABase))]
    [InlineData(nameof(Unfinished.GivenBack))]
    [InlineData(nameof(Unfinished.GivenBackPerhaps))]
    [InlineData(nameof(Unfinished.GivenBackBeside))]
    [InlineData(nameof(Unfinished.GivenBackInASetter))]
    [InlineData(nameof(Unfinished.CountedInAPlace))]
    public void An_object_is_not_given_away_by_its_own_methods_before_it_is_ready(string method) => IsRefused(method, "an object that is given away before it is ready");

    /// <summary>The object has a field that can be written, and the base class whose method gives it away has none. So the caller has a place there, and the method a value.</summary>
    [Theory]
    [InlineData(nameof(Unfinished.BasePut))]
    [InlineData(nameof(Unfinished.BasePutPerhaps))]
    [InlineData(nameof(Unfinished.BaseAdded))]
    [InlineData(nameof(Unfinished.BaseGivenBack))]
    [InlineData(nameof(Unfinished.BaseGivenBackPerhaps))]
    [InlineData(nameof(Unfinished.BaseGivenBackBeside))]
    [InlineData(nameof(Unfinished.BasePutInASetter))]
    [InlineData(nameof(Unfinished.BasePutBetweenSetters))]
    public void An_object_that_can_change_is_not_given_away_by_a_base_class_before_it_is_ready(string method) => IsRefused(method, "an object that is given away before it is ready");

    private static void IsRefused(string method, string construct)
    {
        using CodeLibrary library = CodeLibrary.Beside(Here);
        Assert.Equal(construct, Assert.Throws<NotModeledException>(() => new CodeModels().Add(Find(library, method))).Construct);
    }

    [Theory]
    [InlineData(nameof(Unfinished.WrittenByItself))]
    [InlineData(nameof(Unfinished.WrittenByAPlainProperty))]
    [InlineData(nameof(Unfinished.TakenAfterTheCall))]
    [InlineData(nameof(Unfinished.HeldInAnotherCall))]
    [InlineData(nameof(Unfinished.AskedForANumber))]
    [InlineData(nameof(Unfinished.AddedToANumber))]
    [InlineData(nameof(Unfinished.InBraces))]
    [InlineData(nameof(Unfinished.BaseRead))]
    [InlineData(nameof(Unfinished.BaseReadLater))]
    public void What_nobody_has_too_early_has_a_model(string method)
    {
        using CodeLibrary library = CodeLibrary.Beside(Here);
        var models = new CodeModels();
        models.Add(Find(library, method));
        MethodModel model = models.Methods.Single(m => m.Model.Method.Name == method).Model;
        var runner = new ModelRunner(models);
        MethodInfo compiled = typeof(Unfinished).GetMethod(method)!;
        foreach (object?[] input in CompiledCodeSupport.Inputs(CompiledCodeSupport.LeavesOf(model, compiled), new Random(5), 60))
        {
            (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, input, Assert.Fail);
            Assert.Null(exception);
            Assert.True(runner.Agrees(model, given, result, exception, out string ends), $"{method}({string.Join(", ", input)}): model {ends}, .NET {result}");
        }
    }

    [Fact]
    public void Wrong_claims_about_unfinished_objects_are_not_proved()
    {
        Assert.False(Unfinished.TheRegisteredOneStaysEmpty(1));
        Assert.False(Unfinished.TheOldArrayHasTheNewLength(0));
        foreach (string name in (string[])[nameof(Unfinished.TheRegisteredOneStaysEmpty), nameof(Unfinished.TheOldArrayHasTheNewLength)])
        {
            (int exit, string text) = ProposeTests.Propose($"{typeof(Unfinished).FullName}.{name}");
            Assert.NotEqual(0, exit);
            Assert.Contains("No model", text, StringComparison.Ordinal);
        }
        (int right, string about) = ProposeTests.Propose($"{typeof(Unfinished).FullName}.{nameof(Unfinished.WhatIsWrittenByItselfIsSeen)}");
        Assert.NotEqual(CheckExport.ExitRejected, right);
        Assert.DoesNotContain("No model", about, StringComparison.Ordinal);
    }
}

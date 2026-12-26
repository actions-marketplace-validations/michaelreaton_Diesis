// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Reflection;
using System.Runtime.CompilerServices;

using Xunit;
using static Diesis.Tests.TermArrays;

namespace Diesis.Tests;

/// <summary>
/// A checker is its own store and exchanges the contents with a small one for a reduction there. A field
/// left out would mix what two stores know, so every field is looked at, new ones too.
/// </summary>
public sealed class StoreExchangeTests
{
    [Fact]
    public void Every_field_of_a_store_is_exchanged()
    {
        var one = new ValueStore(cacheShift: 5);
        var two = new ValueStore(cacheShift: 5);
        FieldInfo[] fields = typeof(ValueStore).GetFields(BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.DeclaredOnly);
        Assert.True(fields.Length > 80, $"only {fields.Length} fields found");
        var first = new Dictionary<string, object?>();
        var second = new Dictionary<string, object?>();
        foreach (FieldInfo field in fields)
        {
            first[field.Name] = Marked(field, one, 1);
            second[field.Name] = Marked(field, two, 2);
            Assert.False(Same(first[field.Name], second[field.Name]), $"{field.Name}: the marks do not differ");
        }

        one.Exchange(two);

        foreach (FieldInfo field in fields)
        {
            Assert.True(Same(second[field.Name], field.GetValue(one)), $"{field.Name} stayed where it was");
            Assert.True(Same(first[field.Name], field.GetValue(two)), $"{field.Name} was lost");
        }
    }

    [Fact]
    public void A_new_checker_takes_over_what_the_store_it_is_given_holds()
    {
        var arena = new ExprArena(new LevelArena());
        var env = new Env();
        var owner = new TypeChecker(env, arena);
        var first = new ValueChecker(owner, env, arena, arena.Levels);
        uint five = first.MkNatSmall(5);
        Array nodes = first.NodeUnits;
        var second = new ValueChecker(owner, env, arena, arena.Levels, first.DetachStore());
        Assert.Same(nodes, second.NodeUnits);
        Assert.Equal(five, second.MkNatSmall(5));
        Assert.NotSame(nodes, first.NodeUnits);
    }

    // A checker of Nat, with a function that counts its argument down and gives what fn makes of a number.
    private sealed class Counting
    {
        private readonly NameTable _names = new();
        private readonly ExprArena _a = new(new LevelArena());
        private int _next;
        public TypeChecker Tc { get; }

        public Counting()
        {
            Tc = new TypeChecker(new Env(), _a) { MotiveUniverse = N("u"), UseValueChecker = true };
            B = TestBuiltins.Reserve(_names, _a, Tc).AddNat().AddBool();
            Tc.AddDeclaration(ConstantKind.Axiom, N("P"), [], _a.Forall(N("x"), B.Nat, _a.Forall(N("y"), B.Nat, _a.Sort(LevelArena.Zero))), null);
            Tc.AddDeclaration(ConstantKind.Axiom, N("r"), [], _a.Forall(N("x"), B.Nat, Claim(_a.BVar(0), _a.BVar(0))), null);
            Tc.AddDeclaration(ConstantKind.Definition, N("fn"), [], B.Arrow(B.Nat, B.Nat), _a.Lam(N("x"), B.Nat, B.Succ(_a.BVar(0))));
            Tc.AddDeclaration(ConstantKind.Definition, N("g"), [], B.Arrow(B.Nat, B.Nat),
                _a.Lam(N("n"), B.Nat, _a.App(_a.App(_a.App(_a.App(_a.Const(B.NatRec, [_a.Levels.Literal(1)]), _a.Lam(N("_"), B.Nat, B.Nat)),
                    _a.App(C("fn"), _a.NatLit(6))), _a.Lam(N("_"), B.Nat, _a.Lam(N("ih"), B.Nat, _a.BVar(0)))), _a.BVar(0))));
        }

        private TestBuiltins B { get; }
        private NameId N(string s) => _names.FromParts(s);
        private ExprId C(string s) => _a.Const(N(s), []);
        private ExprId Claim(ExprId x, ExprId y) => _a.App(_a.App(C("P"), x), y);

        /// <summary>The theorem that counting so many steps down gives this number. It is 7.</summary>
        public Exception? Says(int steps, ulong answer) => Record.Exception(() => Tc.AddDeclaration(ConstantKind.Theorem, N($"t{_next++}"), [],
            Claim(_a.App(C("g"), _a.NatLit((ulong)steps)), _a.NatLit(answer)), _a.App(C("r"), _a.NatLit(answer))));
    }

    // The limit is reached while the checker reduces in a small store. The session's own must be back then.
    [Fact]
    public void An_error_within_a_small_store_gives_the_session_its_own_back()
    {
        var w = new Counting();
        Assert.Null(w.Says(20_000, 7));
        ValueStore store = w.Tc.ValueCheckerForTesting!;
        Array nodes = store.NodeUnits;
        for (int turn = 0; turn < 3; turn++)
        {
            w.Tc.FuelPerDeclaration = 30_000;
            Assert.IsType<BudgetExceededException>(w.Says(200_000, 7));
            Assert.Same(nodes, store.NodeUnits);
            w.Tc.FuelPerDeclaration = TypeChecker.NoLimit;
            Assert.Null(w.Says(20_000 + turn, 7));
            Assert.IsType<TypeCheckException>(w.Says(20_000 + turn, 6));
            Assert.Same(nodes, store.NodeUnits);
        }
    }

    // The first small store is full several times over, and what is still needed goes to the second one and back.
    [Theory]
    [InlineData(400_000)]
    [InlineData(400_001)]
    public void A_reduction_goes_on_in_the_second_small_store(int steps)
    {
        var w = new Counting();
        Assert.Null(w.Says(steps, 7));
        Assert.IsType<TypeCheckException>(w.Says(steps, 6));
        Assert.Null(w.Says(steps + 2, 7));
    }

    // Loaded terms go, and others take their numbers. The checker lives on and must read the new ones.
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_term_that_took_the_number_of_a_loaded_one_is_read_as_what_it_is(bool declared)
    {
        var names = new NameTable();
        var a = new ExprArena(new LevelArena(), blockShift: 8);
        var tc = new TypeChecker(new Env(), a) { UseValueChecker = true };
        NameId N(string s) => names.FromParts(s);
        ExprId C(string s) => a.Const(N(s), []);
        a.BeginBulkLoad();
        ExprId type = a.Sort(a.Levels.Literal(1)), d = C("D"), e = C("E");
        ExprId dToD = a.Forall(N("x"), d, d), eToE = a.Forall(N("x"), e, e), f = C("f"), g = C("g"), x = C("x"), y = C("y");
        int kept = a.Count;
        ExprId old = a.App(f, x), oldTwice = a.App(f, old);
        while (!a.FillsBlocks()) a.BVar((uint)a.Count);
        a.EndBulkLoad();
        Assert.True(a.CompactLoadedBlocks());
        Assert.Equal(TermsIn(1), a.LoadedCount);
        foreach ((string name, ExprId of) in new[] { ("D", type), ("E", type), ("f", dToD), ("g", eToE), ("x", d), ("y", e) })
            tc.AddDeclaration(ConstantKind.Axiom, N(name), [], of, null);

        int next = 0;
        void Is(ExprId term, ExprId right, ExprId wrong)
        {
            if (!declared)
            {
                // The answer may be another copy of the constant.
                Assert.Equal(a.ConstName(right), a.ConstName(tc.Infer(term)));
                return;
            }
            Assert.Null(Record.Exception(() => tc.AddDeclaration(ConstantKind.Definition, N($"good{next}"), [], right, term)));
            Assert.IsType<TypeCheckException>(Record.Exception(() => tc.AddDeclaration(ConstantKind.Definition, N($"bad{next++}"), [], wrong, term)));
        }
        Is(old, d, e);
        Is(oldTwice, d, e);

        a.RollbackTo(new ExprArena.ArenaMark(kept, 0, 1, 0));
        ExprId now = a.App(g, y), nowTwice = a.App(g, now);
        Assert.Equal((old, oldTwice), (now, nowTwice));
        Is(nowTwice, e, d);
        Is(now, e, d);
    }

    // Values are compared as such, and objects by what they are, not by what they hold.
    private static bool Same(object? a, object? b) => a is ValueType ? a.Equals(b) : ReferenceEquals(a, b);

    // Puts something into the field that the other store does not have there.
    private static object? Marked(FieldInfo field, ValueStore store, int mark)
    {
        object value = Mark(field.FieldType, mark);
        field.SetValue(store, value);
        return field.GetValue(store);
    }

    private static object Mark(Type type, int mark)
    {
        if (type == typeof(bool)) return mark == 1;
        if (type.IsPrimitive) return Convert.ChangeType(mark, type, System.Globalization.CultureInfo.InvariantCulture);
        if (type.IsArray) return Array.CreateInstance(type.GetElementType()!, mark);
        if (!type.IsValueType) return RuntimeHelpers.GetUninitializedObject(type);
        object value = RuntimeHelpers.GetUninitializedObject(type);
        FieldInfo inner = type.GetFields(BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic)[0];
        inner.SetValue(value, Mark(inner.FieldType, mark));
        return value;
    }
}

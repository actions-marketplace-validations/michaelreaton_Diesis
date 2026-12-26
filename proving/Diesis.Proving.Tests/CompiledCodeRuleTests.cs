// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using System.Text;
using Diesis.Load;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>
/// The translator simplifies values while it makes them. Each such rule is an equation between a value as the code has it and the simpler one, and here every one of them is a
/// theorem that the kernel has checked. <c>proving/scripts/compiled-code/Rules.lean</c> has the proofs.
/// </summary>
public class CompiledCodeRuleTests
{
    private readonly ModelValues _values = new();
    private readonly List<(ModelValue Before, ModelValue After)> _rules = [];
    private int _made = 1_000_000;

    [Fact]
    public void Every_simplification_is_an_equation_that_the_kernel_has_checked()
    {
        ListRules();
        CompiledCodeSupport.WithExport(CompiledCodeSupport.Fixture($"rules-{LeanProfile.Version}.ndjson.gz"), export =>
        {
            ExportFile file = export.File;
            var terms = new KernelTerms(file.Exprs, file.Names);
            var known = file.Declarations.OfType<ExportedTheorem>().ToDictionary(static t => t.Name);
            var missing = new StringBuilder();
            for (int i = 0; i < _rules.Count; i++)
            {
                string name = "rule" + i.ToString(CultureInfo.InvariantCulture);
                (LeanTerm statement, string text) = Statement(name, _rules[i].Before, _rules[i].After);
                if (!known.TryGetValue(terms.Name(name), out ExportedTheorem? theorem) || !file.Exprs.StructurallyEqual(terms.Of(statement), theorem.Type))
                    missing.Append(text);
            }
            Assert.True(missing.Length == 0, "proving/scripts/compiled-code/Rules.lean has to state:\n" + missing);

            Assert.All(known.Values, theorem => Assert.Empty(export.OwnAxiomsOf(theorem.Name)));
        });
    }

    /// <summary>A rule that is not used would be proved for nothing, and one that is left out would be trusted for nothing.</summary>
    [Fact]
    public void Every_rule_of_the_list_changes_what_it_is_given()
    {
        ListRules();
        Assert.All(_rules, static rule => Assert.NotEqual(Text(rule.Before), Text(rule.After)));
        Assert.True(_rules.Count > 100);
    }

    private void ListRules()
    {
        int[] widths = [8, 16, 32, 64, 128];
        ModelValue p = _values.Variable(ModelType.Bool, "p"), q = _values.Variable(ModelType.Bool, "q"), r = _values.Variable(ModelType.Bool, "r");
        ModelValue yes = _values.True, no = _values.False;

        // Arrays.
        ModelValue some = _values.Variable(ModelType.ArrayOf(ModelType.Bits32), "a"), one = _values.Variable(ModelType.Bits32, "u"), two = _values.Variable(ModelType.Bits32, "v");
        ModelValue none = _values.EmptyArray(ModelType.Bits32), fresh = _values.NewArray(ModelType.Bits32, one);
        Rule(Raw(ModelOperation.Fill, some.Type, fresh, two), _values.Fill(fresh, two));
        Rule(Raw(ModelOperation.Fill, some.Type, _values.Fill(some, one), two), _values.Fill(_values.Fill(some, one), two));
        Rule(Raw(ModelOperation.Append, some.Type, some, none), _values.Append(some, none));
        Rule(Raw(ModelOperation.Append, some.Type, none, some), _values.Append(none, some));

        // Constants.
        foreach (int width in widths)
        {
            foreach (UInt128 number in new UInt128[] { 0, 1, 100, UInt128.One << (width - 1), (UInt128.One << (width - 1)) - 1, UInt128.MaxValue })
            {
                ModelValue literal = _values.Literal(width, number);
                if (width >= 32) Rule(Raw(ModelOperation.Negate, literal.Type, literal), _values.Unary(ModelOperation.Negate, literal));
                foreach (int to in widths)
                {
                    if (to < width) Rule(Raw(ModelOperation.Truncate, ModelType.Bits(to), literal), _values.Resize(literal, to, signed: true));
                    if (to <= width) continue;
                    Rule(Raw(ModelOperation.SignExtend, ModelType.Bits(to), literal), _values.Resize(literal, to, signed: true));
                    Rule(Raw(ModelOperation.ZeroExtend, ModelType.Bits(to), literal), _values.Resize(literal, to, signed: false));
                }
            }
        }

        ListCalculations();

        // Conversions there and back.
        foreach (int from in widths)
        {
            ModelValue x = _values.Variable(ModelType.Bits(from), "x"), y = _values.Variable(ModelType.Bits(from), "y");
            foreach (int middle in widths.Where(m => m != from))
            {
                foreach (int to in widths.Where(t => t < middle))
                {
                    if (middle < from) Rule(Raw(ModelOperation.Truncate, ModelType.Bits(to), Raw(ModelOperation.Truncate, ModelType.Bits(middle), x)),
                        _values.Resize(_values.Resize(x, middle, false), to, false));
                    else if (to <= from)
                        foreach (ModelOperation longer in new[] { ModelOperation.SignExtend, ModelOperation.ZeroExtend })
                            Rule(Raw(ModelOperation.Truncate, ModelType.Bits(to), Raw(longer, ModelType.Bits(middle), x)),
                                _values.Resize(_values.Resize(x, middle, longer == ModelOperation.SignExtend), to, false));
                }
            }
            foreach (int to in widths.Where(t => t < from))
                Rule(Raw(ModelOperation.Truncate, ModelType.Bits(to), Raw(ModelOperation.Select, x.Type, p, x, y)), _values.Resize(_values.Select(p, x, y), to, false));

            // Comparisons.
            Rule(Raw(ModelOperation.Equal, ModelType.Bool, x, x), _values.Equal(x, x));
            Rule(Raw(ModelOperation.Equal, ModelType.Bool, _values.Literal(from, 3), x), _values.Equal(_values.Literal(from, 3), x));
            Rule(Raw(ModelOperation.Equal, ModelType.Bool, _values.Literal(from, 3), _values.Literal(from, 5)), _values.Equal(_values.Literal(from, 3), _values.Literal(from, 5)));
            Rule(Raw(ModelOperation.Select, x.Type, p, x, x), _values.Select(p, x, x));
            Rule(Raw(ModelOperation.Select, x.Type, yes, x, y), _values.Select(yes, x, y));
            Rule(Raw(ModelOperation.Select, x.Type, no, x, y), _values.Select(no, x, y));
            Rule(Raw(ModelOperation.Select, x.Type, Raw(ModelOperation.BoolNot, ModelType.Bool, p), x, y), _values.Select(_values.Not(p), x, y));
        }

        // Conditions.
        Rule(Raw(ModelOperation.Equal, ModelType.Bool, p, yes), _values.Equal(p, yes));
        Rule(Raw(ModelOperation.Equal, ModelType.Bool, yes, p), _values.Equal(yes, p));
        Rule(Raw(ModelOperation.Equal, ModelType.Bool, p, no), _values.Equal(p, no));
        Rule(Raw(ModelOperation.Equal, ModelType.Bool, no, p), _values.Equal(no, p));
        Rule(Not(yes), _values.Not(yes));
        Rule(Not(no), _values.Not(no));
        Rule(Not(Not(p)), _values.Not(_values.Not(p)));
        foreach (ModelOperation operation in new[] { ModelOperation.BoolAnd, ModelOperation.BoolOr })
        {
            Func<ModelValue, ModelValue, ModelValue> make = operation == ModelOperation.BoolAnd ? _values.And : _values.Or;
            foreach (ModelValue known in new[] { yes, no })
            {
                Rule(Raw(operation, ModelType.Bool, known, p), make(known, p));
                Rule(Raw(operation, ModelType.Bool, p, known), make(p, known));
            }
            Rule(Raw(operation, ModelType.Bool, Raw(operation, ModelType.Bool, p, q), r), make(make(p, q), r));
            Rule(Raw(operation, ModelType.Bool, Not(p), q), make(_values.Not(p), q));
        }
        Rule(Raw(ModelOperation.Select, ModelType.Bool, p, q, no), _values.Select(p, q, no));
        Rule(Raw(ModelOperation.Select, ModelType.Bool, p, yes, q), _values.Select(p, yes, q));
        Rule(Raw(ModelOperation.Select, ModelType.Bool, p, no, q), _values.Select(p, no, q));
        Rule(Raw(ModelOperation.Select, ModelType.Bool, p, q, yes), _values.Select(p, q, yes));

        // A bool on the evaluation stack is the number 1 or 0.
        ModelValue first = Number(p), second = Number(q), zero = _values.Literal(32, 0);
        Rule(Not(Raw(ModelOperation.Equal, ModelType.Bool, first, zero)), _values.AsBool(_values.FromBool(p))!);
        Rule(Raw(ModelOperation.Equal, ModelType.Bool, first, second), _values.Equal(p, q));
        Rule(Raw(ModelOperation.And, ModelType.Bits32, first, second), _values.FromBool(_values.And(p, q)));
        Rule(Raw(ModelOperation.Or, ModelType.Bits32, first, second), _values.FromBool(_values.Or(p, q)));
        Rule(Raw(ModelOperation.Xor, ModelType.Bits32, first, second), _values.FromBool(_values.Not(_values.Equal(p, q))));
        Rule(Not(Raw(ModelOperation.Equal, ModelType.Bool, Raw(ModelOperation.Select, ModelType.Bits32, p, first, second), zero)),
            _values.AsBool(_values.Select(p, _values.FromBool(p), _values.FromBool(q)))!);

        // "Greater than zero", without a sign, is "not zero".
        foreach (int width in new[] { 32, 64 })
        {
            ModelValue x = _values.Variable(ModelType.Bits(width), "x");
            ModelValue nothing = _values.Literal(width, 0);
            Rule(Raw(ModelOperation.UnsignedLess, ModelType.Bool, nothing, x), _values.Not(_values.Equal(x, nothing)));
        }

        // Values with parts: a structure, two results, three results.
        ModelRecord record = new("Compiled.Rules.Both", "", [new ModelField("A", ModelType.Bits32, null), new ModelField("B", ModelType.Bool, null)], []);
        foreach (ModelType type in new[] { ModelType.Of(record), ModelType.TupleOf([ModelType.Bits32, ModelType.Bool]), ModelType.TupleOf([ModelType.Bits8, ModelType.Of(record), ModelType.Bool]) })
        {
            ModelValue s = _values.Variable(type, "s"), t = _values.Variable(type, "t");
            ModelValue[] parts = [.. type.Parts.Select((part, i) => _values.Variable(part.Type, "x" + i.ToString(CultureInfo.InvariantCulture)))];
            ModelValue whole = Raw(ModelOperation.Whole, type, parts);
            for (int i = 0; i < parts.Length; i++) Rule(PartOf(whole, i), _values.Part(_values.Whole(type, parts), i));
            Rule(Raw(ModelOperation.Whole, type, [.. parts.Select((_, i) => PartOf(s, i))]), _values.Whole(type, [.. parts.Select((_, i) => _values.Part(s, i))]));
            Rule(Raw(ModelOperation.Select, type, p, s, t), _values.Select(p, s, t));
        }

        // An array keeps its length.
        foreach (ModelType element in new[] { ModelType.Bits32, ModelType.Bool, ModelType.Of(record) })
        {
            ModelValue array = _values.Variable(ModelType.ArrayOf(element), "a"), e = _values.Variable(element, "e"), i = _values.Variable(ModelType.Bits32, "i"), j = _values.Variable(ModelType.Bits32, "j");
            ModelValue changed = Raw(ModelOperation.SetElement, array.Type, array, i, e);
            ModelValue twice = Raw(ModelOperation.SetElement, array.Type, changed, j, e);
            Rule(Raw(ModelOperation.Length, ModelType.Bits32, changed), _values.Length(_values.SetElement(array, i, e)));
            Rule(Raw(ModelOperation.Length, ModelType.Bits32, twice), _values.Length(_values.SetElement(_values.SetElement(array, i, e), j, e)));
            Rule(Raw(ModelOperation.InRange, ModelType.Bool, j, changed), _values.InRange(j, _values.SetElement(array, i, e)));
            Rule(Raw(ModelOperation.InRange, ModelType.Bool, i, twice), _values.InRange(i, _values.SetElement(_values.SetElement(array, i, e), j, e)));
        }
    }

    /// <summary>What the value of a static field is calculated with.</summary>
    private void ListCalculations()
    {
        foreach (int width in new[] { 32, 64 })
        {
            ModelType type = ModelType.Bits(width);
            UInt128 lowest = UInt128.One << (width - 1), minusOne = (UInt128.One << width) - 1;
            foreach ((UInt128 left, UInt128 right) in new[] { (lowest, minusOne), (minusOne - 6, (UInt128)3), (lowest - 1, lowest - 1), ((UInt128)7, minusOne - 1) })
            {
                ModelValue x = _values.Literal(width, left), y = _values.Literal(width, right);
                foreach (ModelOperation operation in new[]
                {
                    ModelOperation.Add, ModelOperation.Subtract, ModelOperation.Multiply, ModelOperation.SignedDivide, ModelOperation.UnsignedDivide, ModelOperation.SignedRemainder,
                    ModelOperation.UnsignedRemainder, ModelOperation.And, ModelOperation.Or, ModelOperation.Xor,
                }) Calculation(operation, type, x, y);
                foreach (ModelOperation operation in new[]
                {
                    ModelOperation.SignedLess, ModelOperation.UnsignedLess, ModelOperation.SignedAddOverflows, ModelOperation.SignedSubtractOverflows, ModelOperation.SignedMultiplyOverflows,
                    ModelOperation.SignedDivideOverflows, ModelOperation.UnsignedAddOverflows, ModelOperation.UnsignedSubtractOverflows, ModelOperation.UnsignedMultiplyOverflows,
                }) Calculation(operation, ModelType.Bool, x, y);
                Calculation(ModelOperation.Complement, type, x);
                Calculation(ModelOperation.Negate, type, x);
                foreach (int by in new[] { 1, width - 1 })
                    foreach (ModelOperation operation in new[] { ModelOperation.ShiftLeft, ModelOperation.SignedShiftRight, ModelOperation.UnsignedShiftRight })
                        Calculation(operation, type, x, _values.Literal(32, (UInt128)by));
            }
        }

        ModelType numbers = ModelType.ArrayOf(ModelType.Bits32);
        ModelValue[] three = [_values.Literal(32, 5), _values.Literal(32, 6), _values.Literal(32, 7)];
        ModelValue table = _values.Elements(ModelType.Bits32, three), zero = _values.Literal(32, 0);
        Calculation(ModelOperation.Length, ModelType.Bits32, table);
        Calculation(ModelOperation.NewArray, numbers, three[0], zero);
        foreach (int i in new[] { 0, 2, 3, -1 })
        {
            ModelValue at = _values.Literal(32, unchecked((uint)i));
            Calculation(ModelOperation.InRange, ModelType.Bool, at, table);
            Calculation(ModelOperation.Element, ModelType.Bits32, table, at, zero);
            Calculation(ModelOperation.SetElement, numbers, table, at, three[0]);
        }

        void Calculation(ModelOperation operation, ModelType type, params ModelValue[] arguments)
        {
            ModelValue value = Raw(operation, type, arguments);
            Rule(value, StaticFields.Calculated(_values, value, arguments)!);
        }
    }

    private void Rule(ModelValue before, ModelValue after) => _rules.Add((before, after));

    /// <summary>A value as it is written, without any rule.</summary>
    private ModelValue Raw(ModelOperation operation, ModelType type, params ModelValue[] arguments) => new(operation, type, arguments, 0, null, _made++);

    private ModelValue PartOf(ModelValue whole, int number) => new(ModelOperation.Part, whole.Type.Parts[number].Type, [whole], (ulong)number, null, _made++);

    private ModelValue Not(ModelValue a) => Raw(ModelOperation.BoolNot, ModelType.Bool, a);

    private ModelValue Number(ModelValue a) => Raw(ModelOperation.Select, ModelType.Bits32, a, _values.Literal(32, 1), _values.Literal(32, 0));

    // ---- statements --------------------------------------------------------------------------

    private static (LeanTerm Term, string Text) Statement(string name, ModelValue before, ModelValue after)
    {
        var binders = new Dictionary<ModelValue, LeanBinder>();
        LeanTerm a = Term(before, binders), b = Term(after, binders);
        LeanTerm equation = LeanTerm.Apply(LeanTerm.Const("Eq", 1), LeanSyntax.TypeOf(before.Type), a, b);
        string variables = string.Concat(binders.Values.Select(static v => $"({v.Name} : {v.Type.Write()}) "));
        return (LeanTerm.Arrow([.. binders.Values], equation), $"theorem {name} {variables}: ({a.Write()}) = ({b.Write()}) := by rule\n");
    }

    private static string Text(ModelValue value) => Term(value, []).Write();

    private static LeanTerm Term(ModelValue value, Dictionary<ModelValue, LeanBinder> binders)
    {
        if (value.Operation == ModelOperation.Variable)
        {
            if (!binders.TryGetValue(value, out LeanBinder? binder)) binders.Add(value, binder = new LeanBinder(value.Name!, LeanSyntax.TypeOf(value.Type)));
            return LeanTerm.Variable(binder);
        }
        if (value.Operation == ModelOperation.Select && value.Arguments[0] is { Operation: ModelOperation.Equal } equation)
            return LeanSyntax.IfEqual(LeanSyntax.TypeOf(value.Type), equation.Arguments[0].Type, Term(equation.Arguments[0], binders), Term(equation.Arguments[1], binders),
                Term(value.Arguments[1], binders), Term(value.Arguments[2], binders));
        LeanTerm[] arguments = [.. value.Arguments.Select(x => Term(x, binders))];
        // Fields by themselves do not say of which structure they are.
        if (value.Operation == ModelOperation.Part && value.Arguments[0] is { Operation: ModelOperation.Whole } whole)
            arguments[0] = LeanTerm.Written(arguments[0], "({0} : {1})", LeanTightness.Name, (arguments[0], LeanTightness.Open), (LeanSyntax.TypeOf(whole.Type), LeanTightness.Open));
        return LeanSyntax.Of(value, arguments, x => Term(x, binders));
    }

    /// <summary>What a value is made of stays, whatever kind it is: an old test and a loop are read by making values anew.</summary>
    [Fact]
    public void A_value_made_again_keeps_all_that_it_says()
    {
        var values = new ModelValues();
        ModelValue x = values.Variable(ModelType.Bits32, "x"), y = values.Variable(ModelType.Bits32, "y");
        ModelValue[] five = [.. Enumerable.Range(0, 5).Select(n => values.Literal(32, (ulong)n))];
        ModelValue first = values.Elements(ModelType.Bits32, [.. five, x]);
        // Only the sixth differs.
        ModelValue second = values.Again(first, [.. five, y]), third = values.Again(first, [.. five, x]);
        Assert.Equal(values.Elements(ModelType.Bits32, [.. five, y]), second);
        Assert.Equal(first, third);
        Assert.NotEqual(second, third);

        var others = new ModelValues();
        var known = new Dictionary<ModelValue, ModelValue>();
        ModelValue one = others.Copy(values.Text(ModelType.Text, "one"), known), two = others.Copy(values.Text(ModelType.Text, "two"), known);
        Assert.Equal(("one", "two"), (one.Name, two.Name));
        string here = typeof(CompiledCodeRuleTests).Assembly.Location;
        using CodeLibrary library = CodeLibrary.Beside(here, null);
        CilMethod method = CodeModels.Find(library.Open(here), "Diesis.Proving.Tests.ProposedLoops.RunningTotal")[0];
        ModelValue table = others.Copy(values.Constant(method, first), known);
        Assert.Equal(method, table.Function);
        Assert.Equal(6, Assert.IsType<ModelValue>(table.Content).Arguments.Count);
        ModelValue function = others.Copy(values.Function(ModelType.Opaque, method, x), known);
        Assert.Equal(method, function.Function);
        Assert.Equal([known[x]], function.Arguments);
        Assert.Equal(others.Function(ModelType.Opaque, method, known[x]), function);
    }
}

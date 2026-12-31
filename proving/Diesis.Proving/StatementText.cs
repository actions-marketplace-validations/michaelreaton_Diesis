// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.Numerics;
using System.Text;
using Diesis.Cli;

namespace Diesis.Proving;

/// <summary>
/// Writes a statement or a definition for a person, close to how it is written in Lean.
/// </summary>
/// <remarks>
/// The text leaves things out, as Lean's own does: types that can be seen from the rest, and instances. So two
/// statements can have one text. What decides is the fingerprint, never the text alone.
/// </remarks>
internal sealed class StatementText(ExprArena terms, NameTable names, Func<NameId, ExprId?> typeOf)
{
    private readonly StringBuilder _text = new();
    private readonly List<string> _scope = [];

    // How tightly an operator holds its two sides, as in Lean.
    private static readonly Dictionary<string, (string Sign, int Level, int Left, int Right)> Operators = new()
    {
        ["Iff"] = ("↔", 20, 21, 21),
        ["Or"] = ("∨", 30, 31, 30),
        ["And"] = ("∧", 35, 36, 35),
        ["Eq"] = ("=", 50, 51, 51),
        ["Ne"] = ("≠", 50, 51, 51),
        ["LE.le"] = ("≤", 50, 51, 51),
        ["LT.lt"] = ("<", 50, 51, 51),
        ["GE.ge"] = ("≥", 50, 51, 51),
        ["GT.gt"] = (">", 50, 51, 51),
        ["Membership.mem"] = ("∈", 50, 51, 51),
        ["Bool.or"] = ("||", 30, 30, 31),
        ["Bool.and"] = ("&&", 35, 35, 36),
        ["HOr.hOr"] = ("|||", 55, 55, 56),
        ["HXor.hXor"] = ("^^^", 58, 58, 59),
        ["Prod"] = ("×", 35, 36, 35),
        ["HAnd.hAnd"] = ("&&&", 60, 60, 61),
        ["HAdd.hAdd"] = ("+", 65, 65, 66),
        ["HSub.hSub"] = ("-", 65, 65, 66),
        ["HAppend.hAppend"] = ("++", 65, 65, 66),
        ["List.cons"] = ("::", 67, 68, 67),
        ["HMul.hMul"] = ("*", 70, 70, 71),
        ["HDiv.hDiv"] = ("/", 70, 70, 71),
        ["HMod.hMod"] = ("%", 70, 70, 71),
        ["HShiftLeft.hShiftLeft"] = ("<<<", 75, 75, 76),
        ["HShiftRight.hShiftRight"] = (">>>", 75, 75, 76),
        ["HPow.hPow"] = ("^", 75, 76, 75),
    };

    private const int Atom = 1024;
    private const int Applied = 1023;

    public string Of(ExprId term)
    {
        _text.Clear();
        _scope.Clear();
        Write(term, 0);
        return _text.ToString();
    }

    private void Write(ExprId term, int least)
    {
        switch (terms.Kind(term))
        {
            case ExprKind.BVar:
            {
                uint index = terms.BVarIndex(term);
                _text.Append(index < _scope.Count ? _scope[^((int)index + 1)] : $"#{index}");
                return;
            }
            case ExprKind.Sort:
                WriteSort(term, least);
                return;
            case ExprKind.Lit:
            {
                LiteralValue literal = terms.Literal(term);
                if (literal.Kind == LiteralKind.Nat) _text.Append(literal.AsBigInteger().ToString(CultureInfo.InvariantCulture));
                else _text.Append('"').Append(literal.Str).Append('"');
                return;
            }
            case ExprKind.Proj:
                Write(terms.ProjExpr(term), Atom);
                _text.Append('.').Append(terms.ProjIndex(term) + 1);
                return;
            case ExprKind.ForallE:
                Enclosed(0, least, () => WriteArrow(term));
                return;
            case ExprKind.Lam:
                Enclosed(0, least, () =>
                {
                    _text.Append("fun ");
                    ExprId body = Binders(term, ExprKind.Lam);
                    _text.Append(" => ");
                    Write(body, 0);
                });
                return;
            case ExprKind.LetE:
                Enclosed(0, least, () =>
                {
                    string name = NameFor(terms.BinderName(term));
                    _text.Append("let ").Append(name).Append(" := ");
                    Write(terms.LetValue(term), 0);
                    _text.Append("; ");
                    _scope.Add(name);
                    Write(terms.LetBody(term), 0);
                });
                return;
            case ExprKind.Const or ExprKind.App:
                WriteApplication(term, least);
                return;
            default:
                _text.Append('?');
                return;
        }
    }

    private void Enclosed(int level, int least, Action write)
    {
        int scope = _scope.Count;
        if (level < least) _text.Append('(');
        write();
        if (level < least) _text.Append(')');
        _scope.RemoveRange(scope, _scope.Count - scope);
    }

    private void WriteSort(ExprId term, int least)
    {
        LevelId level = terms.SortLevel(term);
        if (terms.Levels.IsZero(level)) _text.Append("Prop");
        else if (terms.Levels.Kind(level) == LevelKind.Succ && terms.Levels.IsZero(terms.Levels.ChildA(level))) _text.Append("Type");
        else Enclosed(Applied, least, () => _text.Append("Sort ").Append(terms.Levels.Format(level, names)));
    }

    private void WriteArrow(ExprId term)
    {
        if (terms.Binder(term) == BinderInfo.Default && !Uses(terms.BindingBody(term), 0))
        {
            Write(terms.BindingDomain(term), 26);
            _text.Append(" → ");
            _scope.Add("_");
            ExprId then = terms.BindingBody(term);
            if (terms.Kind(then) == ExprKind.ForallE) WriteArrow(then);
            else Write(then, 25);
            return;
        }
        _text.Append("∀ ");
        ExprId body = Binders(term, ExprKind.ForallE);
        _text.Append(", ");
        Write(body, 0);
    }

    /// <summary>Writes the variables of nested functions, those of one type together, and gives what is under them.</summary>
    private ExprId Binders(ExprId term, ExprKind kind)
    {
        // The brackets of a function's variable mean nothing, and the exporter keeps those of the first such term it meets.
        BinderInfo BracketsOf(ExprId binding) => kind == ExprKind.Lam ? BinderInfo.Default : terms.Binder(binding);
        bool first = true;
        while (terms.Kind(term) == kind && (first || kind == ExprKind.Lam || Uses(terms.BindingBody(term), 0) || terms.Binder(term) != BinderInfo.Default))
        {
            if (!first) _text.Append(' ');
            first = false;
            BinderInfo binder = BracketsOf(term);
            int from = _text.Length;
            Write(terms.BindingDomain(term), 0);
            string type = _text.ToString(from, _text.Length - from);
            _text.Length = from;
            _text.Append(binder switch { BinderInfo.Implicit => "{", BinderInfo.StrictImplicit => "⦃", BinderInfo.InstImplicit => "[", _ => "(" });
            while (true)
            {
                string name = NameFor(terms.BinderName(term));
                _text.Append(name).Append(' ');
                _scope.Add(name);
                ExprId next = terms.BindingBody(term);
                bool same = terms.Kind(next) == kind && BracketsOf(next) == binder && (kind == ExprKind.Lam || Uses(terms.BindingBody(next), 0))
                    && TextOf(terms.BindingDomain(next)) == type;
                term = next;
                if (!same) break;
            }
            _text.Append(": ").Append(type)
                .Append(binder switch { BinderInfo.Implicit => "}", BinderInfo.StrictImplicit => "⦄", BinderInfo.InstImplicit => "]", _ => ")" });
        }
        return term;
    }

    private string TextOf(ExprId term)
    {
        int from = _text.Length;
        Write(term, 0);
        string text = _text.ToString(from, _text.Length - from);
        _text.Length = from;
        return text;
    }

    private string NameFor(NameId name)
    {
        string wish = name.IsAnonymous ? "x" : LeanName.Format(names, name);
        // Where Lean makes a variable, it marks the name with the place in the file.
        int mark = wish.IndexOf("._@", StringComparison.Ordinal);
        if (mark > 0) wish = wish[..mark];
        string free = wish;
        for (int i = 1; _scope.Contains(free); i++) free = wish + "_" + i.ToString(CultureInfo.InvariantCulture);
        return free;
    }

    private void WriteApplication(ExprId term, int least)
    {
        var arguments = new List<ExprId>();
        ExprId head = term;
        while (terms.Kind(head) == ExprKind.App)
        {
            arguments.Add(terms.AppArg(head));
            head = terms.AppFn(head);
        }
        arguments.Reverse();
        if (terms.Kind(head) != ExprKind.Const)
        {
            Enclosed(Applied, least, () => WriteCall(() => Write(head, Applied), arguments));
            return;
        }

        string name = LeanName.Format(names, terms.ConstName(head));
        List<ExprId> shown = Explicit(terms.ConstName(head), arguments);
        // What is in something stands behind it in the term.
        if (name == "Membership.mem") shown.Reverse();
        if (Operators.TryGetValue(name, out (string Sign, int Level, int Left, int Right) sign) && shown.Count == 2)
        {
            Enclosed(sign.Level, least, () =>
            {
                Write(shown[0], sign.Left);
                _text.Append(' ').Append(sign.Sign).Append(' ');
                Write(shown[1], sign.Right);
            });
            return;
        }

        switch (name)
        {
            case "OfNat.ofNat" when arguments.Count == 3 && terms.Kind(arguments[1]) == ExprKind.Lit:
                Write(arguments[1], least);
                return;
            case "BitVec.ofNat" when arguments.Count == 2:
                Write(arguments[1], Atom);
                _text.Append('#');
                Write(arguments[0], Atom);
                return;
            // As C# writes them.
            // Of the many bits that stand for no number, C# has one.
            case "Dotnet.Double.mk" when arguments.Count == 1 && NumberIn(arguments[0]) is { } bits && bits <= ulong.MaxValue && (!double.IsNaN(BitConverter.UInt64BitsToDouble((ulong)bits)) || bits == BitConverter.DoubleToUInt64Bits(double.NaN)):
                _text.Append(BitConverter.UInt64BitsToDouble((ulong)bits).ToString("R", CultureInfo.InvariantCulture)).Append('d');
                return;
            case "Dotnet.Single.mk" when arguments.Count == 1 && NumberIn(arguments[0]) is { } bits && bits <= uint.MaxValue && (!float.IsNaN(BitConverter.UInt32BitsToSingle((uint)bits)) || bits == BitConverter.SingleToUInt32Bits(float.NaN)):
                _text.Append(BitConverter.UInt32BitsToSingle((uint)bits).ToString("R", CultureInfo.InvariantCulture)).Append('f');
                return;
            case "Dotnet.Decimal.of" or "Dotnet.Decimal.negative" when arguments.Count == 2 && NumberIn(arguments[0]) is { } digits && NumberIn(arguments[1]) is { } scale && scale <= 28:
            {
                string all = digits.ToString(CultureInfo.InvariantCulture).PadLeft((int)scale + 1, '0');
                _text.Append(name == "Dotnet.Decimal.of" ? "" : "-").Append(all.AsSpan(0, all.Length - (int)scale)).Append(scale.IsZero ? "" : ".").Append(all.AsSpan(all.Length - (int)scale)).Append('m');
                return;
            }
            case "Dotnet.BigInteger.of" or "Dotnet.BigInteger.negative" when arguments.Count == 1 && NumberIn(arguments[0]) is { } whole:
                _text.Append(name == "Dotnet.BigInteger.of" ? "" : "-").Append(whole.ToString(CultureInfo.InvariantCulture));
                return;
            case "Dotnet.Text.null" when arguments.Count == 0:
                _text.Append("null");
                return;
            case "Dotnet.Text.of" when arguments.Count == 1 && LettersIn(arguments[0]) is { } letters:
                _text.Append(CodeText.Of(letters));
                return;
            case "Exists" when arguments.Count == 2 && terms.Kind(arguments[1]) == ExprKind.Lam:
                Enclosed(0, least, () =>
                {
                    _text.Append("∃ ");
                    string variable = NameFor(terms.BinderName(arguments[1]));
                    _text.Append(variable).Append(" : ");
                    Write(terms.BindingDomain(arguments[1]), 0);
                    _text.Append(", ");
                    _scope.Add(variable);
                    Write(terms.BindingBody(arguments[1]), 0);
                });
                return;
            case "Prod.mk" when arguments.Count == 4:
                _text.Append('(');
                Write(arguments[2], 0);
                _text.Append(", ");
                Write(arguments[3], 0);
                _text.Append(')');
                return;
            case "Not" when shown.Count == 1:
                Enclosed(40, least, () => { _text.Append('¬'); Write(shown[0], 40); });
                return;
            case "Bool.not" when shown.Count == 1:
                Enclosed(40, least, () => { _text.Append('!'); Write(shown[0], 40); });
                return;
            case "Neg.neg" when shown.Count == 1:
                Enclosed(75, least, () => { _text.Append('-'); Write(shown[0], 75); });
                return;
            case "Complement.complement" when shown.Count == 1:
                Enclosed(100, least, () => { _text.Append("~~~"); Write(shown[0], 100); });
                return;
            case "ite" when arguments.Count == 5:
                Enclosed(0, least, () =>
                {
                    _text.Append("if ");
                    WriteCondition(arguments[1]);
                    _text.Append(" then ");
                    Write(arguments[3], 0);
                    _text.Append(" else ");
                    Write(arguments[4], 0);
                });
                return;
        }

        // A function of the namespace of its first argument's type is written behind it: x.toInt.
        int dot = name.LastIndexOf('.');
        bool behind = dot > 0 && shown.Count > 0 && FirstExplicitType(terms.ConstName(head)) == name[..dot];
        if (behind)
        {
            Enclosed(shown.Count == 1 ? Atom : Applied, least, () => WriteCall(() =>
            {
                Write(shown[0], Atom);
                _text.Append(name.AsSpan(dot));
            }, shown.GetRange(1, shown.Count - 1)));
            return;
        }
        name = name switch { "Max.max" => "max", "Min.min" => "min", _ => name };
        if (shown.Count == 0) _text.Append(name);
        else Enclosed(Applied, least, () => WriteCall(() => _text.Append(name), shown));
    }

    /// <summary>The number that a term writes out, as <c>5</c> or <c>5#64</c>. Null for any other term.</summary>
    private BigInteger? NumberIn(ExprId term)
    {
        if (terms.Kind(term) == ExprKind.Lit) return terms.Literal(term) is { Kind: LiteralKind.Nat } number ? number.AsBigInteger() : null;
        var arguments = new List<ExprId>();
        for (; terms.Kind(term) == ExprKind.App; term = terms.AppFn(term)) arguments.Add(terms.AppArg(term));
        if (terms.Kind(term) != ExprKind.Const) return null;
        // The last argument is the first one here.
        return LeanName.Format(names, terms.ConstName(term)) switch
        {
            "OfNat.ofNat" when arguments.Count == 3 => NumberIn(arguments[1]),
            "BitVec.ofNat" when arguments.Count == 2 => NumberIn(arguments[0]),
            _ => null,
        };
    }

    /// <summary>The text of an array of characters that is written out, or null.</summary>
    private string? LettersIn(ExprId array)
    {
        var letters = new StringBuilder();
        return Add(array) ? letters.ToString() : null;

        // A long one is put together from short ones.
        bool Add(ExprId part) => Call(part) switch
        {
            ("Array.append", [_, var first, var rest]) => Add(first) && Add(rest),
            ("List.toArray" or "Array.mk", [_, var list]) => AddList(list),
            _ => false,
        };

        bool AddList(ExprId list)
        {
            while (true)
            {
                switch (Call(list))
                {
                    case ("List.nil", _): return true;
                    case ("List.cons", [_, var letter, var rest]) when NumberIn(letter) is { } number && number <= char.MaxValue:
                        letters.Append((char)(int)number);
                        list = rest;
                        continue;
                    default: return false;
                }
            }
        }
    }

    /// <summary>The function that is called, if it has a name, and all that it is given.</summary>
    private (string? Function, List<ExprId> Arguments) Call(ExprId term)
    {
        var arguments = new List<ExprId>();
        for (; terms.Kind(term) == ExprKind.App; term = terms.AppFn(term)) arguments.Insert(0, terms.AppArg(term));
        return (terms.Kind(term) == ExprKind.Const ? LeanName.Format(names, terms.ConstName(term)) : null, arguments);
    }

    private void WriteCondition(ExprId condition)
    {
        // `if b` for a bool b says b = true.
        if (terms.Kind(condition) == ExprKind.App && terms.Kind(terms.AppArg(condition)) == ExprKind.Const
            && LeanName.Format(names, terms.ConstName(terms.AppArg(condition))) == "Bool.true"
            && terms.AppFn(condition) is var left && terms.Kind(left) == ExprKind.App)
            Write(terms.AppArg(left), 0);
        else Write(condition, 0);
    }

    private void WriteCall(Action function, List<ExprId> arguments)
    {
        function();
        foreach (ExprId argument in arguments)
        {
            _text.Append(' ');
            Write(argument, Atom);
        }
    }

    /// <summary>The arguments that are written, by the type of the function.</summary>
    private List<ExprId> Explicit(NameId function, List<ExprId> arguments)
    {
        if (typeOf(function) is not { } type) return arguments;
        var shown = new List<ExprId>();
        foreach (ExprId argument in arguments)
        {
            if (terms.Kind(type) != ExprKind.ForallE)
            {
                shown.Add(argument);
                continue;
            }
            if (terms.Binder(type) == BinderInfo.Default) shown.Add(argument);
            type = terms.BindingBody(type);
        }
        return shown;
    }

    private string? FirstExplicitType(NameId function)
    {
        if (typeOf(function) is not { } type) return null;
        while (terms.Kind(type) == ExprKind.ForallE && terms.Binder(type) != BinderInfo.Default) type = terms.BindingBody(type);
        if (terms.Kind(type) != ExprKind.ForallE) return null;
        ExprId head = terms.BindingDomain(type);
        while (terms.Kind(head) == ExprKind.App) head = terms.AppFn(head);
        return terms.Kind(head) == ExprKind.Const ? LeanName.Format(names, terms.ConstName(head)) : null;
    }

    /// <summary>Whether a variable occurs.</summary>
    private bool Uses(ExprId term, uint index)
    {
        if (terms.LooseBVars(term) <= index) return false;
        return terms.Kind(term) switch
        {
            ExprKind.BVar => terms.BVarIndex(term) == index,
            ExprKind.App => Uses(terms.AppFn(term), index) || Uses(terms.AppArg(term), index),
            ExprKind.Lam or ExprKind.ForallE => Uses(terms.BindingDomain(term), index) || Uses(terms.BindingBody(term), index + 1),
            ExprKind.LetE => Uses(terms.LetType(term), index) || Uses(terms.LetValue(term), index) || Uses(terms.LetBody(term), index + 1),
            ExprKind.Proj => Uses(terms.ProjExpr(term), index),
            _ => false,
        };
    }
}

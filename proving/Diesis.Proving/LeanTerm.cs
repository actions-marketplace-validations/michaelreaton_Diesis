// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using System.Numerics;
using System.Text;

namespace Diesis.Proving;

/// <summary>A variable that a function, a <c>let</c> or a function type binds. Two are the same only when they are one object.</summary>
internal sealed class LeanBinder(string name, LeanTerm type)
{
    public string Name { get; } = name;

    public LeanTerm Type { get; } = type;
}

/// <summary>How tightly a piece of Lean text holds together, for the parentheses around it.</summary>
internal enum LeanTightness
{
    /// <summary><c>if</c>, <c>let</c>, <c>fun</c>.</summary>
    Open = 0,

    /// <summary>An operator with its operands.</summary>
    Operator = 1,

    /// <summary>A function with its arguments.</summary>
    Application = 2,

    /// <summary>A number, or anything else that can be an argument.</summary>
    Atom = 3,

    /// <summary>A name, or anything in parentheses: what can stand before a dot.</summary>
    Name = 4,
}

/// <summary>
/// A term of Lean as the kernel holds it, together with the way it is written in a source file.
/// </summary>
/// <remarks>
/// The text for a person and the term for the comparison come from the same object. What Lean makes of the
/// text must be the term. If it is not, the comparison fails: such a fault costs a proof
/// that does not fit, and never lets a wrong one pass.
/// </remarks>
internal abstract class LeanTerm
{
    private protected LeanTerm()
    {
    }

    public static LeanTerm Const(string name, params int[] levels) => new LeanConst(name, levels);

    public static LeanTerm Variable(LeanBinder binder) => new LeanVariable(binder);

    public static LeanTerm Number(BigInteger value) => new LeanNumber(value);

    public static LeanTerm Text(string value) => new LeanText(value);

    public static LeanTerm Apply(LeanTerm function, params LeanTerm[] arguments)
    {
        LeanTerm result = function;
        foreach (LeanTerm argument in arguments) result = new LeanApplication(result, argument);
        return result;
    }

    public static LeanTerm Lambda(IReadOnlyList<LeanBinder> binders, LeanTerm body) => Bind(binders, body, isType: false);

    public static LeanTerm Arrow(IReadOnlyList<LeanBinder> binders, LeanTerm body) => Bind(binders, body, isType: true);

    public static LeanTerm Let(LeanBinder binder, LeanTerm value, LeanTerm body) => new LeanLet(binder, value, body);

    /// <summary>A term that is written in another way than as names and arguments.</summary>
    /// <param name="term">The term as the kernel has it.</param>
    /// <param name="format">The text, with <c>{0}</c> and so on for the parts.</param>
    /// <param name="tightness">How tightly the whole text holds together.</param>
    /// <param name="parts">What stands in the places, with the tightness each place asks for.</param>
    public static LeanTerm Written(LeanTerm term, string format, LeanTightness tightness, params (LeanTerm Term, LeanTightness Least)[] parts)
        => new LeanNotation(term, format, tightness, parts);

    /// <summary><c>if condition then first else second</c>, on lines of its own.</summary>
    public static LeanTerm Choice(LeanTerm term, LeanTerm condition, LeanTerm first, LeanTerm second)
        => new LeanChoice(term, condition, first, second);

    /// <summary>A structure by its fields, on one line or on one for each field.</summary>
    /// <param name="term">The term as the kernel has it.</param>
    /// <param name="from">A variable that has all fields that are not named here, or null when all are named.</param>
    /// <param name="fields">The fields that are named, each with its value.</param>
    public static LeanTerm Record(LeanTerm term, LeanTerm? from, IReadOnlyList<(string Name, LeanTerm Value)> fields) => new LeanRecord(term, from, fields);

    private static LeanTerm Bind(IReadOnlyList<LeanBinder> binders, LeanTerm body, bool isType)
    {
        LeanTerm result = body;
        for (int i = binders.Count - 1; i >= 0; i--) result = new LeanLambda(binders[i], result, isType);
        return result;
    }

    /// <summary>The text, beginning at the current place, with further lines indented by this many spaces.</summary>
    public string Write(int indent = 0)
    {
        // The first line stands as far to the right as the others.
        StringBuilder text = new StringBuilder().Append(' ', indent);
        WriteTo(text, indent, LeanTightness.Open);
        return text.ToString(indent, text.Length - indent);
    }

    internal abstract LeanTightness Tightness { get; }

    internal abstract void WriteBare(StringBuilder text, int indent);

    private bool? _needsLines;

    /// <summary>Whether the text has more than one line, wherever it stands. Each term finds it once:
    /// written out to see, every part would be written again for each term around it.</summary>
    internal bool NeedsLines => _needsLines ??= FindLines();

    /// <summary>Whether one of the parts needs lines, or the term itself always does.</summary>
    private protected abstract bool FindLines();

    internal void WriteTo(StringBuilder text, int indent, LeanTightness least)
    {
        if (Tightness >= least)
        {
            WriteBare(text, indent);
            return;
        }
        text.Append('(');
        WriteBare(text, indent + 1);
        text.Append(')');
    }

    /// <summary>How many characters the last line has.</summary>
    internal static int ColumnOf(StringBuilder text)
    {
        int column = 0;
        while (column < text.Length && text[text.Length - 1 - column] != '\n') column++;
        return column;
    }

    internal static void NewLine(StringBuilder text, int indent) => text.Append('\n').Append(' ', indent);
}

internal sealed class LeanConst(string name, int[] levels) : LeanTerm
{
    public string Name { get; } = name;

    /// <summary>Universe arguments. Models need none but numbers.</summary>
    public IReadOnlyList<int> Levels { get; } = levels;

    internal override LeanTightness Tightness => LeanTightness.Name;

    internal override void WriteBare(StringBuilder text, int indent) => text.Append(Name);

    private protected override bool FindLines() => false;
}

internal sealed class LeanVariable(LeanBinder binder) : LeanTerm
{
    public LeanBinder Binder { get; } = binder;

    internal override LeanTightness Tightness => LeanTightness.Name;

    internal override void WriteBare(StringBuilder text, int indent) => text.Append(Binder.Name);

    private protected override bool FindLines() => false;
}

/// <summary>A number literal of the kernel, without the function that makes a <c>Nat</c> of it.</summary>
internal sealed class LeanNumber(BigInteger value) : LeanTerm
{
    public BigInteger Value { get; } = value;

    internal override LeanTightness Tightness => LeanTightness.Atom;

    internal override void WriteBare(StringBuilder text, int indent) => text.Append(Value.ToString(CultureInfo.InvariantCulture));

    private protected override bool FindLines() => false;
}

/// <summary>A text literal of the kernel.</summary>
internal sealed class LeanText(string value) : LeanTerm
{
    public string Value { get; } = value;

    internal override LeanTightness Tightness => LeanTightness.Name;

    internal override void WriteBare(StringBuilder text, int indent)
    {
        text.Append('"');
        foreach (char letter in Value)
        {
            if (letter is '"' or '\\') text.Append('\\').Append(letter);
            else if (char.IsControl(letter)) text.Append("\\u").Append(((int)letter).ToString("x4", CultureInfo.InvariantCulture));
            else text.Append(letter);
        }
        text.Append('"');
    }

    private protected override bool FindLines() => false;
}

internal sealed class LeanApplication(LeanTerm function, LeanTerm argument) : LeanTerm
{
    public LeanTerm Function { get; } = function;

    public LeanTerm Argument { get; } = argument;

    internal override LeanTightness Tightness => LeanTightness.Application;

    internal override void WriteBare(StringBuilder text, int indent)
    {
        Function.WriteTo(text, indent, LeanTightness.Application);
        text.Append(' ');
        Argument.WriteTo(text, indent, LeanTightness.Atom);
    }

    private protected override bool FindLines() => Function.NeedsLines || Argument.NeedsLines;
}

internal sealed class LeanLambda(LeanBinder binder, LeanTerm body, bool isType) : LeanTerm
{
    public LeanBinder Binder { get; } = binder;

    public LeanTerm Body { get; } = body;

    /// <summary>Whether it is a function type and not a function.</summary>
    public bool IsType { get; } = isType;

    internal override LeanTightness Tightness => LeanTightness.Open;

    internal override void WriteBare(StringBuilder text, int indent)
    {
        text.Append(IsType ? "∀ (" : "fun (").Append(Binder.Name).Append(" : ");
        Binder.Type.WriteTo(text, indent, LeanTightness.Open);
        text.Append(')');
        LeanTerm body = Body;
        while (body is LeanLambda next && next.IsType == IsType)
        {
            text.Append(" (").Append(next.Binder.Name).Append(" : ");
            next.Binder.Type.WriteTo(text, indent, LeanTightness.Open);
            text.Append(')');
            body = next.Body;
        }
        text.Append(IsType ? "," : " =>");
        NewLine(text, indent + 2);
        body.WriteTo(text, indent + 2, LeanTightness.Open);
    }

    private protected override bool FindLines() => true;
}

internal sealed class LeanLet(LeanBinder binder, LeanTerm value, LeanTerm body) : LeanTerm
{
    public LeanBinder Binder { get; } = binder;

    public LeanTerm Value { get; } = value;

    public LeanTerm Body { get; } = body;

    internal override LeanTightness Tightness => LeanTightness.Open;

    internal override void WriteBare(StringBuilder text, int indent)
    {
        text.Append("let ").Append(Binder.Name);
        // A function has its variables before the colon, and its own lines.
        LeanTerm type = Binder.Type;
        LeanTerm value = Value;
        while (value is LeanLambda { IsType: false } function && type is LeanLambda { IsType: true } arrow)
        {
            text.Append(" (").Append(function.Binder.Name).Append(" : ");
            function.Binder.Type.WriteTo(text, indent, LeanTightness.Open);
            text.Append(')');
            type = arrow.Body;
            value = function.Body;
        }
        text.Append(" : ");
        type.WriteTo(text, indent, LeanTightness.Open);
        text.Append(" :=");
        if (value.NeedsLines) NewLine(text, indent + 2);
        else text.Append(' ');
        value.WriteTo(text, indent + 2, LeanTightness.Open);
        NewLine(text, indent);
        Body.WriteTo(text, indent, LeanTightness.Open);
    }

    private protected override bool FindLines() => true;
}

internal sealed class LeanNotation(LeanTerm term, string format, LeanTightness tightness, (LeanTerm Term, LeanTightness Least)[] parts) : LeanTerm
{
    /// <summary>What the text stands for.</summary>
    public LeanTerm Term { get; } = term;

    /// <summary>The text, with <c>{0}</c> and so on for the parts.</summary>
    public string Format => format;

    internal override LeanTightness Tightness => tightness;

    internal override void WriteBare(StringBuilder text, int indent)
    {
        for (int i = 0; i < format.Length; i++)
        {
            if (format[i] != '{')
            {
                text.Append(format[i]);
                continue;
            }
            int end = format.IndexOf('}', i);
            (LeanTerm part, LeanTightness least) = parts[int.Parse(format.AsSpan(i + 1, end - i - 1), NumberStyles.None, CultureInfo.InvariantCulture)];
            part.WriteTo(text, indent, least);
            i = end;
        }
    }

    private protected override bool FindLines()
    {
        if (format.Contains('\n', StringComparison.Ordinal)) return true;
        for (int i = 0; i < parts.Length; i++)
        {
            if (parts[i].Term.NeedsLines && format.Contains($"{{{i}}}", StringComparison.Ordinal)) return true;
        }
        return false;
    }
}

internal sealed class LeanRecord(LeanTerm term, LeanTerm? from, IReadOnlyList<(string Name, LeanTerm Value)> fields) : LeanTerm
{
    public LeanTerm Term { get; } = term;

    /// <summary>The whole text when it is one line, found together with the answer whether it is.</summary>
    private string? _line;

    internal override LeanTightness Tightness => LeanTightness.Name;

    internal override void WriteBare(StringBuilder text, int indent)
    {
        if (!NeedsLines)
        {
            text.Append(_line);
            return;
        }
        text.Append(Start());
        for (int i = 0; i < fields.Count; i++)
        {
            NewLine(text, indent + 2);
            text.Append(fields[i].Name).Append(" := ");
            fields[i].Value.WriteTo(text, indent + 4, LeanTightness.Open);
            text.Append(i == fields.Count - 1 ? " }" : ",");
        }
    }

    private string Start() => from is null ? "{" : $"{{ {from.Write()} with";

    private protected override bool FindLines()
    {
        // Without fields the braces would be an empty set.
        if (fields.Count == 0)
        {
            _line = "⟨⟩";
            return false;
        }
        if (from is { NeedsLines: true } || fields.Any(static f => f.Value.NeedsLines)) return true;
        string line = $"{Start()} {string.Join(", ", fields.Select(static f => $"{f.Name} := {f.Value.Write()}"))} }}";
        if (line.Length > 100) return true;
        _line = line;
        return false;
    }
}

internal sealed class LeanChoice(LeanTerm term, LeanTerm condition, LeanTerm first, LeanTerm second) : LeanTerm
{
    public LeanTerm Term { get; } = term;

    internal override LeanTightness Tightness => LeanTightness.Open;

    internal override void WriteBare(StringBuilder text, int indent)
    {
        // The other branch stands under the `if`, wherever that is on its line.
        WriteAt(text, ColumnOf(text));
    }

    private void WriteAt(StringBuilder text, int indent)
    {
        text.Append("if ");
        condition.WriteTo(text, indent, LeanTightness.Operator);
        text.Append(" then");
        Branch(first);
        NewLine(text, indent);
        text.Append("else");
        // A chain of questions reads as a list and stays at the same depth.
        if (second is LeanChoice next)
        {
            text.Append(' ');
            next.WriteAt(text, indent);
        }
        else
        {
            Branch(second);
        }

        void Branch(LeanTerm branch)
        {
            // What needs several lines begins on its own.
            if (branch.NeedsLines) NewLine(text, indent + 2);
            else text.Append(' ');
            branch.WriteTo(text, indent + 2, LeanTightness.Open);
        }
    }

    private protected override bool FindLines() => true;
}

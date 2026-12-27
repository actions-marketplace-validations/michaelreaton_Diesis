// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Numerics;

namespace Diesis.Largo;

/// <summary>
/// What programs give, each fact made by one rule from facts that are already there. Nothing else can make a fact, so whoever asks for them, in whatever order, cannot make a wrong one.
/// </summary>
/// <remarks>A rule that does not fit throws. Do not use an object any more in which a call has thrown.</remarks>
public sealed class Machine
{
    private const int SizeLimit = 1 << 28;
    private const int StackSize = 1 << 12;

    /// <summary>The longest list that <see cref="ListGives"/> takes.</summary>
    public const int ShortList = 16;
    private const int DigitsBase = 1 << 30;

    /// <summary>The operations refuse numbers with more bits, so none comes near the largest size of <see cref="BigInteger"/>.</summary>
    private const int LengthLimit = 1 << 29;
    private const int PowerLimit = 1 << 25;

    // The steps that make no part of a program.
    private const int NumberStep = 11;
    private const int DigitsStep = 12;
    private const int TreeStep = 13;
    private const int NothingStep = 14;
    private const int ListedStep = 15;
    private const int FunctionStep = 16;

    private readonly ValueTable _values = new();
    private readonly List<CodeNode> _code = [];
    private readonly List<int> _functions = [];
    private readonly List<Evaluation> _facts = [];
    private int _pins = -1;
    private int _environment;

    // Values.

    public ValueNode Value(int value) => _values.Node(value);
    public int Number(BigInteger number) => _values.Number(number);
    public int Tree(int tag, int branches) => _values.Tree(tag, branches);
    public int Nothing() => _values.Nothing();
    public int Listed(int first, int others) => _values.Listed(first, others);

    // The program. It is read once and stays.

    public CodeNode Code(int code) => _code[code];
    public int Function(int function) => _functions[function];

    /// <summary>A machine with the program that the proof speaks about. This is the only way to a machine: the constructor is private.</summary>
    public static Machine Checked() => new(CheckedProgram.Numbers());

    /// <param name="words">The program, two numbers for each step. A step takes what it needs from one of two stacks, of programs and of values, and puts what it makes on one. The first number says what that is, a <see cref="CodeKind"/> or what comes after them, and the second one belongs to it.</param>
    private Machine(int[] words)
    {
        int[] codes = new int[StackSize];
        int[] values = new int[StackSize];
        int codeTop = 0;
        int valueTop = 0;
        for (int i = 0; i < words.Length - 1; i += 2)
        {
            int kind = words[i];
            int number = words[i + 1];
            Fits(number >= 0);
            if (kind == (int)CodeKind.Local) codes[codeTop++] = AddCode(CodeKind.Local, number, 0, 0);
            else if (kind == (int)CodeKind.Quote) codes[codeTop++] = AddCode(CodeKind.Quote, values[--valueTop], 0, 0);
            else if (kind == (int)CodeKind.Build) codes[codeTop - 1] = AddCode(CodeKind.Build, number, List(codes[codeTop - 1]), 0);
            else if (kind == (int)CodeKind.Choose)
            {
                codeTop--;
                codes[codeTop - 1] = AddCode(CodeKind.Choose, codes[codeTop - 1], List(codes[codeTop]), 0);
            }
            else if (kind == (int)CodeKind.Count)
            {
                codeTop -= 2;
                codes[codeTop - 1] = AddCode(CodeKind.Count, codes[codeTop - 1], codes[codeTop], codes[codeTop + 1]);
            }
            else if (kind == (int)CodeKind.Let)
            {
                codeTop--;
                codes[codeTop - 1] = AddCode(CodeKind.Let, codes[codeTop - 1], codes[codeTop], 0);
            }
            else if (kind == (int)CodeKind.Call) codes[codeTop - 1] = AddCode(CodeKind.Call, number, List(codes[codeTop - 1]), 0);
            else if (kind == (int)CodeKind.Operate) codes[codeTop - 1] = AddCode(CodeKind.Operate, number, List(codes[codeTop - 1]), 0);
            else if (kind == (int)CodeKind.Nothing) codes[codeTop++] = AddCode(CodeKind.Nothing, 0, 0, 0);
            else if (kind == (int)CodeKind.Listed)
            {
                codeTop--;
                codes[codeTop - 1] = AddCode(CodeKind.Listed, codes[codeTop - 1], List(codes[codeTop]), 0);
            }
            else if (kind == (int)CodeKind.Never) codes[codeTop++] = AddCode(CodeKind.Never, 0, 0, 0);
            else if (kind == NumberStep) values[valueTop++] = _values.Number(number);
            else if (kind == DigitsStep) values[valueTop - 1] = _values.Number(GetValue(values[valueTop - 1], ValueKind.Number).Number * DigitsBase + number);
            else if (kind == TreeStep) values[valueTop - 1] = _values.Tree(number, values[valueTop - 1]);
            else if (kind == NothingStep) values[valueTop++] = _values.Nothing();
            else if (kind == ListedStep)
            {
                valueTop--;
                values[valueTop - 1] = _values.Listed(values[valueTop - 1], values[valueTop]);
            }
            else
            {
                Fits(kind == FunctionStep && _functions.Count < SizeLimit);
                _functions.Add(codes[--codeTop]);
            }
        }
        int none = Truth(false);
        _environment = _values.Tree(0, _values.Listed(none, _values.Listed(none, _values.Nothing())));
    }

    private int AddCode(CodeKind kind, int first, int second, int third)
    {
        Fits(_code.Count < SizeLimit);
        _code.Add(new CodeNode(kind, first, second, third));
        return _code.Count - 1;
    }

    /// <summary>This program, which is refused if it is no list.</summary>
    private int List(int code)
    {
        CodeKind kind = _code[code].Kind;
        Fits(kind == CodeKind.Nothing || kind == CodeKind.Listed);
        return code;
    }

    // What has been declared.

    /// <summary>The values that some checks compare with, or a negative number if none have been read.</summary>
    public int Pins() => _pins;

    /// <summary>All that has been accepted.</summary>
    public int Environment() => _environment;

    /// <summary>The pins are what the second function of the program gives.</summary>
    public void UsePins(int fact)
    {
        Evaluation read = _facts[fact];
        Fits(_pins < 0 && read.Code == _functions[1]);
        ValueNode locals = GetValue(read.Locals, ValueKind.Listed);
        GetValue(locals.Second, ValueKind.Nothing);
        _pins = Answer(read.Value);
    }

    /// <summary>A declaration is accepted if the first function of the program, for the pins, all that has been accepted before and the declaration, gives what is accepted then.</summary>
    public void Declare(int fact)
    {
        Evaluation check = _facts[fact];
        Fits(_pins >= 0 && check.Code == _functions[0]);
        ValueNode locals = GetValue(check.Locals, ValueKind.Listed);
        ValueNode others = GetValue(locals.Second, ValueKind.Listed);
        ValueNode last = GetValue(others.Second, ValueKind.Listed);
        GetValue(last.Second, ValueKind.Nothing);
        Fits(locals.First == _pins && others.First == _environment);
        _environment = Answer(check.Value);
    }

    /// <summary>Throws if one of these declarations is not stored in what has been accepted. The third function of the program says it for one declaration, and each needs a fact of its own.</summary>
    /// <param name="declarations">The declarations, such as all that a file has.</param>
    /// <param name="facts">In each place the fact for the declaration there.</param>
    public void RequireStored(int[] declarations, int[] facts)
    {
        for (int i = 0; i < declarations.Length; i++)
        {
            Evaluation check = _facts[facts[i]];
            Fits(check.Code == _functions[2]);
            ValueNode locals = GetValue(check.Locals, ValueKind.Listed);
            ValueNode last = GetValue(locals.Second, ValueKind.Listed);
            GetValue(last.Second, ValueKind.Nothing);
            Fits(locals.First == _environment && last.First == declarations[i]);
            Answer(check.Value);
        }
    }

    /// <summary>What an answer holds that is no error.</summary>
    private int Answer(int value)
    {
        ValueNode answer = GetValue(value, ValueKind.Tree);
        Fits(answer.First == 1);
        ValueNode parts = GetValue(answer.Second, ValueKind.Listed);
        GetValue(parts.Second, ValueKind.Nothing);
        return parts.First;
    }

    // Facts.

    public Evaluation Fact(int fact) => _facts[fact];

    public int FactCount() => _facts.Count;

    /// <summary>All facts are forgotten. The values and the program stay.</summary>
    public void Forget() => _facts.Clear();

    public int LocalGives(int locals, int code)
    {
        CodeNode node = Get(code, CodeKind.Local);
        return State(locals, code, LocalValue(locals, node.First));
    }

    private int LocalValue(int locals, int place)
    {
        ArgumentOutOfRangeException.ThrowIfNegative(place);
        int rest = locals;
        for (int i = 0; i < place; i++) rest = GetValue(rest, ValueKind.Listed).Second;
        return GetValue(rest, ValueKind.Listed).First;
    }

    public int QuoteGives(int locals, int code)
    {
        CodeNode node = Get(code, CodeKind.Quote);
        _values.Node(locals);
        return State(locals, code, node.First);
    }

    public int NothingGives(int locals, int code)
    {
        Get(code, CodeKind.Nothing);
        _values.Node(locals);
        return State(locals, code, _values.Nothing());
    }

    public int ListedGives(int code, int first, int others)
    {
        CodeNode node = Get(code, CodeKind.Listed);
        Evaluation one = _facts[first];
        Evaluation rest = _facts[others];
        Fits(one.Code == node.First && rest.Code == node.Second && one.Locals == rest.Locals);
        return State(one.Locals, code, _values.Listed(one.Value, rest.Value));
    }

    /// <summary>What a short list of programs gives, in one step. Locals and quoted values are looked up here. Each other program of the list needs a fact, in the order of the list.</summary>
    /// <param name="others">The facts for the programs that are neither. They begin at <paramref name="start"/>.</param>
    public int ListGives(int locals, int code, int[] others, int start)
    {
        _values.Node(locals);
        int[] values = new int[ShortList];
        int count = 0;
        int next = start;
        int rest = code;
        while (_code[rest].Kind != CodeKind.Nothing)
        {
            CodeNode list = Get(rest, CodeKind.Listed);
            CodeNode item = _code[list.First];
            if (item.Kind == CodeKind.Local) values[count] = LocalValue(locals, item.First);
            else if (item.Kind == CodeKind.Quote) values[count] = item.First;
            else
            {
                Evaluation one = _facts[others[next]];
                Fits(one.Code == list.First && one.Locals == locals);
                values[count] = one.Value;
                next++;
            }
            count++;
            rest = list.Second;
        }
        int result = _values.Nothing();
        while (count > 0)
        {
            count--;
            result = _values.Listed(values[count], result);
        }
        return State(locals, code, result);
    }

    public int BuildGives(int code, int branches)
    {
        CodeNode node = Get(code, CodeKind.Build);
        Evaluation list = _facts[branches];
        Fits(list.Code == node.Second);
        return State(list.Locals, code, _values.Tree(node.First, list.Value));
    }

    /// <summary>The program for the tag of the subject, with the branches of the subject before the other locals.</summary>
    public int ChooseGives(int code, int subject, int chosen)
    {
        CodeNode node = Get(code, CodeKind.Choose);
        Evaluation looked = _facts[subject];
        Evaluation taken = _facts[chosen];
        Fits(looked.Code == node.First);
        ValueNode tree = GetValue(looked.Value, ValueKind.Tree);
        Fits(taken.Code == Alternative(node.Second, tree.First));
        IsJoined(taken.Locals, tree.Second, looked.Locals);
        return State(looked.Locals, code, taken.Value);
    }

    public int CountGivesForZero(int code, int subject, int chosen)
    {
        CodeNode node = Get(code, CodeKind.Count);
        Evaluation looked = _facts[subject];
        Evaluation taken = _facts[chosen];
        Fits(looked.Code == node.First && taken.Code == node.Second && taken.Locals == looked.Locals);
        Fits(GetValue(looked.Value, ValueKind.Number).Number.IsZero);
        return State(looked.Locals, code, taken.Value);
    }

    public int CountGivesForOthers(int code, int subject, int chosen)
    {
        CodeNode node = Get(code, CodeKind.Count);
        Evaluation looked = _facts[subject];
        Evaluation taken = _facts[chosen];
        Fits(looked.Code == node.First && taken.Code == node.Third);
        ValueNode locals = GetValue(taken.Locals, ValueKind.Listed);
        Fits(locals.Second == looked.Locals);
        BigInteger before = GetValue(locals.First, ValueKind.Number).Number;
        Fits(GetValue(looked.Value, ValueKind.Number).Number == before + 1);
        return State(looked.Locals, code, taken.Value);
    }

    public int LetGives(int code, int value, int body)
    {
        CodeNode node = Get(code, CodeKind.Let);
        Evaluation local = _facts[value];
        Evaluation result = _facts[body];
        Fits(local.Code == node.First && result.Code == node.Second);
        ValueNode locals = GetValue(result.Locals, ValueKind.Listed);
        Fits(locals.First == local.Value && locals.Second == local.Locals);
        return State(local.Locals, code, result.Value);
    }

    public int CallGives(int code, int arguments, int body)
    {
        CodeNode node = Get(code, CodeKind.Call);
        Evaluation given = _facts[arguments];
        Evaluation result = _facts[body];
        Fits(given.Code == node.Second && result.Code == _functions[node.First] && result.Locals == given.Value);
        return State(given.Locals, code, result.Value);
    }

    public int OperateGives(int code, int arguments)
    {
        CodeNode node = Get(code, CodeKind.Operate);
        Evaluation given = _facts[arguments];
        Fits(given.Code == node.Second);
        ValueNode first = GetValue(given.Value, ValueKind.Listed);
        ValueNode others = _values.Node(first.Second);
        int second = others.Kind == ValueKind.Listed ? others.First : -1;
        if (others.Kind == ValueKind.Listed) GetValue(others.Second, ValueKind.Nothing);
        return State(given.Locals, code, Result((Operation)node.First, first.First, second));
    }

    /// <summary>What an operation gives. There is no second value if <paramref name="second"/> is negative.</summary>
    private int Result(Operation operation, int first, int second)
    {
        if (second < 0) return ResultOfOne(operation, first);
        if (operation == Operation.Same)
        {
            if (first == second) return Truth(true);
            Fits(IsDifferent(first, second));
            return Truth(false);
        }
        if (operation == Operation.Part) return Part(first, GetValue(second, ValueKind.Number).Number);
        if (operation == Operation.Find) return Find(first, second);
        BigInteger one = GetValue(first, ValueKind.Number).Number;
        BigInteger two = GetValue(second, ValueKind.Number).Number;
        if (operation == Operation.Less) return Truth(one < two);
        if (operation == Operation.LessOrEqual) return Truth(one <= two);
        return _values.Number(Calculate(operation, one, two));
    }

    private int ResultOfOne(Operation operation, int first)
    {
        ValueNode node = _values.Node(first);
        if (operation == Operation.Tag && node.Kind == ValueKind.Number) return _values.Number(0);
        if (operation == Operation.Tag)
        {
            Fits(node.Kind == ValueKind.Tree);
            return _values.Number(node.First + BigInteger.One);
        }
        Fits(node.Kind == ValueKind.Number);
        if (operation == Operation.AsNumber) return first;
        Fits(operation == Operation.Logarithm);
        if (node.Number.IsZero) return _values.Number(0);
        return _values.Number(node.Number.GetBitLength() - 1);
    }

    private static BigInteger Calculate(Operation operation, BigInteger one, BigInteger two)
    {
        long length = one.GetBitLength();
        Fits(length <= LengthLimit && two.GetBitLength() <= LengthLimit);
        if (operation == Operation.Add) return one + two;
        if (operation == Operation.Subtract) return one < two ? 0 : one - two;
        if (operation == Operation.Multiply) return one * two;
        if (operation == Operation.Divide) return two.IsZero ? 0 : one / two;
        if (operation == Operation.Remainder) return two.IsZero ? one : one % two;
        if (operation == Operation.Larger) return one < two ? two : one;
        if (operation == Operation.Smaller) return one < two ? one : two;
        if (operation == Operation.Power)
        {
            int times = (int)two;
            Fits((length / 32 + 1) * times <= PowerLimit);
            return BigInteger.Pow(one, times);
        }
        if (operation == Operation.CommonDivisor) return BigInteger.GreatestCommonDivisor(one, two);
        if (operation == Operation.And) return one & two;
        if (operation == Operation.Or) return one | two;
        if (operation == Operation.Xor) return one ^ two;
        if (operation == Operation.ShiftLeft)
        {
            int places = (int)two;
            Fits(places <= LengthLimit);
            return one << places;
        }
        Fits(operation == Operation.ShiftRight);
        return one >> (int)two;
    }

    private int Truth(bool truth) => _values.Tree(truth ? 1 : 0, _values.Nothing());

    private int Part(int tree, BigInteger place)
    {
        int rest = GetValue(tree, ValueKind.Tree).Second;
        int left = (int)place;
        for (; left > 0; left--) rest = GetValue(rest, ValueKind.Listed).Second;
        return GetValue(rest, ValueKind.Listed).First;
    }

    /// <summary>The first element with this key in a list, as an optional value. The key of an element is the first part of its first part.</summary>
    private int Find(int list, int key)
    {
        ValueNode here = GetValue(list, ValueKind.Tree);
        while (here.First != 0)
        {
            Fits(here.First == 1);
            ValueNode parts = GetValue(here.Second, ValueKind.Listed);
            ValueNode others = GetValue(parts.Second, ValueKind.Listed);
            GetValue(others.Second, ValueKind.Nothing);
            int name = GetFirstPart(GetFirstPart(parts.First));
            if (name == key) return _values.Tree(1, _values.Listed(parts.First, _values.Nothing()));
            Fits(IsDifferent(name, key));
            here = GetValue(others.First, ValueKind.Tree);
        }
        GetValue(here.Second, ValueKind.Nothing);
        return _values.Tree(0, _values.Nothing());
    }

    private int GetFirstPart(int tree) => GetValue(GetValue(tree, ValueKind.Tree).Second, ValueKind.Listed).First;

    /// <summary>Whether a difference between two values is found. It goes down to one place where they are not the same.</summary>
    private bool IsDifferent(int first, int second)
    {
        while (first != second)
        {
            ValueNode one = _values.Node(first);
            ValueNode two = _values.Node(second);
            if (one.Kind != two.Kind) return one.Kind == ValueKind.Number || two.Kind == ValueKind.Number || one.Kind != ValueKind.Tree && two.Kind != ValueKind.Tree;
            if (one.Kind == ValueKind.Number) return one.Number != two.Number;
            if (one.Kind == ValueKind.Nothing) return false;
            if (one.Kind == ValueKind.Tree && one.First != two.First) return true;
            bool inFirst = one.Kind == ValueKind.Listed && one.First != two.First;
            first = inFirst ? one.First : one.Second;
            second = inFirst ? two.First : two.Second;
        }
        return false;
    }

    /// <summary>The program at this place of a list of programs.</summary>
    private int Alternative(int list, int place)
    {
        int rest = list;
        for (int i = 0; i < place; i++) rest = Get(rest, CodeKind.Listed).Second;
        return Get(rest, CodeKind.Listed).First;
    }

    /// <summary>The first list is the second one with the third one behind it.</summary>
    private void IsJoined(int whole, int front, int back)
    {
        while (_values.Node(front).Kind == ValueKind.Listed)
        {
            ValueNode one = _values.Node(front);
            ValueNode two = GetValue(whole, ValueKind.Listed);
            Fits(one.First == two.First);
            front = one.Second;
            whole = two.Second;
        }
        Fits(whole == back);
    }

    private CodeNode Get(int code, CodeKind kind)
    {
        CodeNode node = _code[code];
        Fits(node.Kind == kind);
        return node;
    }

    private ValueNode GetValue(int value, ValueKind kind)
    {
        ValueNode node = _values.Node(value);
        Fits(node.Kind == kind);
        return node;
    }

    private int State(int locals, int code, int value)
    {
        Fits(_facts.Count < SizeLimit);
        _facts.Add(new Evaluation(locals, code, value));
        return _facts.Count - 1;
    }

    private static void Fits(bool holds)
    {
        if (!holds) throw new InvalidOperationException("This rule does not fit here.");
    }
}

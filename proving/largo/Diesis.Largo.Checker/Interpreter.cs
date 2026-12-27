// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Numerics;

namespace Diesis.Largo;

/// <summary>A part of the program that gives nothing.</summary>
/// <param name="locals">The locals at this place.</param>
public sealed class NoRuleException(int locals) : Exception("No rule says that this gives anything.")
{
    public int Locals { get; } = locals;
}

/// <summary>Looks for the facts that say what a program gives. Nothing is proved about this class, and nothing needs it: a fact that it asks for wrongly is refused by <see cref="Machine"/>.</summary>
public sealed class Interpreter(Machine machine)
{
    private readonly Dictionary<(int Function, int Locals), int> _known = [];

    internal const string TooManyFacts = "The search needs more facts than allowed.";

    public long Calls { get; private set; }

    /// <summary>The search gives up when the machine holds more facts than this.</summary>
    public long MostFacts { get; set; } = long.MaxValue;

    /// <summary>The fact about this program with these locals. An exception says that none was found.</summary>
    public int Evaluate(int locals, int code)
    {
        if (machine.FactCount() > MostFacts) throw new DeclinedException(TooManyFacts);
        CodeNode node = machine.Code(code);
        switch (node.Kind)
        {
            case CodeKind.Local:
                return machine.LocalGives(locals, code);
            case CodeKind.Quote:
                return machine.QuoteGives(locals, code);
            case CodeKind.Nothing:
                return machine.NothingGives(locals, code);
            case CodeKind.Listed:
            {
                int length = 0;
                int needed = 0;
                int rest = code;
                for (CodeNode list = node; list.Kind == CodeKind.Listed; list = machine.Code(rest))
                {
                    length++;
                    if (machine.Code(list.First).Kind is not (CodeKind.Local or CodeKind.Quote)) needed++;
                    rest = list.Second;
                }
                if (length <= Machine.ShortList)
                {
                    int[] facts = needed == 0 ? [] : new int[needed];
                    int found = 0;
                    rest = code;
                    for (CodeNode list = node; found < needed; list = machine.Code(rest))
                    {
                        if (machine.Code(list.First).Kind is not (CodeKind.Local or CodeKind.Quote)) facts[found++] = Evaluate(locals, list.First);
                        rest = list.Second;
                    }
                    return machine.ListGives(locals, code, facts, 0);
                }
                int first = Evaluate(locals, node.First);
                return machine.ListedGives(code, first, Evaluate(locals, node.Second));
            }
            case CodeKind.Build:
                return machine.BuildGives(code, Evaluate(locals, node.Second));
            case CodeKind.Choose:
            {
                int subject = Evaluate(locals, node.First);
                ValueNode tree = machine.Value(machine.Fact(subject).Value);
                int alternatives = node.Second;
                for (int i = 0; i < tree.First; i++) alternatives = machine.Code(alternatives).Second;
                return machine.ChooseGives(code, subject, Evaluate(Join(tree.Second, locals), machine.Code(alternatives).First));
            }
            case CodeKind.Count:
            {
                int subject = Evaluate(locals, node.First);
                BigInteger number = machine.Value(machine.Fact(subject).Value).Number;
                if (number.IsZero) return machine.CountGivesForZero(code, subject, Evaluate(locals, node.Second));
                return machine.CountGivesForOthers(code, subject, Evaluate(machine.Listed(machine.Number(number - 1), locals), node.Third));
            }
            case CodeKind.Let:
            {
                int value = Evaluate(locals, node.First);
                return machine.LetGives(code, value, Evaluate(machine.Listed(machine.Fact(value).Value, locals), node.Second));
            }
            case CodeKind.Call:
            {
                int arguments = Evaluate(locals, node.Second);
                int given = machine.Fact(arguments).Value;
                if (!_known.TryGetValue((node.First, given), out int body))
                {
                    Calls++;
                    body = Evaluate(given, machine.Function(node.First));
                    _known[(node.First, given)] = body;
                }
                return machine.CallGives(code, arguments, body);
            }
            case CodeKind.Operate:
                return machine.OperateGives(code, Evaluate(locals, node.Second));
            default:
                throw new NoRuleException(locals);
        }
    }

    public void Forget()
    {
        _known.Clear();
        machine.Forget();
    }

    private int Join(int front, int back)
    {
        ValueNode node = machine.Value(front);
        return node.Kind == ValueKind.Nothing ? back : machine.Listed(node.First, Join(node.Second, back));
    }
}

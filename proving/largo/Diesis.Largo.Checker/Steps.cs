// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Numerics;
using System.Runtime.CompilerServices;
using Diesis.Rules;

namespace Diesis.Largo;

/// <summary>Prepares each step that the search wants to take, and lets the rules check it.</summary>
/// <remarks>
/// Nothing is proved about this class, and nothing needs to be: only <see cref="Rules.Rules"/> makes terms and facts, and it refuses a wrong step.
/// A term and a fact are numbers. The fact 0 says that something is the same as before. A list of values has its last value first.
/// </remarks>
public sealed partial class Steps
{
    /// <summary>A declaration that needs more terms is for the interpreter alone. These take about 6 GB, so the interpreter has room beside them in 16 GB.</summary>
    /// <remarks>The largest search that was measured has 62.7 million terms (<c>magma-list-pair-n21</c> of the Lean Kernel Arena).</remarks>
    public const int MostTerms = 1 << 26;

    /// <summary>A declaration that needs more facts is for the interpreter alone, too: a search can go on without an end and make no new term.</summary>
    /// <remarks>The largest number that was measured is 47.7 million (<c>magma-list-deep-n36</c> of the Lean Kernel Arena).</remarks>
    public const int MostFacts = 1 << 26;

    /// <summary>Marks a term that nobody finds again.</summary>
    private const int Alone = -1;

    private readonly Rules.Rules _rules;

    // Finds terms again: the first term of each chain, and for each term the next one.
    private int[] _heads = new int[1 << 17];
    private int[] _next = new int[1 << 16];

    // Numbers that do not fit into a term, in the order in which they came.
    private readonly List<BigInteger> _largeNumbers = [];
    private readonly Dictionary<BigInteger, int> _largeNumberTerms = [];

    public Steps(Rules.Rules rules)
    {
        _rules = rules;
        Zero = Zeroth();
        NoValues = Enter(Kinds.NoValues, 0, 0, 0, _rules.AddNoValues());
        NoLevels = Enter(Kinds.NoLevels, 0, 0, 0, _rules.AddNoLevels());
    }

    public int Zero { get; }
    public int NoValues { get; }
    public int NoLevels { get; }
    public KnownConstants Constants { get; } = new();

    /// <summary>For how many terms there is room, and who wants to know when it grows.</summary>
    public int Room { get; private set; } = 1 << 16;
    public Action<int>? Grown { get; set; }
    public int TermCount => _rules.NodeCount;
    public int LargeNumberCount => _largeNumbers.Count;

    // Names that the rules know. Zero is none.
    public int NatName { get; set; }
    public int ZeroName { get; set; }
    public int SuccessorName { get; set; }
    public int StringName { get; set; }

    /// <summary>The terms for true and false.</summary>
    public int True { get; set; }
    public int False { get; set; }

    /// <summary>Which calculation with numbers the constant with this name is.</summary>
    public Dictionary<int, int> Operations { get; } = [];

    /// <summary>Places for arguments and facts, used like a stack.</summary>
    public int[] Slots { get; } = new int[1 << 24];
    public int Top { get; set; }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public Node Term(int term) => _rules.Term(term);

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public int Kind(int term) => _rules.Term(term).Kind;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public Fact Fact(int fact) => _rules.Fact(fact);

    /// <summary>The right side of a fact: what something reduces to, or the type of something.</summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public int Right(int fact) => _rules.Fact(fact).Right;

    /// <summary>What the term becomes by this fact.</summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public int After(int fact, int term) => fact == 0 ? term : _rules.Fact(fact).Right;

    /// <summary>The rules have taken a step.</summary>
    private int Must(int step)
    {
        if (step == 0) throw new NoAnswerException("a step is wrong");
        if (_rules.FactCount >= MostFacts) throw new NoAnswerException("too many facts");
        return step;
    }

    /// <summary>The rules keep all terms that there are now.</summary>
    public void Keep() => _rules.Keep();

    // ---- terms

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static uint Hash(int kind, int first, int second, int third)
    {
        ulong hash = ((ulong)(uint)first * 0x9E3779B97F4A7C15UL) ^ ((ulong)(uint)second * 0xC2B2AE3D27D4EB4FUL) ^ (((ulong)(uint)third * 0x165667B19E3779F9UL) + ((ulong)kind * 0x27D4EB2F165667C5UL));
        hash ^= hash >> 32;
        hash *= 0xD6E8FEB86659FD93UL;
        return (uint)(hash >> 32);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private int Chain(int kind, int first, int second, int third) => (int)(Hash(kind, first, second, third) & (uint)(_heads.Length - 1));

    /// <summary>The term with these parts, or zero.</summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private int Find(int kind, int first, int second, int third)
    {
        for (int i = _heads[Chain(kind, first, second, third)]; i > 0; i = _next[i])
        {
            Node node = _rules.Term(i);
            if (node.First == first && node.Second == second && node.Third == third && node.Kind == kind) return i;
        }
        return 0;
    }

    /// <summary>The term is found from now on.</summary>
    private int Enter(int kind, int first, int second, int third, int term)
    {
        Must(term);
        MakeRoom(term);
        int chain = Chain(kind, first, second, third);
        _next[term] = _heads[chain];
        _heads[chain] = term;
        return term;
    }

    private void MakeRoom(int term)
    {
        if (term < Room) return;
        if (Room >= MostTerms) throw new NoAnswerException("too many terms");
        Room *= 2;
        Array.Resize(ref _next, Room);
        _heads = new int[Room * 2];
        for (int i = 1; i < term; i++)
        {
            if (_next[i] == Alone) continue;
            Node node = _rules.Term(i);
            int chain = Chain(node.Kind, node.First, node.Second, node.Third);
            _next[i] = _heads[chain];
            _heads[chain] = i;
        }
        Grown?.Invoke(Room);
    }

    /// <summary>Forgets what was made for one declaration. This has to come before the rules drop these terms.</summary>
    public void Forget(int terms, int largeNumbers)
    {
        for (int i = Math.Min(TermCount, Room) - 1; i >= terms; i--)
        {
            if (_next[i] == Alone)
            {
                _next[i] = 0;
                continue;
            }
            Node node = _rules.Term(i);
            _heads[Chain(node.Kind, node.First, node.Second, node.Third)] = _next[i];
        }
        while (_largeNumbers.Count > largeNumbers)
        {
            _largeNumberTerms.Remove(_largeNumbers[^1]);
            _largeNumbers.RemoveAt(_largeNumbers.Count - 1);
        }
        ForgetSubstitutions();
        ForgetLevels();
        _shapes.Clear();
    }

    public int Bound(int index)
    {
        int found = Find(Kinds.Bound, index, 0, 0);
        return found != 0 ? found : Enter(Kinds.Bound, index, 0, 0, _rules.AddBound(index));
    }

    public int Free(int index, int type)
    {
        int found = Find(Kinds.Free, index, type, 0);
        return found != 0 ? found : Enter(Kinds.Free, index, type, 0, _rules.AddFree(index, type));
    }

    public int Sort(int level)
    {
        int found = Find(Kinds.Sort, level, 0, 0);
        return found != 0 ? found : Enter(Kinds.Sort, level, 0, 0, _rules.AddSort(level));
    }

    public int Constant(int name, int levels)
    {
        int found = Find(Kinds.Constant, name, levels, 0);
        return found != 0 ? found : Enter(Kinds.Constant, name, levels, 0, _rules.AddConstant(name, levels));
    }

    public int Apply(int function, int argument)
    {
        int arguments = ArgumentCount(function) + 1;
        int found = Find(Kinds.Apply, function, argument, arguments);
        return found != 0 ? found : Enter(Kinds.Apply, function, argument, arguments, _rules.AddApply(function, argument));
    }

    /// <summary>A lambda or a "for all".</summary>
    public int Binder(int kind, int type, int body)
    {
        int found = Find(kind, type, body, 0);
        return found != 0 ? found : Enter(kind, type, body, 0, _rules.AddBinder(kind == Kinds.Lambda, type, body));
    }

    public int Let(int type, int value, int body)
    {
        int found = Find(Kinds.Let, type, value, body);
        return found != 0 ? found : Enter(Kinds.Let, type, value, body, _rules.AddLet(type, value, body));
    }

    public int Projection(int family, int number, int of)
    {
        int found = Find(Kinds.Projection, family, number, of);
        return found != 0 ? found : Enter(Kinds.Projection, family, number, of, _rules.AddProjection(family, number, of));
    }

    /// <summary>A text, by the number of a name that has nothing but this text in it.</summary>
    public int Text(int name)
    {
        int found = Find(Kinds.Text, name, 0, 0);
        return found != 0 ? found : Enter(Kinds.Text, name, 0, 0, _rules.AddText(name));
    }

    public int Number(BigInteger value)
    {
        if (value <= int.MaxValue)
        {
            int found = Find(Kinds.Number, (int)value, 0, 0);
            return found != 0 ? found : Enter(Kinds.Number, (int)value, 0, 0, _rules.AddNumber(value));
        }
        if (_largeNumberTerms.TryGetValue(value, out int term)) return term;
        term = _rules.AddNumber(value);
        Node node = _rules.Term(term);
        Enter(Kinds.Number, node.First, node.Second, node.Third, term);
        AddLargeNumber(value, term);
        return term;
    }

    private void AddLargeNumber(BigInteger value, int term)
    {
        _largeNumbers.Add(value);
        _largeNumberTerms[value] = term;
    }

    /// <summary>One more value for a list of values.</summary>
    public int Values(int value, int rest)
    {
        int count = _rules.Term(rest).Third + 1;
        int found = Find(Kinds.Values, rest, value, count);
        return found != 0 ? found : Enter(Kinds.Values, rest, value, count, _rules.AddValues(rest, value));
    }

    // ---- applications

    public int Head(int term)
    {
        while (true)
        {
            Node node = _rules.Term(term);
            if (node.Kind != Kinds.Apply) return term;
            term = node.First;
        }
    }

    public int ArgumentCount(int term)
    {
        Node node = _rules.Term(term);
        return node.Kind == Kinds.Apply ? node.Third : 0;
    }

    public int Argument(int term, int number) => _rules.Term(WithoutLast(term, ArgumentCount(term) - 1 - number)).Second;

    /// <summary>The application without its last so many arguments.</summary>
    private int WithoutLast(int term, int count)
    {
        while (count-- > 0) term = _rules.Term(term).First;
        return term;
    }

    /// <summary>Puts all arguments of the term into the next free places.</summary>
    /// <returns>The place of the first one.</returns>
    private int PushArguments(int term)
    {
        int count = ArgumentCount(term), start = Top;
        Top += count;
        for (int i = count - 1; i >= 0; i--)
        {
            Node node = _rules.Term(term);
            Slots[start + i] = node.Second;
            term = node.First;
        }
        return start;
    }

    /// <summary>The function with the arguments that stand in these places.</summary>
    private int ApplyAll(int function, int from, int to)
    {
        for (int i = from; i < to; i++) function = Apply(function, Slots[i]);
        return function;
    }

    /// <summary>The function with the last so many arguments of the term.</summary>
    private int WithLastArguments(int function, int term, int count)
    {
        int start = PushArguments(term);
        int result = ApplyAll(function, Top - count, Top);
        Top = start;
        return result;
    }

    /// <summary>The list with so many arguments of the term behind its values.</summary>
    private int AddArguments(int values, int term, int from, int count)
    {
        int start = PushArguments(term);
        for (int i = from; i < from + count; i++) values = Values(Slots[start + i], values);
        Top = start;
        return values;
    }

    /// <summary>The number before this one, for a number above zero and for a successor.</summary>
    public bool HasPredecessor(int term, out int predecessor)
    {
        predecessor = 0;
        Node node = _rules.Term(term);
        if (node.Kind == Kinds.Number)
        {
            if (node.Second == 0 && node.First == 0) return false;
            predecessor = Number(_rules.NumberOf(term) - 1);
            return true;
        }
        if (node.Kind != Kinds.Apply) return false;
        Node function = _rules.Term(node.First);
        if (function.Kind != Kinds.Constant || function.First != SuccessorName) return false;
        predecessor = node.Second;
        return true;
    }

    /// <summary>Whether this is a number, or the constant for zero.</summary>
    public bool IsNumber(int term, out BigInteger value)
    {
        Node node = _rules.Term(term);
        value = node.Kind == Kinds.Number ? _rules.NumberOf(term) : default;
        return node.Kind == Kinds.Number || (node.Kind == Kinds.Constant && node.First == ZeroName);
    }
}

// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Runtime.CompilerServices;
using Diesis.Rules;

namespace Diesis.Largo;

/// <summary>Walks through terms that change: values for variables, variables for values, and levels for parameters. The rules check a line for each term on the way.</summary>
public sealed partial class Steps
{
    // The terms that this walk has been at, each with its place under binders: the result, and the line that says it. A walk has its own number, so nothing needs to be cleared.
    private long[] _walkedKeys = new long[1 << 12];
    private int[] _walkedIn = new int[1 << 12];
    private int[] _walkedResults = new int[1 << 12];
    private int[] _walkedLines = new int[1 << 12];
    private int _walkedCount;
    private int _walk = 1;

    // The values of this walk, the last one first.
    private int[] _values = new int[64];
    private int _valueCount;

    // For variables in the place of values: the number of the first one.
    private int _firstVariable;

    // For levels: the names of the parameters and the list of what stands for them.
    private int[] _parameters = [];
    private int _levelsForParameters;

    // Substitutions that were made before. A place holds the last one that came to it.
    private readonly (int Body, int Values, int Count, int Fact)[] _substitutions = new (int, int, int, int)[1 << 16];
    private readonly Dictionary<long, int> _withLevels = [];

    private void ForgetSubstitutions()
    {
        Array.Clear(_substitutions);
        _withLevels.Clear();
    }

    private static int PlaceOf(long key, int last) => (int)((ulong)(key * unchecked((long)0x9E3779B97F4A7C15UL)) >> 40) & last;

    private int FindWalked(long key, out int line)
    {
        int last = _walkedKeys.Length - 1;
        for (int at = PlaceOf(key, last); _walkedIn[at] == _walk; at = (at + 1) & last)
        {
            if (_walkedKeys[at] != key) continue;
            line = _walkedLines[at];
            return _walkedResults[at];
        }
        line = 0;
        return 0;
    }

    private void AddWalked(long key, int result, int line)
    {
        if (++_walkedCount * 2 > _walkedKeys.Length)
        {
            (long[] keys, int[] walks, int[] results, int[] lines) = (_walkedKeys, _walkedIn, _walkedResults, _walkedLines);
            int length = keys.Length * 2;
            (_walkedKeys, _walkedIn, _walkedResults, _walkedLines) = (new long[length], new int[length], new int[length], new int[length]);
            for (int i = 0; i < keys.Length; i++)
            {
                if (walks[i] == _walk) PutWalked(keys[i], results[i], lines[i]);
            }
        }
        PutWalked(key, result, line);
    }

    private void PutWalked(long key, int result, int line)
    {
        int last = _walkedKeys.Length - 1;
        int at = PlaceOf(key, last);
        while (_walkedIn[at] == _walk) at = (at + 1) & last;
        (_walkedKeys[at], _walkedIn[at], _walkedResults[at], _walkedLines[at]) = (key, _walk, result, line);
    }

    private void BeginWalk()
    {
        _walk++;
        _walkedCount = 0;
    }

    /// <summary>A walk with the last so many values of the list.</summary>
    private void BeginValues(int values, int count)
    {
        if (!_rules.BeginValues(values, count)) Must(0);
        if (_values.Length < count) _values = new int[count * 2];
        for (int i = 0; i < count; i++)
        {
            Node node = _rules.Term(values);
            _values[i] = node.Second;
            values = node.First;
        }
        _valueCount = count;
        BeginWalk();
    }

    // ---- values for variables

    /// <summary>The fact that says what the body becomes with the last so many values of the list, or 0 if it stays the same.</summary>
    /// <param name="remember">Whether the same may be asked again.</param>
    private int Substitute(int body, int values, int count, bool remember = true)
    {
        if (_rules.Term(body).Loose == 0) return 0;
        int place = (int)((uint)((body * 0x9E3779B1) ^ (values * 0x85EBCA77) ^ (count * 0x27D4EB2F)) >> 16);
        if (remember)
        {
            ref var known = ref _substitutions[place];
            if (known.Body == body && known.Values == values && known.Count == count) return known.Fact;
        }
        BeginValues(values, count);
        PutValues(body, 0, out int line);
        int fact = Must(_rules.End(line));
        if (remember) _substitutions[place] = (body, values, count, fact);
        return fact;
    }

    /// <summary>What a term under so many binders becomes with the values, and the line that says it.</summary>
    private int PutValues(int term, int binders, out int line)
    {
        RuntimeHelpers.EnsureSufficientExecutionStack();
        Node node = _rules.Term(term);
        line = 0;
        if (node.Loose <= binders) return term;
        if (node.Kind == Kinds.Bound)
        {
            int number = node.First - binders;
            if (number >= _valueCount) Must(0);
            if (binders == 0) line = _rules.Row(term, 0, 0, 0, 0, _values[number]);
            return _values[number];
        }
        long key = ((long)term << 32) | (uint)binders;
        int result = FindWalked(key, out line);
        if (result != 0) return result;
        int one = 0, two = 0, three = 0;
        switch (node.Kind)
        {
            case Kinds.Apply:
                result = Apply(PutValues(node.First, binders, out one), PutValues(node.Second, binders, out two));
                break;
            case Kinds.Lambda or Kinds.ForAll:
                result = Binder(node.Kind, PutValues(node.First, binders, out one), PutValues(node.Second, binders + 1, out two));
                break;
            case Kinds.Let:
                result = Let(PutValues(node.First, binders, out one), PutValues(node.Second, binders, out two), PutValues(node.Third, binders + 1, out three));
                break;
            case Kinds.Projection:
                result = Projection(node.First, node.Second, PutValues(node.Third, binders, out three));
                break;
            default:
                throw new NoAnswerException("no substitution for this term");
        }
        line = Must(_rules.Row(term, binders, one, two, three, result));
        AddWalked(key, result, line);
        return result;
    }

    /// <summary>The body with this one value.</summary>
    public int WithValue(int body, int value) => After(Substitute(body, Values(value, NoValues), 1), body);

    /// <summary>The term with the last so many values of the list.</summary>
    public int WithValues(int term, int values, int count) => count == 0 ? term : After(Substitute(term, values, count), term);

    // ---- variables for values

    /// <summary>A term that becomes this one with the values, which are free variables from the given number on, and the fact that says so, or 0 if both are the same.</summary>
    private (int Term, int Fact) Abstract(int term, int values, int firstVariable, int count)
    {
        if (_rules.Term(term).Fresh <= firstVariable) return (term, 0);
        BeginValues(values, count);
        _firstVariable = firstVariable;
        int result = TakeValues(term, 0, out int line);
        return (result, Must(_rules.End(line)));
    }

    private int TakeValues(int term, int binders, out int line)
    {
        RuntimeHelpers.EnsureSufficientExecutionStack();
        Node node = _rules.Term(term);
        line = 0;
        if (node.Fresh <= _firstVariable) return term;
        if (node.Kind == Kinds.Free)
        {
            int bound = Bound(binders + _firstVariable + _valueCount - 1 - node.First);
            if (binders == 0) line = _rules.Row(bound, 0, 0, 0, 0, term);
            return bound;
        }
        long key = ((long)term << 32) | (uint)binders;
        int result = FindWalked(key, out line);
        if (result != 0) return result;
        int one = 0, two = 0, three = 0;
        switch (node.Kind)
        {
            case Kinds.Apply:
                result = Apply(TakeValues(node.First, binders, out one), TakeValues(node.Second, binders, out two));
                break;
            case Kinds.Lambda or Kinds.ForAll:
                result = Binder(node.Kind, TakeValues(node.First, binders, out one), TakeValues(node.Second, binders + 1, out two));
                break;
            case Kinds.Let:
                result = Let(TakeValues(node.First, binders, out one), TakeValues(node.Second, binders, out two), TakeValues(node.Third, binders + 1, out three));
                break;
            case Kinds.Projection:
                result = Projection(node.First, node.Second, TakeValues(node.Third, binders, out three));
                break;
            default:
                throw new NoAnswerException("no substitution for this term");
        }
        // The line is about the new term: with the values it becomes the old one.
        line = Must(_rules.Row(result, binders, one, two, three, term));
        AddWalked(key, result, line);
        return result;
    }

    // ---- levels for parameters

    /// <summary>The fact that says what the term becomes with the levels of this constant, or 0 if it stays the same.</summary>
    private int SubstituteLevels(int term, int constant)
    {
        if (_rules.Term(term).Parameters == 0) return 0;
        long key = ((long)term << 32) | (uint)constant;
        if (_withLevels.TryGetValue(key, out int fact)) return fact;
        Node node = _rules.Term(constant);
        if (!_rules.BeginLevels(constant)) Must(0);
        (_parameters, _levelsForParameters) = (Constants.Known(node.First).Parameters, node.Second);
        BeginWalk();
        PutLevels(term, out int line);
        return _withLevels[key] = Must(_rules.End(line));
    }

    private int LevelFor(int parameter)
    {
        int levels = _levelsForParameters;
        foreach (int name in _parameters)
        {
            if (name == parameter) return _rules.Term(levels).First;
            levels = _rules.Term(levels).Second;
        }
        return Must(0);
    }

    private int PutLevels(int term, out int line)
    {
        RuntimeHelpers.EnsureSufficientExecutionStack();
        Node node = _rules.Term(term);
        line = 0;
        if (node.Parameters == 0) return term;
        if (node.Kind == Kinds.Parameter) return LevelFor(node.First);
        int result = FindWalked(term, out line);
        if (result != 0) return result;
        int one = 0, two = 0, three = 0;
        switch (node.Kind)
        {
            case Kinds.Sort:
                result = Sort(PutLevels(node.First, out one));
                break;
            case Kinds.Successor:
                result = Successor(PutLevels(node.First, out one));
                break;
            case Kinds.Constant:
                result = Constant(node.First, PutLevels(node.Second, out two));
                break;
            case Kinds.Maximum or Kinds.ImpredicativeMaximum:
                result = Maximum(node.Kind, PutLevels(node.First, out one), PutLevels(node.Second, out two));
                break;
            case Kinds.Levels:
                result = Levels(PutLevels(node.First, out one), PutLevels(node.Second, out two));
                break;
            case Kinds.Apply:
                result = Apply(PutLevels(node.First, out one), PutLevels(node.Second, out two));
                break;
            case Kinds.Lambda or Kinds.ForAll:
                result = Binder(node.Kind, PutLevels(node.First, out one), PutLevels(node.Second, out two));
                break;
            case Kinds.Let:
                result = Let(PutLevels(node.First, out one), PutLevels(node.Second, out two), PutLevels(node.Third, out three));
                break;
            case Kinds.Projection:
                result = Projection(node.First, node.Second, PutLevels(node.Third, out three));
                break;
            default:
                throw new NoAnswerException("no substitution for this term");
        }
        line = Must(_rules.LevelRow(term, one, two, three, result));
        AddWalked(term, result, line);
        return result;
    }
}

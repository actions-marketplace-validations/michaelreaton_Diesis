// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Numerics;
using Diesis.Largo;

namespace Diesis.Rules;

/// <summary>A value of the interpreter and the term that says the same.</summary>
public readonly struct Pair(int value, int term)
{
    public int Value { get; } = value;
    public int Term { get; } = term;
}

/// <summary>One step of a walk through terms: the term, and where its parts stand in the walk. They come before it.</summary>
public readonly struct Place(int term, int first, int second, int third)
{
    public int Term { get; } = term;
    public int First { get; } = first;
    public int Second { get; } = second;
    public int Third { get; } = third;
}

/// <summary>What is declared, and the interpreter that decides what may be.</summary>
/// <remarks>
/// The interpreter checks every declaration. For a theorem, a definition or an opaque constant it can be asked with the answers to its questions about types, and then the facts here have to say that the answers are right.
/// A method that throws has met something that does not fit. Do not use an object any more in which a call has thrown.
/// </remarks>
public sealed partial class Rules
{
    private readonly Machine _largo = Machine.Checked();

    // The value of each name. Zero is no name.
    private int[] _names = new int[1 << 10];
    private int _nameCount = 1;

    private Pair[] _pairs = new Pair[1 << 12];
    private int _pairCount = 1;
    private int _pairsKept = 1;

    /// <summary>The constants of the environment that have not been looked at yet, as a list, or a negative number.</summary>
    private int _unread = -1;

    // ---- the interpreter

    public int Number(BigInteger number) => _largo.Number(number);
    public int Tree(int tag, int[] branches) => _largo.Tree(tag, branches);
    public int Tree1(int tag, int first) => _largo.Tree1(tag, first);
    public int Tree2(int tag, int first, int second) => _largo.Tree2(tag, first, second);
    public int Part(int value, int place) => _largo.Part(value, place);
    public int Environment() => _largo.GiveEnvironment();
    public bool IsNumber(int value) => _largo.IsNumber(value);
    public BigInteger GetNumber(int value) => _largo.GetNumber(value);
    public int Tag(int value) => _largo.Tag(value);
    public int Branches(int value) => _largo.Branches(value);
    public int Branch(int value, int branch) => _largo.Branch(value, branch);
    public int Cells() => _largo.Cells();
    public int Answers() => _largo.Answers();
    public bool HasNoRule() => _largo.HasNoRule();
    public int ValueAtWork(int place) => _largo.ValueAtWork(place);
    public void Forget() => _largo.Forget();
    public void UsePins(int pins) => _largo.UsePins(pins);

    internal void RequireStored(int[] declarations) => _largo.RequireStored(declarations);

    // ---- what is declared

    /// <summary>A declaration is accepted that the interpreter has checked alone.</summary>
    /// <returns>Zero, or the reason why the interpreter does not accept it.</returns>
    public int Declare(int declaration)
    {
        int refusal = _largo.Declare(declaration);
        if (refusal != 0) return refusal;
        Release();
        _unread = _largo.Branch(_largo.Environment(), 0);
        return 0;
    }

    /// <summary>A declaration is accepted whose questions about types the facts here answer. The interpreter checks the rest.</summary>
    /// <param name="declaration">A theorem, a definition or an opaque constant.</param>
    /// <param name="hasType">The type has a type.</param>
    /// <param name="isSort">That is the sort <paramref name="level"/>. It is not looked at if the term is this sort.</param>
    /// <param name="valueHasType">The value has a type.</param>
    /// <param name="same">That is the same as the type. It is not looked at if the terms are one.</param>
    /// <param name="type">The pair of the type.</param>
    /// <param name="level">The pair of the level.</param>
    /// <param name="value">The pair of the value.</param>
    /// <param name="walk">A walk through the type and the value, as <see cref="Fit"/> takes it.</param>
    /// <param name="count">How many steps it has.</param>
    /// <param name="typeAt">The step at which it comes to the type.</param>
    /// <param name="valueAt">The step at which it comes to the value.</param>
    public bool Adopt(int declaration, int hasType, int isSort, int valueHasType, int same, int type, int level, int value, Place[] walk, int count, int typeAt, int valueAt)
    {
        Pair a = PairAt(type), u = PairAt(level), v = PairAt(value);
        if (a.Term == 0 || u.Term == 0 || v.Term == 0) return false;
        int typeOfType = Fact(hasType).Right, typeOfValue = Fact(valueHasType).Right;
        Node type1 = Term(a.Term), sort = Term(typeOfType), value1 = Term(v.Term);
        if (type1.Fresh != 0 || sort.Fresh != 0 || value1.Fresh != 0 || Term(typeOfValue).Fresh != 0 || type1.Loose != 0 || value1.Loose != 0) return false;
        if (!Says3(hasType, Says.HasType, a.Term, typeOfType) || !Says3(valueHasType, Says.HasType, v.Term, typeOfValue)) return false;
        if (a.Term != typeOfValue && !Says3(same, Says.Equal, typeOfValue, a.Term)) return false;
        if (sort.Kind != Kinds.Sort || sort.First != u.Term)
        {
            Fact reduces = Fact(isSort);
            Node reduced = Term(reduces.Right);
            if (reduces.Kind != Says.Reduces || reduces.Left != typeOfType || reduced.Kind != Kinds.Sort || reduced.First != u.Term) return false;
        }
        int taken = _largo.Take(declaration);
        if (!IsAt(walk, count, typeAt, a.Term) || !IsAt(walk, count, valueAt, v.Term) || !Fit(walk, count, _largo.Branch(_largo.Branch(taken, 0), 1))) return false;
        if (!_largo.DeclareAnswered(taken, a.Value, u.Value, v.Value)) return false;
        Release();
        _unread = _largo.Branch(_largo.Environment(), 0);
        return true;
    }

    /// <summary>Whether the terms of this walk may stand in a declaration with these level parameters: no variable is free, each level parameter is one of these, and each constant is declared.</summary>
    /// <param name="levels">The list of the names of the level parameters, as a value.</param>
    private bool Fit(Place[] walk, int count, int levels)
    {
        if (count < 0) return false;
        for (int i = 0; i < count; i++)
        {
            Place here = walk[i];
            Node node = Term(here.Term);
            bool right;
            if (node.Kind == Kinds.Apply || node.Kind == Kinds.Lambda || node.Kind == Kinds.ForAll || node.Kind == Kinds.Maximum || node.Kind == Kinds.ImpredicativeMaximum || node.Kind == Kinds.Levels)
                right = IsAt(walk, i, here.First, node.First) && IsAt(walk, i, here.Second, node.Second);
            else if (node.Kind == Kinds.Constant) right = Constant(node.First).Kind != Declared.Nothing && IsAt(walk, i, here.Second, node.Second);
            else if (node.Kind == Kinds.Bound || node.Kind == Kinds.Zero || node.Kind == Kinds.NoLevels) right = true;
            else if (node.Kind == Kinds.Sort || node.Kind == Kinds.Successor) right = IsAt(walk, i, here.First, node.First);
            else if (node.Kind == Kinds.Parameter) right = node.First > 0 && node.First < _nameCount && !IsNew(_names[node.First], levels);
            else if (node.Kind == Kinds.Let) right = IsAt(walk, i, here.First, node.First) && IsAt(walk, i, here.Second, node.Second) && IsAt(walk, i, here.Third, node.Third);
            else if (node.Kind == Kinds.Projection) right = Constant(node.First).Kind != Declared.Nothing && IsAt(walk, i, here.Third, node.Third);
            else if (node.Kind == Kinds.Number) right = _numberType != 0;
            else if (node.Kind == Kinds.Text) right = _textType != 0;
            else right = false;
            if (!right) return false;
        }
        return true;
    }

    /// <summary>Whether the walk comes to this term at this step, and before that one.</summary>
    private static bool IsAt(Place[] walk, int before, int place, int term) => (uint)place < (uint)before && walk[place].Term == term;

    private bool Says3(int fact, int kind, int left, int right)
    {
        Fact there = Fact(fact);
        return there.Kind == kind && there.Left == left && there.Right == right;
    }

    /// <summary>The list of constants that have not been looked at yet, as a value. The newest one is the first.</summary>
    public int Unread() => _unread;

    /// <summary>The first of them is left out: no rule will know it.</summary>
    public void Skip()
    {
        RequireUnread();
        _unread = _largo.Branch(_unread, 1);
    }

    private void RequireUnread()
    {
        if (_unread < 0 || _largo.Tag(_unread) == 0) throw new InvalidOperationException("There is no constant that has not been looked at yet.");
    }

    /// <summary>The rules get to know the first of them. Its terms have to be among those that <see cref="Keep"/> has kept.</summary>
    /// <param name="levels">The list of its level parameters, as levels.</param>
    /// <param name="type">The pair of its type.</param>
    /// <param name="body">The pair of its value, if it is a definition and may be unfolded.</param>
    public bool Learn(int name, int levels, int type, int body)
    {
        RequireUnread();
        int constant = _largo.Branch(_unread, 0);
        int declared = _largo.Branch(constant, 0);
        if (name <= 0 || name >= _nameCount || _names[name] != _largo.Branch(declared, 0)) return false;
        if (levels < 0 || levels >= _nodesKept || !AreParameters(_largo.Branch(declared, 1), levels)) return false;
        Pair hasType = PairAt(type), hasValue = PairAt(body);
        // The values alone do not tell a term from a level: a level can have the same value as a constant.
        if (hasType.Term <= 0 || hasType.Term >= _nodesKept || !IsTerm(Term(hasType.Term).Kind) || hasType.Value != _largo.Branch(declared, 2)) return false;
        int kind = Declared.Other;
        if (hasValue.Term > 0)
        {
            if (hasValue.Term >= _nodesKept || !IsTerm(Term(hasValue.Term).Kind) || _largo.Tag(constant) != 1 || hasValue.Value != _largo.Branch(constant, 1)) return false;
            kind = Declared.Definition;
        }
        int operation = _largo.NameNumber(_names[name]);
        if (operation > 14) operation = 0;
        SetConstant(name, new Constant(kind, levels, hasType.Term, hasValue.Term, operation, constant, -1));
        _unread = _largo.Branch(_unread, 1);
        return true;
    }

    /// <summary>Whether this list of names, no two of them the same, is this list of level parameters.</summary>
    private bool AreParameters(int list, int levels)
    {
        while (_largo.Tag(list) != 0)
        {
            Node here = Term(levels);
            if (here.Kind != Kinds.Levels) return false;
            Node parameter = Term(here.First);
            int name = _largo.Branch(list, 0), others = _largo.Branch(list, 1);
            if (parameter.Kind != Kinds.Parameter || parameter.First <= 0 || parameter.First >= _nameCount || _names[parameter.First] != name || !IsNew(name, others)) return false;
            list = others;
            levels = here.Second;
        }
        return Term(levels).Kind == Kinds.NoLevels;
    }

    private bool IsNew(int name, int list)
    {
        while (_largo.Tag(list) != 0)
        {
            if (_largo.AreSame(name, _largo.Branch(list, 0))) return false;
            list = _largo.Branch(list, 1);
        }
        return true;
    }

    private void SetConstant(int name, Constant constant)
    {
        if (name >= _constants.Length)
        {
            if (name >= 1 << 28) throw new InvalidOperationException("There are too many names.");
            var more = new Constant[name * 2];
            Array.Copy(_constants, more, _constants.Length);
            _constants = more;
        }
        _constants[name] = constant;
    }

    // ---- names

    /// <summary>A number for the name that this value is. The interpreter looks at it.</summary>
    public int AddName(int value)
    {
        _largo.NameNumber(_largo.Take(value));
        if (_nameCount == _names.Length)
        {
            var more = new int[_names.Length * 2];
            Array.Copy(_names, more, _nameCount);
            _names = more;
        }
        _names[_nameCount] = value;
        return _nameCount++;
    }

    /// <summary>The rules get to know what this name is for: the type of numbers and its constructors, true and false.</summary>
    public void UseName(int name)
    {
        if (name <= 0 || name >= _nameCount) return;
        int number = _largo.NameNumber(_names[name]);
        if (number == 15) _numberType = name;
        else if (number == 16) _zeroName = name;
        else if (number == 17) _successorName = name;
        else if (number == 18) _true = name;
        else if (number == 19) _false = name;
        else if (number == 20) _textType = name;
    }

    /// <summary>The name that the rules know for this purpose, by the numbers of <see cref="UseName"/>, or zero.</summary>
    public int Used(int number) => number switch
    {
        15 => _numberType,
        16 => _zeroName,
        17 => _successorName,
        18 => _true,
        19 => _false,
        20 => _textType,
        _ => 0,
    };

    /// <summary>The text in this name as a term.</summary>
    public int AddText(int name)
    {
        if (name <= 0 || name >= _nameCount) return 0;
        int value = _names[name];
        return _largo.Tag(value) == 1 && _largo.Tag(_largo.Branch(value, 0)) == 0 ? Add(Kinds.Text, 0, 0, name, 0, 0, 0) : 0;
    }

    // ---- values and terms

    /// <summary>The pair with this number, or one of no term.</summary>
    public Pair PairAt(int pair) => (uint)pair < (uint)_pairCount ? _pairs[pair] : default;

    /// <summary>The value and the term say the same, because their parts do. For each part that is a term, a level or a list of levels there has to be a pair, and for each number its value. The answer is the number of the new pair, or 0.</summary>
    public int AddPair(int value, int term, int first, int second, int third)
    {
        Node node = Term(term);
        _largo.Take(value);
        bool right;
        if (node.Kind == Kinds.Apply) right = IsPair(first, node.First) && IsPair(second, node.Second) && _largo.IsTree(value, 4, 2, _pairs[first].Value, _pairs[second].Value, 0);
        else if (node.Kind == Kinds.Lambda) right = IsPair(first, node.First) && IsPair(second, node.Second) && _largo.IsTree(value, 5, 2, _pairs[first].Value, _pairs[second].Value, 0);
        else if (node.Kind == Kinds.ForAll) right = IsPair(first, node.First) && IsPair(second, node.Second) && _largo.IsTree(value, 6, 2, _pairs[first].Value, _pairs[second].Value, 0);
        else if (node.Kind == Kinds.Let) right = IsPair(first, node.First) && IsPair(second, node.Second) && IsPair(third, node.Third) && _largo.IsTree(value, 7, 3, _pairs[first].Value, _pairs[second].Value, _pairs[third].Value);
        else if (node.Kind == Kinds.Constant) right = IsName(first, node.First) && IsPair(second, node.Second) && _largo.IsTree(value, 3, 2, first, _pairs[second].Value, 0);
        else if (node.Kind == Kinds.Bound) right = _largo.IsTree(value, 0, 1, first, 0, 0) && _largo.IsNumber(first, node.First);
        else if (node.Kind == Kinds.Sort) right = IsPair(first, node.First) && _largo.IsTree(value, 2, 1, _pairs[first].Value, 0, 0);
        else if (node.Kind == Kinds.Number) right = _largo.IsTree(value, 8, 1, first, 0, 0) && _largo.IsTree(first, 0, 1, second, 0, 0) && _largo.IsNumber(second, ValueOf(node));
        else if (node.Kind == Kinds.Text) right = node.First > 0 && node.First < _nameCount && _largo.IsTree(_names[node.First], 1, 2, third, second, 0) && _largo.IsTree(value, 8, 1, first, 0, 0) && _largo.IsTree(first, 1, 1, second, 0, 0);
        else if (node.Kind == Kinds.Projection) right = IsName(first, node.First) && IsPair(third, node.Third) && _largo.IsTree(value, 9, 3, first, second, _pairs[third].Value) && _largo.IsNumber(second, node.Second);
        else if (node.Kind == Kinds.Zero) right = _largo.IsTree(value, 0, 0, 0, 0, 0);
        else if (node.Kind == Kinds.Successor) right = IsPair(first, node.First) && _largo.IsTree(value, 1, 1, _pairs[first].Value, 0, 0);
        else if (node.Kind == Kinds.Maximum) right = IsPair(first, node.First) && IsPair(second, node.Second) && _largo.IsTree(value, 2, 2, _pairs[first].Value, _pairs[second].Value, 0);
        else if (node.Kind == Kinds.ImpredicativeMaximum) right = IsPair(first, node.First) && IsPair(second, node.Second) && _largo.IsTree(value, 3, 2, _pairs[first].Value, _pairs[second].Value, 0);
        else if (node.Kind == Kinds.Parameter) right = IsName(first, node.First) && _largo.IsTree(value, 4, 1, first, 0, 0);
        else if (node.Kind == Kinds.NoLevels) right = _largo.IsTree(value, 0, 0, 0, 0, 0);
        else if (node.Kind == Kinds.Levels) right = IsPair(first, node.First) && IsPair(second, node.Second) && _largo.IsTree(value, 1, 2, _pairs[first].Value, _pairs[second].Value, 0);
        else right = false;
        return right ? PushPair(value, term) : 0;
    }

    private bool IsPair(int pair, int term) => (uint)pair < (uint)_pairCount && term != 0 && _pairs[pair].Term == term;

    private bool IsName(int value, int name) => name > 0 && name < _nameCount && _names[name] == value;

    private int PushPair(int value, int term)
    {
        if (_pairCount == _pairs.Length)
        {
            var more = new Pair[_pairs.Length * 2];
            Array.Copy(_pairs, more, _pairCount);
            _pairs = more;
        }
        _pairs[_pairCount] = new Pair(value, term);
        return _pairCount++;
    }

    // ---- what stays

    /// <summary>All terms and pairs that are there now stay.</summary>
    public void Keep()
    {
        _nodesKept = _nodeCount;
        _numbersKept = _numberCount;
        _pairsKept = _pairCount;
    }

    /// <summary>Drops all facts, and the terms and pairs that came after the last call of <see cref="Keep"/>.</summary>
    public void Release()
    {
        _session = 0;
        _rowCount = 1;
        _factCount = 1;
        _nodeCount = _nodesKept;
        _numberCount = _numbersKept;
        _pairCount = _pairsKept;
    }
}

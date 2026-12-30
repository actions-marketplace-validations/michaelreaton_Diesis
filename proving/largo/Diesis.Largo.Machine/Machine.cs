// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Numerics;

namespace Diesis.Largo;

/// <summary>Checks declarations with con-leche's check, which stands in <see cref="CheckedProgram"/> as numbers, and holds the environment of those that it has accepted.</summary>
/// <remarks>A declaration is a tree. Trees are made of numbers and of other trees, and an <see cref="int"/> stands for each. The machine takes no <see cref="int"/> that it has not given.
/// What does not fit is refused with an exception. Do not use a machine any more in which a call has thrown, except to look at it.</remarks>
public sealed class Machine
{
    private readonly Runner _runner = new(CheckedProgram.Code(), CheckedProgram.Starts(), CheckedProgram.Counts(), CheckedProgram.Remembered(), CheckedProgram.Constants());
    /// <summary>One bit for every value: whether the machine has given it.</summary>
    private uint[] _given = new uint[1 << 15];
    private int _environment;
    /// <summary>Zero as long as there are none.</summary>
    private int _pins;

    private Machine()
    {
        int none = _runner.Tree(0, []);
        _environment = _runner.Tree2(0, none, none);
    }

    /// <summary>A machine that has accepted nothing.</summary>
    public static Machine Checked() => new();

    // Making values.

    public int Number(BigInteger number) => Give(_runner.Number(number));

    public int Tree(int tag, int[] branches)
    {
        int[] taken = new int[branches.Length];
        for (int i = 0; i < branches.Length; i++) taken[i] = Take(branches[i]);
        return Give(_runner.Tree(tag, taken));
    }

    public int Tree1(int tag, int first) => Give(_runner.Tree1(tag, Take(first)));
    public int Tree2(int tag, int first, int second) => Give(_runner.Tree2(tag, Take(first), Take(second)));

    /// <summary>Notes that a value was given. A small number is its own proof.</summary>
    private int Give(int value)
    {
        if (value < 0) return value;
        int word = value >> 5;
        if (word >= _given.Length)
        {
            uint[] given = new uint[2 * word + 1];
            Array.Copy(_given, given, _given.Length);
            _given = given;
        }
        _given[word] |= 1u << (value & 31);
        return value;
    }

    /// <summary>The value itself, if the machine has given it.</summary>
    private int Take(int value)
    {
        if (value < 0 ? ~value >= TreeTable.SmallLimit : (_given[value >> 5] >> (value & 31) & 1) == 0) throw new ArgumentException("This is no value of the machine.", nameof(value));
        return value;
    }

    // Looking at values.

    public bool IsNumber(int value) => _runner.IsNumber(value);
    public BigInteger GetNumber(int value) => _runner.GetNumber(value);
    public int Tag(int value) => _runner.Tag(value);
    public int Branches(int value) => _runner.Branches(value);
    public int Branch(int value, int branch) => _runner.Branch(value, branch);
    public int Environment() => _environment;
    /// <summary>How many cells the values take.</summary>
    public int Cells() => _runner.End();
    /// <summary>How many answers of functions are remembered.</summary>
    public int Answers() => _runner.Answers();
    /// <summary>After an exception: whether the check has come to a place where no rule says that it gives anything.</summary>
    public bool HasNoRule() => _runner.HasNoRule();
    /// <summary>After an exception: a value of the function that has thrown.</summary>
    public int ValueAtWork(int place) => _runner.ValueAtWork(place);

    // Checking.

    /// <summary>Forgets what functions have given. That changes no answer, only the time and the memory that the next ones take.</summary>
    public void Forget() => _runner.Forget();

    /// <summary>The values that some checks compare with. They can be given once, before the first declaration.</summary>
    public void UsePins(int pins)
    {
        if (_pins != 0) throw new InvalidOperationException("There are pins already.");
        int[] values = [Take(pins)];
        int answer = _runner.Run(1, values);
        if (_runner.Tag(answer) != 1) throw new InvalidOperationException("These are no pins.");
        _pins = _runner.Branch(answer, 0);
    }

    /// <summary>Checks a declaration and adds it to the environment if the check accepts it.</summary>
    /// <returns>Zero, or the reason why the check does not accept it.</returns>
    public int Declare(int declaration)
    {
        if (_pins == 0) throw new InvalidOperationException("There are no pins.");
        int[] values = [_pins, _environment, Take(declaration)];
        int answer = _runner.Run(0, values);
        if (_runner.Tag(answer) != 1) return _runner.Branch(answer, 0);
        _environment = _runner.Branch(answer, 0);
        return 0;
    }

    /// <summary>Whether the environment has all that this declaration says.</summary>
    public bool Stores(int declaration)
    {
        int[] values = [_environment, Take(declaration)];
        return _runner.Tag(_runner.Run(2, values)) == 1;
    }

    /// <summary>Throws if one of these declarations is not stored.</summary>
    internal void RequireStored(int[] declarations)
    {
        for (int i = 0; i < declarations.Length; i++)
        {
            if (!Stores(declarations[i])) throw new InvalidOperationException("A declaration is not stored.");
        }
    }
}

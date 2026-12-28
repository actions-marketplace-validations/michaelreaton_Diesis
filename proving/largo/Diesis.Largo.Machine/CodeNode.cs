// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

namespace Diesis.Largo;

public enum CodeKind
{
    /// <summary>A local value. First is how many there are before it.</summary>
    Local,
    /// <summary>A value that stands in the program. First is its number.</summary>
    Quote,
    /// <summary>A tree is built. First is its tag, Second the list of programs for its branches.</summary>
    Build,
    /// <summary>One of several programs, by the tag of a tree, with its branches as the first locals. First gives the tree, Second is the list of programs.</summary>
    Choose,
    /// <summary>One of two programs, by whether a number is zero. First gives the number, Second is for zero, Third for others, with the number before as the first local.</summary>
    Count,
    /// <summary>A program with one more local. First gives its value, Second is the program.</summary>
    Let,
    /// <summary>A function of the program. First is its number, Second the list of programs for its locals.</summary>
    Call,
    /// <summary>An operation. First says which one, Second is the list of programs for what it works on.</summary>
    Operate,
    /// <summary>The empty list.</summary>
    Nothing,
    /// <summary>A list of programs. First is its first one, Second the list of the others.</summary>
    Listed,
    /// <summary>No rule says that this gives anything.</summary>
    Never,
}

public enum Operation
{
    Same, Add, Subtract, Multiply, Divide, Remainder, Less, LessOrEqual, Larger, Smaller, Power, CommonDivisor, And, Or, Xor, ShiftLeft, ShiftRight, Logarithm, Tag, Part, AsNumber, Find,
}

/// <summary>A part of a program, with the numbers of its own parts.</summary>
public readonly struct CodeNode(CodeKind kind, int first, int second, int third)
{
    public CodeKind Kind { get; } = kind;
    public int First { get; } = first;
    public int Second { get; } = second;
    public int Third { get; } = third;
}

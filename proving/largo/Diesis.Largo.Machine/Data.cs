// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

namespace Diesis.Rules;

/// <summary>What a term is. Levels and lists of levels stand in the same table.</summary>
public static class Kinds
{
    public const int None = 0, Bound = 1, Free = 2, Sort = 3, Constant = 4, Apply = 5, Lambda = 6, ForAll = 7, Let = 8, Number = 9, Projection = 11;
    /// <summary>A text: <c>First</c> is a name that has nothing but this text in it.</summary>
    public const int Text = 10;
    /// <summary>A list of values: <c>First</c> is the rest, <c>Second</c> the last value. An application can be read in the same way.</summary>
    public const int Values = 12, NoValues = 13;
    public const int Zero = 16, Successor = 17, Maximum = 18, ImpredicativeMaximum = 19, Parameter = 20, NoLevels = 21, Levels = 22;
    /// <summary>What is assumed of a parameter: <c>First</c> is the parameter, <c>Second</c> the other assumptions.</summary>
    public const int IsZero = 23, IsPositive = 24;
}

/// <summary>A term: its kind, how many variables are open in it, whether a level parameter is in it, its parts, and a number above all free variables in it.</summary>
public readonly struct Node(int info, int first, int second, int third, int free)
{
    public int Info { get; } = info;
    public int First { get; } = first;
    public int Second { get; } = second;
    public int Third { get; } = third;
    public int Fresh { get; } = free;
    public int Kind => Info & 31;
    public int Loose => Info >> 6;
    public int Parameters => Info & 32;
}

/// <summary>What a fact says.</summary>
public static class Says
{
    public const int Nothing = 0, Reduces = 1, Equal = 2, HasType = 3, WouldHaveType = 4, IsType = 5, WouldBeType = 6, Spine = 7, WouldBeSpine = 8;
    /// <summary>The right side is the left one with the last so many values of the subject, or with the levels of this constant.</summary>
    public const int WithValues = 9, WithLevels = 10;
    /// <summary>The same of both sides under some variables: the subject is the list of what stands for them.</summary>
    public const int OpenHasType = 11, OpenWouldHaveType = 12, OpenIsType = 13, OpenWouldBeType = 14, OpenEqual = 15, OpenLambdas = 16;
    /// <summary>The left level is at most the right one plus the number, under the assumptions in the subject. And: two lists of levels are the same, one by one.</summary>
    public const int AtMost = 17, SameLevels = 18;
    /// <summary>What the environment says of the constant with this name. A recursor: where the value is that it looks at, and how many arguments come before the indices. A constructor: the number of parameters, the family, and the number of fields.</summary>
    public const int Recursor = 19, Constructor = 20;
    /// <summary>A rule of a recursor for the constructor in the subject: what stands under all binders of its right side. The number is the number of fields and four marks.</summary>
    public const int Rule = 21;
    /// <summary>The projections of a structure. The left side is its name, the right one the number of parameters, the subject the constructor, and the number the number of fields and whether it has eta.</summary>
    public const int Projections = 22;
    /// <summary>The type of the projection with this number out of this structure, with the parameters and the structure open.</summary>
    public const int Field = 23;
    /// <summary>The last so many arguments of both sides are equal, one by one.</summary>
    public const int EqualLast = 24;
    /// <summary>The recursor on the left side may go on with the constructor on the right side, though its family may be a proposition.</summary>
    public const int Fits = 25;
    /// <summary>A rule of a recursor uses the constructor in the subject with these levels, a list over the parameters of the recursor.</summary>
    public const int RuleLevels = 26;
    /// <summary>The type of a constructor behind its first so many parameters, with a free variable for each.</summary>
    public const int OpenParameters = 27;
    /// <summary>The same behind all parameters and so many fields. The subject is the number of the next free variable. The fields that are used later are proofs.</summary>
    public const int OpenFields = 28;
    /// <summary>The projection with this number out of the proposition with this constructor may be used: it gives a proof, and so do the fields that it needs. The right side is the number of parameters.</summary>
    public const int GivesProof = 29;
}

/// <summary>A fact: what it says, a number, and of which terms.</summary>
public readonly struct Fact(int info, int left, int right, int subject)
{
    public int Info { get; } = info;
    public int Left { get; } = left;
    public int Right { get; } = right;
    public int Subject { get; } = subject;
    public int Kind => Info & 31;
    public int Number => Info >> 5;
}

/// <summary>One line of a substitution: what the term becomes when so many binders stand around it.</summary>
public readonly struct Row(int term, int offset, int result)
{
    public int Term { get; } = term;
    public int Offset { get; } = offset;
    public int Result { get; } = result;
}

public static class Declared
{
    public const int Nothing = 0, Other = 1, Definition = 2;
}

/// <summary>What is declared of a name: its level parameters as a list of levels, its type, its value, which calculation with numbers it is, or zero, and the values of what the environment has about it and about its projections, or a negative number.</summary>
public readonly struct Constant(int kind, int levels, int type, int value, int operation, int all, int projections)
{
    public int Kind { get; } = kind;
    public int Levels { get; } = levels;
    public int Type { get; } = type;
    public int Value { get; } = value;
    public int Operation { get; } = operation;
    public int All { get; } = all;
    public int Projections { get; } = projections;
}

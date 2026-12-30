// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

namespace Diesis.Largo;

/// <summary>What the numbers of a program say. A place is a place of the frame, or, below zero, one among the values that stand in the program.</summary>
internal enum Instruction
{
    /// <summary>A tree: its tag, how many branches, and their places.</summary>
    Make,
    /// <summary>A function: its number, how many values it gets, and their places.</summary>
    Call,
    /// <summary>A function whose value is the one of this function.</summary>
    LastCall,
    /// <summary>The value of the function stands in this place.</summary>
    Return,
    /// <summary>Goes on by the tag of a tree, whose branches become values of the frame: its place, how many tags there are, and for each where to go on and how many branches it has.</summary>
    Match,
    /// <summary>Not in use.</summary>
    Free,
    /// <summary>Goes on elsewhere unless this is zero: the place and where to go on.</summary>
    IfZero,
    /// <summary>The number before this one.</summary>
    Before,
    /// <summary>An operation: which one, how many values, and their places.</summary>
    Operate,
    /// <summary>The frame ends after this place, which gets the value of another one: the place, the other one, and where to go on.</summary>
    Join,
    /// <summary>Goes on elsewhere unless two values are the same: their places and where to go on.</summary>
    IfSame,
    /// <summary>Goes on elsewhere unless a number is less than another one.</summary>
    IfLess,
    /// <summary>No rule says that this gives anything.</summary>
    Never = 13,
}

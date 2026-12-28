// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Numerics;

namespace Diesis.Largo;

public enum ValueKind
{
    /// <summary>A number that is not negative.</summary>
    Number,
    /// <summary>A tree. First is its tag, Second the list of its branches.</summary>
    Tree,
    /// <summary>The empty list.</summary>
    Nothing,
    /// <summary>A list. First is its first value, Second the list of the others.</summary>
    Listed,
}

/// <summary>A value, with the numbers of its parts.</summary>
public readonly struct ValueNode(ValueKind kind, int first, int second, BigInteger number)
{
    public ValueKind Kind { get; } = kind;
    public int First { get; } = first;
    public int Second { get; } = second;
    public BigInteger Number { get; } = number;
}

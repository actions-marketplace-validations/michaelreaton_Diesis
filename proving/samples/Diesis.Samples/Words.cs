// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;

namespace Diesis.Samples.Words;

/// <summary>A class with the name of a word that the models are written with, and with fields and methods that have such names too.</summary>
public sealed class Array(byte size, bool open)
{
    private readonly int[] _numbers = new int[size];

    public bool Bool { get; } = open;

    public bool IsOpen { get; } = open;

    public int[] Numbers => _numbers;

    public int Count => _numbers.Length;

    public int First() => _numbers.Length > 0 && Bool ? _numbers[0] : -1;

    public static int min(int left, int right) => left < right ? left : right;

    /// <summary>Copies between arrays, which needs the smaller one of two lengths.</summary>
    public static int[] Start(int[] from, int length)
    {
        var start = new int[min(length, from.Length)];
        System.Array.Copy(from, start, start.Length);
        return start;
    }
}

/// <summary>A structure whose name is that of the numbers in Lean.</summary>
public readonly struct Nat(int value)
{
    public int Unit { get; } = value;

    public Nat Next() => new(checked(Unit + 1));

    public static int Total(Nat[] values)
    {
        int total = 0;
        foreach (Nat value in values) total = unchecked(total + value.Unit);
        return total;
    }
}

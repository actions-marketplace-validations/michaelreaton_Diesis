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

/// <summary>Fields with names that begin something in Lean, and are only names in C#.</summary>
public struct Search(int matches, int until)
{
    internal int matches = matches;
    internal int until = until;
    internal bool exists;

    public readonly int Left() => exists ? until - matches : until;

    public static int Best(int[] numbers, int repeat)
    {
        Search best = new(0, repeat);
        for (int i = 0; i < numbers.Length; i++)
            if (numbers[i] > best.matches)
            {
                best.matches = numbers[i];
                best.exists = true;
            }
        return best.Left();
    }

    /// <summary>Lean takes these words for something else where the parameters of a definition stand.</summary>
    public static int Sum(int given, int requires, int ensures, int throws) => given + requires + ensures + throws;

    /// <summary>Nobody outside sees the structure in this array.</summary>
    public static int Stacked(int[] numbers)
    {
        var stack = new Range[4];
        int top = 0;
        for (int i = 0; i < numbers.Length; i++)
        {
            stack[top].Low = numbers[i];
            stack[top].High += i;
            top = (top + 1) & 3;
        }
        return stack[0].Low + stack[1].High;
    }

    private struct Range
    {
        internal int Low;
        internal int High;
    }
}

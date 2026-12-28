// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Numerics;
using System.Text;

namespace Diesis.Largo;

/// <summary>Makes the trees that stand for the data of the checked program.</summary>
public sealed class Trees(Machine machine)
{
    /// <summary>The machine takes no more values than this. It would throw what a rule throws that does not fit, and a file that is too large is not a wrong one.</summary>
    public const int MachineLimit = 1 << 28;

    private readonly Dictionary<int, int> _characters = [];
    private int _values;

    /// <summary>No tree is made any more when the machine has this many values.</summary>
    public long MostValues { get; init; } = MachineLimit;

    public int Number(BigInteger number)
    {
        RequireRoom();
        return Made(machine.Number(number));
    }

    public int Tree(int tag, params int[] parts)
    {
        RequireRoom();
        int list = Made(machine.Nothing());
        for (int i = parts.Length - 1; i >= 0; i--)
        {
            RequireRoom();
            list = Made(machine.Listed(parts[i], list));
        }
        RequireRoom();
        return Made(machine.Tree(tag, list));
    }

    private void RequireRoom()
    {
        if (_values >= Math.Min(MostValues, MachineLimit)) throw new DeclinedException("The file has more values than allowed.");
    }

    /// <summary>Values have the numbers 0, 1, 2 and so on, in the order in which they are made.</summary>
    private int Made(int value)
    {
        _values = Math.Max(_values, value + 1);
        return value;
    }

    public int Truth(bool truth) => Tree(truth ? 1 : 0);

    public int List(IReadOnlyList<int> items)
    {
        int list = Tree(0);
        for (int i = items.Count - 1; i >= 0; i--) list = Tree(1, items[i], list);
        return list;
    }

    /// <summary>A number inside structures of one field each.</summary>
    public int Boxed(int boxes, int number)
    {
        int tree = Number(number);
        for (int i = 0; i < boxes; i++) tree = Tree(0, tree);
        return tree;
    }

    public int Text(string text)
    {
        List<int> characters = [];
        foreach (Rune rune in text.EnumerateRunes())
        {
            if (!_characters.TryGetValue(rune.Value, out int character)) _characters[rune.Value] = character = Boxed(4, rune.Value);
            characters.Add(character);
        }
        return List(characters);
    }

    // Reading a tree again.

    public int Tag(int tree) => machine.Value(tree).First;

    public int Part(int tree, int place)
    {
        ValueNode list = machine.Value(machine.Value(tree).Second);
        for (int i = 0; i < place; i++) list = machine.Value(list.Second);
        return list.First;
    }

    public List<int> Parts(int tree) => Values(machine.Value(tree).Second);

    /// <summary>The values of a list that is no tree, such as the branches of one, or locals.</summary>
    public List<int> Values(int list)
    {
        List<int> values = [];
        for (ValueNode node = machine.Value(list); node.Kind == ValueKind.Listed; node = machine.Value(node.Second)) values.Add(node.First);
        return values;
    }

    public List<int> Items(int list)
    {
        List<int> items = [];
        for (; Tag(list) == 1; list = Part(list, 1)) items.Add(Part(list, 0));
        return items;
    }
}

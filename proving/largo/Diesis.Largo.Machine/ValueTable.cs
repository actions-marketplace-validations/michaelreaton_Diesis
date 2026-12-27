// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Numerics;

namespace Diesis.Largo;

/// <summary>Values as numbers. A value is made once and has its number from then on.</summary>
/// <remarks>What does not fit is refused with an exception. Do not use a table any more in which a call has thrown.</remarks>
public sealed class ValueTable
{
    private const int SizeLimit = 1 << 28;

    private readonly List<ValueNode> _nodes = [];

    /// <summary>Where a value is found again: its number plus one, or zero for an empty place.</summary>
    private int[] _places = new int[1024];

    public int Count() => _nodes.Count;

    public ValueNode Node(int value) => _nodes[value];

    public int Number(BigInteger number)
    {
        if (number.Sign < 0) throw new ArgumentOutOfRangeException(nameof(number));
        return Enter(new ValueNode(ValueKind.Number, 0, 0, number));
    }

    public int Tree(int tag, int branches)
    {
        ArgumentOutOfRangeException.ThrowIfNegative(tag);
        RequireList(branches);
        return Enter(new ValueNode(ValueKind.Tree, tag, branches, default));
    }

    public int Nothing() => Enter(new ValueNode(ValueKind.Nothing, 0, 0, default));

    public int Listed(int first, int others)
    {
        Require(first);
        RequireList(others);
        return Enter(new ValueNode(ValueKind.Listed, first, others, default));
    }

    private void Require(int value)
    {
        if (value < 0 || value >= _nodes.Count) throw new ArgumentOutOfRangeException(nameof(value));
    }

    private void RequireList(int value)
    {
        ValueKind kind = _nodes[value].Kind;
        if (kind != ValueKind.Nothing && kind != ValueKind.Listed) throw new ArgumentOutOfRangeException(nameof(value));
    }

    private int Enter(ValueNode node)
    {
        int found = Find(node);
        if (found >= 0) return found;
        if (_nodes.Count >= SizeLimit) throw new InvalidOperationException("There are too many values.");
        _nodes.Add(node);
        if (_nodes.Count * 2 > _places.Length) MakeRoom();
        else Remember(_nodes.Count - 1);
        return _nodes.Count - 1;
    }

    private int Find(ValueNode node)
    {
        int last = _places.Length - 1;
        int place = Hash(node) & last;
        for (int tries = 0; tries <= last; tries++)
        {
            int number = _places[place] - 1;
            if (number < 0) return -1;
            ValueNode there = _nodes[number];
            if (there.Kind == node.Kind && there.First == node.First && there.Second == node.Second && there.Number == node.Number) return number;
            place = (place + 1) & last;
        }
        return -1;
    }

    private void Remember(int number)
    {
        int last = _places.Length - 1;
        int place = Hash(_nodes[number]) & last;
        for (int tries = 0; tries <= last; tries++)
        {
            if (_places[place] == 0)
            {
                _places[place] = number + 1;
                return;
            }
            place = (place + 1) & last;
        }
    }

    private void MakeRoom()
    {
        _places = new int[_places.Length * 2];
        for (int i = 0; i < _nodes.Count; i++) Remember(i);
    }

    private static int Hash(ValueNode node)
    {
        uint number = node.Kind == ValueKind.Number ? (uint)(node.Number & 0xFFFFFFFFu) : 0u;
        uint mixed = (((uint)node.First * 0x9E3779B1u + (uint)node.Second) * 0x85EBCA77u + number) * 0xC2B2AE3Du + (uint)node.Kind;
        return (int)(mixed ^ mixed >> 15);
    }
}

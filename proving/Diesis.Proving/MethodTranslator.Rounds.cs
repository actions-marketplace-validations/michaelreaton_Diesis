// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Globalization;
using System.Linq;
using System.Text;

namespace Diesis.Proving;

/// <summary>
/// What comes after a loop is written in the round that leaves it, once for each loop that is left. When a loop in a loop is left from the inside, that is twice, and with ten of them one after the other
/// a thousand times. Such a method is followed once more, and then ways out of different loops meet where they come together.
/// </summary>
internal sealed partial class MethodTranslator
{
    /// <summary>A method with more copies than that is followed again with ways that meet. A model with fewer keeps the form that proofs about it know.</summary>
    private const int CopiesOfEachBlock = 5;

    /// <summary>A small method may have some more.</summary>
    private const int FewBlocks = 100;

    /// <summary>The largest that was found in a hundred libraries has 654. It is a number of steps and not a time, so it is the same on every machine.</summary>
    private const int MostBlocks = 5_000;

    /// <summary>Whether ways out of different loops meet.</summary>
    private bool _roundsMeet;

    private int _followed;

    private sealed class ManyCopies : Exception;

    private void CountBlock()
    {
        _followed++;
        if (!_roundsMeet && _open is null && _blocks.HasLoops && _followed > FewBlocks + CopiesOfEachBlock * _blocks.Count) throw new ManyCopies();
        if (_followed > MostBlocks) throw Refuse($"a method with more than {MostBlocks} parts on all its ways");
    }

    /// <summary>The innermost loop around a place that a block is in as well. Null when a way from there to the block leaves all loops.</summary>
    private LoopStep? ScopeOf(StepPlace place, int block)
    {
        LoopStep? loop = place.Root.Loop;
        while (loop is not null && !_blocks.IsInLoop(loop.First, block)) loop = loop.Outside.Loop;
        return loop;
    }

    /// <summary>
    /// Which places, objects and delegates the variables have on a way. A parameter of Lean cannot be one, and the numbers in a place have other names in each loop, so ways of different loops meet only when
    /// these are the same.
    /// </summary>
    private string PlacesOf(CodeState state)
    {
        var found = new StringBuilder();
        foreach (ModelValue? value in state.Arguments.Concat(state.Locals).Concat(state.Stack)) Add(value);
        return found.ToString();

        void Add(ModelValue? value)
        {
            if (value is { Type: { IsWritable: true, HasParts: true } type })
                for (int i = 0; i < type.Parts.Count; i++) Add(_values.Part(value, i));
            else found.Append(value is null || value.Type.IsWritable ? "" : value.Id.ToString(CultureInfo.InvariantCulture)).Append(' ');
        }
    }

    /// <summary>The first place of the definition that a place will be in: that of the method, of a round, or of what comes after loops. Each speaks only about its own variables.</summary>
    private static StepPlace DefinitionOf(StepPlace place)
    {
        while (place.Above is { } above && !(above.Step is JoinStep { IsForRounds: true } join && join.Joined == place)) place = above;
        return place;
    }

    /// <summary>The place in the rounds of a loop, or outside of all, where the loop stands that another place is in.</summary>
    private static StepPlace PlaceIn(LoopStep? scope, StepPlace place)
    {
        while (place.Root.Loop is { } loop && loop != scope) place = PlacesUnder(loop.Outside).Single(p => p.IsWritten && p.Step == loop);
        return place;
    }
}

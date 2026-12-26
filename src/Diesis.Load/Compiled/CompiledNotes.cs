// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Collections.Generic;

namespace Diesis.Load.Compiled;

/// <summary>Where a declaration stands in its source file. Lines count from one, columns from zero, both in characters.</summary>
internal readonly record struct SourceRange(int Line, int Column, int EndLine, int EndColumn)
{
    public bool Covers(int line, int column)
        => (line > Line || (line == Line && column >= Column)) && (line < EndLine || (line == EndLine && column < EndColumn));
}

/// <summary>
/// What Lean has noted beside the constants of a module: where each declaration stands, and which
/// definitions run other code than the kernel knows. It explains an answer and decides nothing.
/// </summary>
internal sealed class CompiledNotes
{
    private CompiledNotes()
    {
    }

    /// <summary>By the number of a name. What Lean makes by itself is not there.</summary>
    public Dictionary<int, SourceRange> Ranges { get; } = [];

    /// <summary>Definitions for which another one runs, with the number of its name.</summary>
    public Dictionary<int, int> ReplacedBy { get; } = [];

    /// <summary>Definitions for which code outside of Lean runs.</summary>
    public HashSet<int> External { get; } = [];

    public static CompiledNotes Of(CompiledModule module, CompiledNames names)
    {
        var notes = new CompiledNotes();
        int ranges = names.Of("Lean", "declRangeExt"), replaced = names.Of("Lean", "Compiler", "implementedByAttr"), external = names.Of("Lean", "externAttr");
        CompiledValue tables = module.Entries;
        for (int i = tables.ArrayLength() - 1; i >= 0; i--)
        {
            (CompiledValue table, CompiledValue entries) = Pair(tables.Element(i));
            int name = names.Of(table);
            if (name != ranges && name != replaced && name != external) continue;
            for (int j = entries.ArrayLength() - 1; j >= 0; j--)
            {
                (CompiledValue declaration, CompiledValue note) = Pair(entries.Element(j));
                int of = names.Of(declaration);
                if (name == external) notes.External.Add(of);
                else if (name == replaced) notes.ReplacedBy[of] = names.Of(note);
                else notes.Ranges[of] = Range(note);
            }
        }
        return notes;
    }

    private static (CompiledValue, CompiledValue) Pair(CompiledValue value)
    {
        value.Expect("pair", 0, 2, 0);
        return (value.Pointer(0), value.Pointer(1));
    }

    // Two ranges, of the whole declaration and of its name. Each has two positions, with the column once more in UTF-16.
    private static SourceRange Range(CompiledValue ranges)
    {
        CompiledValue whole = Pair(ranges).Item1;
        whole.Expect("range in a source file", 0, 4, 0);
        (CompiledValue line, CompiledValue column) = Pair(whole.Pointer(0));
        (CompiledValue endLine, CompiledValue endColumn) = Pair(whole.Pointer(2));
        return new SourceRange(Small(line), Small(column), Small(endLine), Small(endColumn));

        static int Small(CompiledValue number) => (int)uint.Min(number.Small("place in a source file"), int.MaxValue);
    }
}

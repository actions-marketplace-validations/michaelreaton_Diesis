// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Numerics;

namespace Diesis.Largo;

/// <summary>Trees that were written down, each one once. <c>n5</c> is a number, <c>t2 7 8</c> a tree with the tag 2 and the trees of lines 7 and 8, counted from 0, <c>p 9</c> says that line 9 has the pins and <c>d 9</c> that it is a declaration.</summary>
public static class TreeFile
{
    public static (int? Pins, List<int> Declarations) Read(Trees trees, string path)
    {
        List<int> values = [];
        List<int> declarations = [];
        int? pins = null;
        foreach (string line in File.ReadLines(path))
        {
            string rest = line[1..];
            if (line[0] == 'n')
            {
                values.Add(trees.Number(BigInteger.Parse(rest)));
                continue;
            }
            int[] numbers = Array.ConvertAll(rest.Split(' ', StringSplitOptions.RemoveEmptyEntries), int.Parse);
            if (line[0] == 't') values.Add(trees.Tree(numbers[0], [.. Array.ConvertAll(numbers[1..], n => values[n])]));
            else if (line[0] == 'p') pins = values[numbers[0]];
            else if (line[0] == 'd') declarations.Add(values[numbers[0]]);
            else throw new InvalidDataException($"This is no line of a file with trees: {line}");
        }
        return (pins, declarations);
    }
}

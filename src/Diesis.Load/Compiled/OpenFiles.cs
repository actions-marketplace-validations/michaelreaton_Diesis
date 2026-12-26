// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Collections.Generic;

namespace Diesis.Load.Compiled;

/// <summary>
/// The compiled files that are open at the same time. A project that uses Mathlib has thousands of them, more than
/// many systems let one program open.
/// </summary>
/// <remarks>A file that was closed here opens itself again when something else in it is asked for.</remarks>
internal sealed class OpenFiles
{
    /// <summary>
    /// How many stay open. macOS gives a program 256 to begin with, which is the least of the systems Diesis runs on. More would save
    /// some opening and nothing else.
    /// </summary>
    public const int AtMost = 200;

    private readonly Queue<CompiledFile> _open = new();
    private int _files;

    /// <summary>The number for another file.</summary>
    public int NextNumber() => _files++;

    /// <summary>Notes that a file was opened, and closes the one that is open for the longest time when there are too many.</summary>
    public void Opened(CompiledFile file)
    {
        _open.Enqueue(file);
        if (_open.Count > AtMost) _open.Dequeue().Close();
    }
}

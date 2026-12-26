// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;

namespace Diesis.Load.Compiled;

/// <summary>A module that Lean has compiled: the module names it imports, and its constants.</summary>
/// <remarks>
/// A file that begins with <c>module</c> is stored in three parts: what other modules may see, what the
/// editor needs as well, and everything. The later parts point into the earlier ones. The first
/// part states theorems without their proofs, so a module without its last part is refused.
/// </remarks>
internal sealed class CompiledModule : IDisposable
{
    private static readonly string[] LaterParts = [".server", ".private"];

    private readonly List<CompiledFile> _files = [];
    private CompiledValue _constantNames, _constants;

    private CompiledModule(string name, string path)
    {
        Name = name;
        Path = path;
    }

    /// <summary>The name it was found by, with dots.</summary>
    public string Name { get; }

    public string Path { get; }

    /// <summary>Its files, the one that others import first.</summary>
    public IReadOnlyList<CompiledFile> Files => _files;

    public string LeanVersion => _files[0].LeanVersion;

    public string LeanGitHash => _files[0].LeanGitHash;

    /// <summary>The number of the file format, which decides the shape of some objects.</summary>
    public int Format => _files[0].Format;

    public int ConstantCount { get; private set; }

    /// <summary>The names of the modules it imports, as values.</summary>
    public CompiledValue Imports { get; private set; }

    /// <summary>What Lean's extensions have noted: pairs of the extension's name and its entries.</summary>
    public CompiledValue Entries { get; private set; }

    public CompiledValue ConstantName(int number) => _constantNames.Element(number);

    public CompiledValue Constant(int number) => _constants.Element(number);

    /// <summary>A constant whose name is the one that the module's list of names has for it.</summary>
    public CompiledConstant Constant(int number, CompiledNames names, out int name)
    {
        var constant = new CompiledConstant(Constant(number));
        name = names.Of(constant.Name);
        int listed = names.Of(ConstantName(number));
        return name == listed ? constant : throw Damaged($"it lists {names.Joined(listed, '.')} and holds {names.Joined(name, '.')} there");
    }

    public static CompiledModule Open(string name, string path, OpenFiles openFiles)
    {
        var module = new CompiledModule(name, path);
        try
        {
            module.Read(openFiles);
            return module;
        }
        catch
        {
            module.Dispose();
            throw;
        }
    }

    private void Read(OpenFiles openFiles)
    {
        _files.Add(CompiledFile.Open(Path, openFiles));
        CompiledValue data = Description();
        if (data.Flag(0))
        {
            foreach (string part in LaterParts)
            {
                string path = Path + part;
                if (!File.Exists(path))
                    throw Damaged($"the part {System.IO.Path.GetFileName(path)} is missing, without which it states theorems and not their proofs");
                CompiledFile file = CompiledFile.Open(path, openFiles);
                _files.Add(file);
                if (file.Format != Format || file.LeanVersion != LeanVersion || file.LeanGitHash != LeanGitHash)
                    throw file.Damaged("it was written by another Lean than the module's first part");
            }
            data = Description();
            if (!data.Flag(0)) throw _files[^1].Damaged("it belongs to a module of another kind than the first part");
        }
        Imports = data.Pointer(0);
        _constantNames = data.Pointer(1);
        _constants = data.Pointer(2);
        Entries = data.Pointer(4);
        ConstantCount = _constants.ArrayLength();
        if (_constantNames.ArrayLength() != ConstantCount) throw Damaged("it names another number of constants than it holds");
    }

    // The description of the module in its last part.
    private CompiledValue Description()
    {
        CompiledFile last = _files[^1];
        // A part that adds nothing has no objects and points to the description in an earlier one.
        if ((last.RootAddress & 1) != 0) throw last.Damaged("its header points to no object");
        CompiledValue data = Follow(last, last.Length, last.RootAddress);
        data.Expect("description of a module", 0, Format == 2 ? 5 : 7, 1);
        return data;
    }

    /// <summary>What a pointer in an object of this module leads to.</summary>
    /// <param name="from">The file and the place of the object that holds it.</param>
    internal CompiledValue Follow(CompiledFile from, long at, ulong pointer)
    {
        if ((pointer & 1) != 0) return CompiledValue.OfNumber(this, pointer >> 1);
        for (int i = _files.Count - 1; i >= 0; i--)
        {
            CompiledFile file = _files[i];
            ulong to = unchecked(pointer - file.BaseAddress);
            if (to >= (ulong)file.Length) continue;
            if ((to & 7) != 0 || (long)to < file.ObjectsAt || (long)to > file.Length - 8) break;
            // Lean writes an object after all it points to. That is what makes every walk end.
            if (file.Number > from.Number || (file == from && (long)to >= at))
                throw from.Damaged($"the object at byte {at} points forward");
            return CompiledValue.At(this, file, (long)to);
        }
        throw from.Damaged($"the object at byte {at} points to no object of the module");
    }

    public CompiledFileException Damaged(string reason) => new(Path, reason);

    public void Dispose()
    {
        foreach (CompiledFile file in _files) file.Dispose();
    }
}

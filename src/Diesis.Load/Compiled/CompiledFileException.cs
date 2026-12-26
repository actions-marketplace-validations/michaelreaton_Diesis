// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;

namespace Diesis.Load.Compiled;

/// <summary>A compiled module of Lean that is damaged, incomplete or of a kind this reader does not know.</summary>
internal class CompiledFileException(string path, string reason) : Exception($"{path}: {reason}")
{
    public string Path { get; } = path;

    public string Reason { get; } = reason;
}

/// <summary>Two compiled modules, each in order for itself, that declare one name with two meanings.</summary>
internal sealed class CompiledClashException(CompiledModule one, CompiledModule other, string name)
    : CompiledFileException(other.Path, $"{name} is declared in {one.Name} and in {other.Name}, and not as one theorem")
{
    public string Declaration { get; } = name;

    public CompiledModule One { get; } = one;

    public CompiledModule Other { get; } = other;
}

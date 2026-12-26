// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Collections.Generic;

namespace Diesis.Load.Compiled;

/// <summary>What a constant of a compiled module is.</summary>
internal enum CompiledKind
{
    Axiom = 0,
    Definition = 1,
    Theorem = 2,
    Opaque = 3,
    Quotient = 4,
    Inductive = 5,
    Constructor = 6,
    Recursor = 7,
}

/// <summary>How far Lean's kernel vouches for a definition.</summary>
internal enum CompiledSafety
{
    Unsafe = 0,
    Safe = 1,
    Partial = 2,
}

/// <summary>A constant of a compiled module, whose shape was checked. The fields are read when asked for.</summary>
internal readonly struct CompiledConstant
{
    // The fields that every constant has are an object of their own: the name, the level
    // parameters and the type.
    private readonly CompiledValue _value, _common;

    public CompiledConstant(CompiledValue constant)
    {
        constant.Expect("constant", 1, 0);
        Kind = constant.Tag <= (int)CompiledKind.Recursor
            ? (CompiledKind)constant.Tag
            : throw constant.Place.File.Damaged($"the object at byte {constant.Place.At} is no constant");
        _value = constant.Pointer(0);
        (int pointers, int bytes) = Kind switch
        {
            CompiledKind.Axiom or CompiledKind.Quotient => (1, 1),
            CompiledKind.Definition => (4, 1),
            CompiledKind.Theorem => (3, 0),
            CompiledKind.Opaque => (3, 1),
            CompiledKind.Inductive => (6, 7),
            CompiledKind.Constructor => (5, 1),
            _ => (7, 2),
        };
        _value.Expect("constant", 0, pointers, bytes);
        _common = _value.Pointer(0);
        _common.Expect("constant", 0, 3, 0);
    }

    public CompiledKind Kind { get; }

    public CompiledValue Name => _common.Pointer(0);

    public List<CompiledValue> LevelParameters => _common.Pointer(1).List();

    public CompiledValue Type => _common.Pointer(2);

    /// <summary>The value of a definition or an opaque constant, or the proof of a theorem.</summary>
    public CompiledValue Value => _value.Pointer(1);

    /// <summary>The reduction hint of a definition: 0 for opaque, 1 for an abbreviation, or an object with the height.</summary>
    public CompiledValue Hint => _value.Pointer(2);

    public CompiledSafety Safety => Kind switch
    {
        CompiledKind.Definition => _value.DataByte(0) is var safety and <= 2
            ? (CompiledSafety)safety
            : throw _value.Place.File.Damaged($"the definition at byte {_value.Place.At} has no known safety"),
        CompiledKind.Axiom or CompiledKind.Opaque or CompiledKind.Constructor => Unsafe(0),
        CompiledKind.Inductive or CompiledKind.Recursor => Unsafe(1),
        _ => CompiledSafety.Safe,
    };

    private CompiledSafety Unsafe(int flag) => _value.Flag(flag) ? CompiledSafety.Unsafe : CompiledSafety.Safe;

    /// <summary>The names declared together with it.</summary>
    public List<CompiledValue> All => _value.Pointer(Kind switch
    {
        CompiledKind.Definition or CompiledKind.Inductive => 3,
        CompiledKind.Recursor => 1,
        _ => 2,
    }).List();

    /// <summary>One of the fields that only its kind has, by its place in Lean's structure.</summary>
    public CompiledValue Field(int number) => _value.Pointer(number);

    public uint Count(int field) => _value.Pointer(field).Small("count");

    public bool Flag(int number) => _value.Flag(number);

    public int DataByte(int number) => _value.DataByte(number);
}

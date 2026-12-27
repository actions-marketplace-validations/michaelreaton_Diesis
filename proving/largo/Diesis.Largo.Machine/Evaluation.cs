// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

namespace Diesis.Largo;

/// <summary>With these locals this program gives this value.</summary>
public readonly struct Evaluation(int locals, int code, int value)
{
    public int Locals { get; } = locals;
    public int Code { get; } = code;
    public int Value { get; } = value;
}

// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;

namespace Diesis.Proving;

/// <summary>
/// The compiled code has something for which there is no exact model. No model is made then, not even of a part.
/// </summary>
internal sealed class NotModeledException : Exception
{
    /// <param name="construct">What is not modeled, in the same words wherever it occurs, so that occurrences can be counted.</param>
    /// <param name="method">The method it is in.</param>
    /// <param name="offset">The offset of the instruction in the method's code, or null when it is not one instruction.</param>
    public NotModeledException(string construct, string? method = null, int? offset = null)
        : base(Describe(construct, method, offset))
    {
        Construct = construct;
        Method = method;
        Offset = offset;
    }

    public NotModeledException() : this("unknown")
    {
    }

    public NotModeledException(string message, Exception innerException) : base(message, innerException) => Construct = message;

    public string Construct { get; }

    public string? Method { get; }

    public int? Offset { get; }

    private static string Describe(string construct, string? method, int? offset)
        => method is null ? $"No model for {construct}."
            : offset is { } at ? $"No model for {construct} in {method}, at IL_{at:x4}."
            : $"No model for {construct} in {method}.";
}

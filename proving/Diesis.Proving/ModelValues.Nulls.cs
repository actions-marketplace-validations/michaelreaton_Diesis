// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

namespace Diesis.Proving;

/// <remarks>
/// An array or object that may be null is an <c>Option</c> in Lean. What it has is only asked for where the question whether it is null was answered with no: a use of null is a
/// <c>NullReferenceException</c> before that.
/// </remarks>
internal sealed partial class ModelValues
{
    public ModelValue None(ModelType type)
    {
        Require(type.IsOptional);
        return Make(ModelOperation.None, type, 0);
    }

    public ModelValue Some(ModelValue content) => Make(ModelOperation.Some, ModelType.OptionalOf(content.Type), 0, content);

    public ModelValue IsNone(ModelValue value)
    {
        Require(value.Type.IsOptional);
        if (value.Operation == ModelOperation.None) return True;
        if (value.Operation == ModelOperation.Some) return False;
        // One of the two ways has the answer already.
        if (value.Operation == ModelOperation.Select && (IsKnown(value.Arguments[1]) || IsKnown(value.Arguments[2]))) return Select(value.Arguments[0], IsNone(value.Arguments[1]), IsNone(value.Arguments[2]));
        return Make(ModelOperation.IsNone, ModelType.Bool, 0, value);

        static bool IsKnown(ModelValue way) => way.Operation is ModelOperation.None or ModelOperation.Some;
    }

    /// <summary>The array or object itself. The caller has made sure that it is not null.</summary>
    public ModelValue Content(ModelValue value)
    {
        Require(value.Type.IsOptional);
        return value.Operation == ModelOperation.Some ? value.Arguments[0] : Make(ModelOperation.Content, value.Type.Element!, 0, value, Unread(value.Type.Element!));
    }

    /// <summary>Whether something here depends on what a dictionary has for a key.</summary>
    public bool HasLookups { get; private set; }

    /// <summary>What a dictionary has for a key. What the code has just written there is found at once.</summary>
    /// <param name="pairs">The pairs that were written, in their order.</param>
    /// <param name="key">The key.</param>
    public ModelValue Lookup(ModelValue pairs, ModelValue key)
    {
        Require(pairs.Type.Element is { Kind: ModelTypeKind.Tuple, Parts: [var kept, _] } && kept.Type == key.Type);
        ModelType found = ModelType.OptionalOf(pairs.Type.Element!.Parts[1].Type);
        for (; pairs.Operation == ModelOperation.Push && IsOneKey(Part(pairs.Arguments[1], 0), key) is { } isOne; pairs = pairs.Arguments[0])
            if (isOne) return Some(Part(pairs.Arguments[1], 1));
        if (pairs.Operation == ModelOperation.EmptyArray) return None(found);
        HasLookups = true;
        return Make(ModelOperation.Lookup, found, 0, pairs, key);

        // Null when it depends on the call.
        static bool? IsOneKey(ModelValue a, ModelValue b)
            => a == b ? true : (a.IsLiteral && b.IsLiteral) || (IsWritten(a) && IsWritten(b)) ? false : null;

        // Two texts or answers that stand in the code, and are not the same one.
        static bool IsWritten(ModelValue a) => a.Operation is ModelOperation.Text or ModelOperation.True or ModelOperation.False;
    }
}

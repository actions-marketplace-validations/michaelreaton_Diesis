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
}

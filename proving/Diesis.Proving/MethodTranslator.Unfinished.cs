// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Linq;

namespace Diesis.Proving;

/// <remarks>
/// A class without a field that can be written is a value in a model, whoever has the object. That is right once the object is finished. While its constructor or an <c>init</c> setter runs, a
/// <c>readonly</c> field can still get another value, and whoever got the object before that sees it.
/// </remarks>
internal sealed partial class MethodTranslator
{
    /// <summary>
    /// A constructor or an <c>init</c> setter can call other methods of its object. One of those that stores the object or gives it back gives it away before it is finished, although it does not
    /// know that itself.
    /// </summary>
    /// <param name="callee">The method that is called.</param>
    /// <param name="model">Its model.</param>
    /// <param name="given">What the call hands over.</param>
    /// <param name="state">What the variables have before the call.</param>
    /// <param name="instruction">The call.</param>
    private void RequireNotGivenAwayUnfinished(CilMethod callee, MethodModel model, ModelValue?[] given, CodeState state, CilInstruction instruction)
    {
        // Another constructor or setter of the object is asked the same about its own calls.
        if (!IsUnfinishedHere || callee.WritesReadOnlyFields) return;
        for (int i = 0; i < given.Length; i++)
        {
            if (given[i]?.Place is not { Path.IsEmpty: true } place || place.Variable >= FirstMade || state.Variable(place.Variable)?.Type is not { Record.IsObject: true } type) continue;
            // A method of a base class has it as an object of that class. That can be a value, although the class of the object has fields that can be written.
            if (callee.Parameters[i].IsThis) type = CodeTypes.OfThis(callee);
            if (type is { IsReference: false, Record: { } own } && MayHave(model.Result, own)) throw Refuse("an object that is given away before it is ready", instruction);
        }
    }

    /// <summary>Whether the fields of <c>this</c> can still get other values when the method has ended. Any setter counts, as long as its name says so.</summary>
    private bool IsUnfinishedHere => _method.WritesReadOnlyFields || _method.Name.StartsWith("set_", StringComparison.Ordinal);

    /// <summary>Whether a value of a type can be an object of a class or have one in it. Of what an interface stands for, that is not known.</summary>
    private static bool MayHave(ModelType type, ModelRecord own)
        => type.Kind is ModelTypeKind.Function or ModelTypeKind.Address or ModelTypeKind.Exception
            || type.Record is { IsInterface: true }
            || (type.Record is { IsObject: true } record && (record.IsOrDerivesFrom(own) || own.IsOrDerivesFrom(record)))
            || (type.Element is { } element && MayHave(element, own))
            || type.Parts.Any(p => MayHave(p.Type, own));
}

// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Linq;

namespace Diesis.Proving;

/// <summary>An array or object that a method was given and has put into a field, whenever it returns. From then on it has two names.</summary>
/// <param name="From">Where the method was given it.</param>
/// <param name="To">The field that has it now.</param>
internal readonly record struct KeptPlace(WrittenPlace From, WrittenPlace To);

/// <remarks>
/// A constructor often keeps an array that it is given: <c>_values = values;</c>. The model has its content twice then, in the parameter and in the field, which is right as long as nobody writes to it.
/// So the method itself may not write there, and its caller has to know that both are one: it goes on with the place in the field for each of its own names, as after <c>stock.Values = values;</c>. That
/// is only right when the field has this array on every way that returns, and when nobody else has it.
/// An object that is made here can have what others have as well, such as the object of a lambda that uses an array of the caller, as long as the method writes to neither and gives the object to nobody.
/// Whatever is not shown here is refused.
/// </remarks>
internal sealed partial class MethodTranslator
{
    /// <summary>Why a field is not given what someone else has.</summary>
    private const string OfOthers = "a field for an array or object that others have";

    /// <summary>What has two names here: where it was, the field that has it too, and the instruction that puts it there.</summary>
    private readonly List<(ModelPlace From, ModelPlace Field, int Offset)> _shared = [];

    /// <summary>What it keeps on every way that returns, when all its code is read.</summary>
    private KeptPlace[] _kept = [];

    /// <summary>Each field that is given an array or object, and by which instruction.</summary>
    private readonly List<(ModelPlace Field, int Offset)> _fieldsSet = [];

    /// <summary>What called methods write into, but for the constructor of the object. That one is called before anything is in its fields.</summary>
    private readonly List<ModelPlace> _writtenByCalls = [];

    /// <summary>The places that were moved into another object, a list or a dictionary, and those that were given back.</summary>
    private readonly HashSet<int> _leftHere = [];

    /// <summary>The model of a method for a caller that does not ask what it keeps.</summary>
    private MethodModel ModelOfOneThatKeepsNothing(CilMethod callee, CilInstruction instruction)
        => _models(callee) is { Keeps.Count: 0 } model ? model : throw Refuse(OfOthers, instruction);

    /// <summary>The number of the parameter through which the method has a place, for one that is no variable of the caller.</summary>
    private int? GivenThrough(ModelPlace place)
        => place.Variable - _parameters.Count - _localTypes.Length is >= 0 and int number && number < _parameters.Count && _parameters[number] is { Function: null, KnownType: null }
            && (_parameters[number].IsThis || !_method.Signature.ParameterTypes[number - (_method.IsStatic ? 0 : 1)].IsPlace) ? number : null;

    /// <summary>Whether a place is that of an object, or in one: what is there is no part of a struct in a variable.</summary>
    private static bool IsInAnObject(ModelPlace place, CodeState state)
        => place.Path.All(static s => s.Index is null) && state.Variable(place.Variable) is { } whole && ContentOf(whole.Type) is { Record: { IsObject: true, IsInterface: false } } or { Kind: ModelTypeKind.Array };

    /// <summary>Whether something was made here and is in a variable only.</summary>
    private bool IsMadeHere(ModelPlace place)
        => place.Variable >= FirstMade && !_givenAway.Contains(place.Variable) && !_staticFields.ContainsValue(place.Variable) && !_readOnly.Contains(place.Variable) && !_tables.Contains(place.Variable)
            && !_aside.Contains(place.Variable);

    /// <summary>A field gets an array or object that has another name already. Whether that can be said about the whole method is asked at the end.</summary>
    private void NoteShared(ModelPlace from, ModelPlace field, CilInstruction instruction, CodeState state)
    {
        bool isGiven = GivenThrough(from) is not null, isKept = isGiven && GivenThrough(field) is not null;
        if (from.Variable == field.Variable || _open is not null || _method.Initializer is not null || !IsInAnObject(from, state) || !IsInAnObject(field, state) || HoldersOf(field, state)
            || !(isKept || (IsMadeHere(field) && (isGiven || IsMadeHere(from))))) throw Refuse(OfOthers, instruction);
        _shared.Add((from, field, instruction.Offset));
    }

    /// <summary>What the method keeps, when all its code is read.</summary>
    /// <param name="ends">Each way that returns, with what the parameters have then.</param>
    /// <param name="before">What they had when the method was called.</param>
    /// <param name="same">The variables that have one value on every way.</param>
    private KeptPlace[] Kept(IReadOnlyList<(StepPlace Place, ReturnStep Step)> ends, ModelValue?[] before, Dictionary<ModelValue, ModelValue> same)
    {
        // Many of these questions overlap: most methods that one of them refuses are refused by another one as well. Each asks for a reason of its own why two names are harmless, so none is left out.
        var kept = new List<KeptPlace>();
        foreach ((ModelPlace from, ModelPlace field, int offset) in _shared.Distinct())
        {
            // Nothing writes to it, under either name, and the field gets nothing else. What a call of the method itself writes is not known here.
            if (_ownCalls.Count > 0 || IsWritten(from, isField: false) || IsWritten(field, isField: true) || _fieldsSet.Any(s => s.Offset != offset && (s.Field.IsIn(field) || field.IsIn(s.Field) || s.Field.IsIn(from) || from.IsIn(s.Field)))) throw Refuse(OfOthers);
            if (GivenThrough(field) is not { } owner)
            {
                if (_leftHere.Contains(field.Variable) || (from.Variable >= FirstMade && _leftHere.Contains(from.Variable))) throw Refuse(OfOthers);
                continue;
            }
            // The caller goes on with the field for its own name, so it has to be there on every way, and only once. What is given back may be what was kept, unless it is the object that has it now.
            int number = GivenThrough(from)!.Value;
            if (_shared.Any(s => s.Field != field && GivenThrough(s.Field) is not null && (s.From.IsIn(from) || from.IsIn(s.From)))
                || (_givesOwn && !(GivesBack() is { Path.IsEmpty: true } back && back.Parameter == owner))
                || !ends.All(e => e.Step.Left![owner] is { } left && Has(Resolve(left, same), field, _values.At(before[number]!, from.Path.AsSpan()), before[number]!, e.Place))) throw Refuse(OfOthers);
            var one = new KeptPlace(new WrittenPlace(number, FieldsOf(number, from)), new WrittenPlace(owner, FieldsOf(owner, field)));
            if (!kept.Any(k => k.From.Is(one.From.Parameter, one.From.Path) && k.To.Is(one.To.Parameter, one.To.Path))) kept.Add(one);
        }
        return [.. kept];

        // An object is never written as a whole here: only a call can do so, and those are asked beside it. What puts something into the field has its instruction in the list of these, also when it is null.
        bool IsWritten(ModelPlace place, bool isField)
            => _writtenByCalls.Any(w => w.IsIn(place) || place.IsIn(w))
                || _writes.Any(w => (w.Place.IsIn(place) || (place.IsIn(w.Place) && w.Place.Path.Length > StartOf(w.Place))) && !(isField && w.IsField && (w.Place == place || IsAround(w.Place, place))));

        // The variable with a question mark in which an array or object is.
        static bool IsAround(ModelPlace variable, ModelPlace place) => place.Path is [.., { Field: 0, Index: null }] && place.IsIn(variable) && variable.Path.Length == place.Path.Length - 1;

        int StartOf(ModelPlace place) => GivenThrough(place) is { } number ? PathToContent(number).Length : 0;

        ImmutableArray<int> FieldsOf(int parameter, ModelPlace place) => [.. place.Path.Skip(PathToContent(parameter).Length).Select(static s => s.Field)];

        bool Has(ModelValue owner, ModelPlace field, ModelValue given, ModelValue whole, StepPlace end)
        {
            if (_nulls.ContainsKey(given)) return false;
            if (_values.At(owner, field.Path.AsSpan()) == given) return true;
            // Null is there when null was given.
            return !field.Path.IsEmpty && _values.At(owner, field.Path.AsSpan()[..^1]) is { Type.IsOptional: true } there && whole.Type.IsOptional && _values.Content(whole) == given
                && (there == whole || (there.Operation == ModelOperation.None && Known(_values.IsNone(whole), end) == _values.True)
                    || (there.Operation == ModelOperation.Select && there.Arguments[0] == _values.IsNone(whole) && there.Arguments[1].Operation == ModelOperation.None && there.Arguments[2] == _values.Some(given)));
        }
    }

    /// <summary>After a call: the caller's names for what the method has kept are names for the field now.</summary>
    /// <param name="model">The model of the method.</param>
    /// <param name="given">What the method was given.</param>
    /// <param name="state">What the variables and the stack hold after the call.</param>
    /// <param name="instruction">The call.</param>
    private void GoOnWithKept(MethodModel model, ModelValue?[] given, CodeState state, CilInstruction instruction)
    {
        foreach (KeptPlace kept in model.Keeps)
        {
            // Null is nothing that two could have.
            if (given[kept.From.Parameter] == _null) continue;
            if (given[kept.From.Parameter]?.Place is not { } argument || given[kept.To.Parameter]?.Place is not { } owner) throw Refuse(OfOthers, instruction);
            // What is in a field of the argument was there, or the method that was called would not have kept it.
            ModelPlace handed = kept.From.Path.IsEmpty ? argument : InArgument(kept.From, argument, state), from = ToContent(handed, state), field = ToContent(InArgument(kept.To, owner, state), state);
            // Nobody has asked yet whether the argument is null. Then the field may have null as well, and what goes there is what the argument has, whichever it is.
            ModelPlace? around = from != handed && field.Path is [.., { Field: 0, Index: null }] && field with { Path = field.Path[..^1] } is var above && TypeIn(above, state) is { IsOptional: true } ? above : null;
            // Given twice, it would have two places.
            if (from.Variable == owner.Variable || given.Where((g, i) => i != kept.From.Parameter && g?.Place is { } other && other.Variable == from.Variable).Any()) throw Refuse(OfOthers, instruction);
            if (TypeIn(from, state) is not { } type || TypeIn(field, state) != type || !type.IsReference) throw Refuse(OfOthers, instruction);
            _fieldsSet.Add((field, instruction.Offset));
            if (IsOfOthers(from))
            {
                NoteShared(from, field, instruction, state);
                if (around is not null) Write(state, _values.Address(around), _values.At(state.Variable(handed.Variable)!, handed.Path.AsSpan()), instruction, WriteKind.Noted);
                // The field cannot have null, or somebody has asked before, so the method that was called has shown that this is there.
                else Write(state, _values.Address(field), Read(state, _values.Address(from), instruction), instruction, WriteKind.Noted);
                continue;
            }
            if (around is not null) Move(handed, around, state);
            else Move(from, field, state);
            state.Variable(from.Variable) = null;
        }
    }
}

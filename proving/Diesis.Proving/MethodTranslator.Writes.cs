// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Linq;

namespace Diesis.Proving;

/// <summary>An array or object that a method writes into, or what a <c>ref</c> refers to.</summary>
/// <param name="Parameter">The number of the parameter through which the method has it.</param>
/// <param name="Path">The numbers of the fields that lead there, from what is there on when the parameter may be null.</param>
internal readonly record struct WrittenPlace(int Parameter, ImmutableArray<int> Path)
{
    public bool Is(int parameter, ImmutableArray<int> path) => Parameter == parameter && Path.AsSpan().SequenceEqual(path.AsSpan());
}

/// <remarks>
/// Two parameters may be one object, and then a write through the one is seen through the other. The model does not know that, so it needs to be told that they are two. Whether something was written
/// cannot be seen from what is there in the end: a method can put the old value back, or end with an exception. So each write is noted when the code makes it.
/// </remarks>
internal sealed partial class MethodTranslator
{
    /// <summary>Each write, on every way through the method.</summary>
    private readonly List<(ModelPlace Place, bool IsField)> _writes = [];

    /// <summary>What was there when the method was called and is written into. Known when all the code is read.</summary>
    private List<WrittenPlace> _writtenPlaces = [];

    /// <summary>Where the arrays and objects were that a field had before it was given another one.</summary>
    private readonly Dictionary<int, List<ModelPlace>> _asideFrom = [];

    /// <summary>
    /// What a field had goes on without it, because a variable still has it. From there it can come into the result, into another object or into a called method, where nobody sees that a second field of the
    /// caller may have it too. So it counts as written, with everything in it. Only what is dropped with the field does not.
    /// </summary>
    private void PutAside(int aside, ModelPlace field)
    {
        _aside.Add(aside);
        if (!_asideFrom.TryGetValue(aside, out List<ModelPlace>? from)) _asideFrom.Add(aside, from = []);
        from.Add(field);
        NoteWritesIn(field, TypeOfPlace(field));
    }

    private ModelType? TypeOfPlace(ModelPlace place)
    {
        int parameter = place.Variable - _parameters.Count - _localTypes.Length;
        if (parameter < 0 || parameter >= _parameters.Count) return null;
        ModelType type = TypeOfPlace(_parameters[parameter]);
        foreach (PlaceStep step in place.Path) type = step.Index is null && !type.IsOptional ? type.Parts[step.Field].Type : type.Element!;
        return type;
    }

    /// <summary>Notes a write to an array or object and to each that is in it.</summary>
    private void NoteWritesIn(ModelPlace place, ModelType? type)
    {
        // What was made here, nobody else has.
        if (type is null) return;
        if (type.IsReference) NoteWrite(place, isField: false);
        if (type.IsOptional) NoteWritesIn(place.Below(0), type.Element);
        // An object in an array is never written to.
        else for (int i = 0; i < type.Parts.Count; i++) NoteWritesIn(place.Below(i), type.Parts[i].Type);
    }

    /// <summary>Notes a write to a place. What changes is the array or object in which the place is, or that is there itself.</summary>
    /// <param name="place">Where something else is afterwards.</param>
    /// <param name="isField">Whether a field gets another array or object. Then this one is not written into, but the object that has the field is.</param>
    private void NoteWrite(ModelPlace place, bool isField)
    {
        if (!_writes.Contains((place, isField))) _writes.Add((place, isField));
    }

    /// <summary>What is written into, of all that was there when the method was called. It is known when all the code is read: a loop can write into what it puts aside further down.</summary>
    private List<WrittenPlace> FindWrittenPlaces()
    {
        var found = new List<WrittenPlace>();
        var seen = new HashSet<(int Variable, string Path, bool IsField)>();
        foreach ((ModelPlace place, bool isField) in _writes) Find(place, isField);
        return found;

        void Find(ModelPlace place, bool isField)
        {
            if (!seen.Add((place.Variable, string.Join('.', place.Path), isField))) return;
            if (_asideFrom.TryGetValue(place.Variable, out List<ModelPlace>? from))
                foreach (ModelPlace before in from) Find(before with { Path = before.Path.AddRange(place.Path) }, isField);

            int parameter = place.Variable - _parameters.Count - _localTypes.Length;
            if (parameter < 0 || parameter >= _parameters.Count) return;
            ModelType type = TypeOfPlace(_parameters[parameter]);
            int start = 0;
            while (type.IsOptional) (type, start) = (type.Element!, start + 1);
            int whole = start;
            for (int i = start; i < place.Path.Length; i++)
            {
                PlaceStep step = place.Path[i];
                type = step.Index is null && !type.IsOptional ? type.Parts[step.Field].Type : type.Element!;
                if (type.IsReference && !(isField && i == place.Path.Length - 1)) whole = i + 1;
            }
            if (place.Path.Take(whole).Any(static s => s.Index is not null)) throw Refuse("a change of an object in an array");
            ImmutableArray<int> path = [.. place.Path.Take(whole).Skip(start).Select(static s => s.Field)];
            if (!found.Any(w => w.Is(parameter, path))) found.Add(new WrittenPlace(parameter, path));
        }
    }

    /// <summary>Notes what a called method writes into, also when it puts back what was there.</summary>
    private void NoteWritesOf(CilMethod callee, MethodModel model, ModelValue?[] given, CodeState state, CilInstruction instruction)
    {
        foreach (WrittenPlace written in model.WrittenPlaces)
        {
            if (given[written.Parameter] is not { } argument || argument == _null) continue;
            ModelPlace place = argument.Place ?? throw Refuse("a change in an object that does not change");
            // The caller may have a place for what can be null, and the array or object is one step further.
            for (ModelType? at = state.Variable(place.Variable) is { } whole ? _values.At(whole, place.Path.AsSpan()).Type : null; at is { IsOptional: true }; at = at.Element) place = place.Below(0);
            place = place with { Path = place.Path.AddRange(written.Path.Select(static f => new PlaceStep(f, null))) };
            // What has another value is asked about when it is written here. This is another object with the same content, after which nothing has another value.
            if (!model.Written.Contains(written.Parameter)) RequireNothingReplaced(callee, place, TypeKnown(model, written), state, instruction);
            NoteChange(place, state);
            NoteWrite(place, isField: false);
        }
    }

    /// <summary>As what a method knows the array or object that it writes into. That can be a base class of what the caller has. Null when the model does not say it.</summary>
    private static ModelType? TypeKnown(MethodModel model, WrittenPlace written)
    {
        ModelType? type = model.Inputs[written.Parameter]?.Type;
        while (type is { IsOptional: true }) type = type.Element;
        foreach (int field in written.Path) type = type is null ? null : type.IsOptional ? type.Element : type.Parts[field].Type;
        return type;
    }
}

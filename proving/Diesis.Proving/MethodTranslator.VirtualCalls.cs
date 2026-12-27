// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>
/// A call of a virtual method runs the one that the class of the object has. That class is known where the object was made in this method, and where no class can have another method. For an
/// object that the method is given, the code knows only from which class it is derived. The model then speaks about objects of exactly that class, <see cref="MethodModel.ExactClasses"/>
/// names it, and a theorem about the method has to say it.
/// </summary>
internal sealed partial class MethodTranslator
{
    /// <summary>Why a method has no model that is right for all calls when it has one for objects of a certain class.</summary>
    private const string AnotherMethod = "a call that may be of another method";

    /// <summary>The variables with an object that was made by an instruction of this method, so that its class is known.</summary>
    private readonly HashSet<int> _new = [];

    /// <summary>The classes of which every object has to be exactly that, or the model is wrong.</summary>
    private readonly HashSet<ModelRecord> _exact = [];

    /// <summary>The classes under whose name this method, or one that it calls, may have kept an object of a class that is derived from it. The model does not know such an object from any other.</summary>
    private readonly HashSet<ModelRecord> _mixed = [];

    /// <summary>The method that a call of a virtual method runs.</summary>
    private CilMethod Overriding(CilMethod callee, CilInstruction instruction, CodeState state)
    {
        int under = callee.Signature.ParameterTypes.Length;
        if (callee.IsStatic || state.Stack.Count <= under) throw Refuse(AnotherMethod, instruction);
        ModelValue asked = state.Stack[^(under + 1)];
        if (asked.Place is null && asked.Type.Record is null) throw Refuse(AnotherMethod, instruction);
        ModelValue there = asked.Place is null ? asked : Read(state, asked, instruction);
        if (there.Type.Record is not { IsObject: true, IsInterface: false, Definition: { } from } record) throw Refuse(AnotherMethod, instruction);
        CilMethod? found;
        try
        {
            found = VirtualMethods.On(from.Assembly, from.Type, record.Arguments, callee);
        }
        catch (NotModeledException problem)
        {
            throw Refuse(problem.Construct, instruction);
        }
        if (found is null) throw Refuse(AnotherMethod, instruction);
        if (found.IsFinal || from.Assembly.IsLast(from.Type) || (asked.Place is { Path.IsEmpty: true } made && _new.Contains(made.Variable))) return found;
        // No object is exactly of such a class. What is said about all of them would say nothing.
        if ((from.Assembly.Metadata.GetTypeDefinition(from.Type).Attributes & TypeAttributes.Abstract) != 0) throw Refuse(AnotherMethod, instruction);
        _exact.Add(record);
        return found;
    }

    /// <summary>
    /// A method that the class of the object inherits, for objects of that class. Its own model speaks about objects of its own class, and says nothing about others when the method calls what a class
    /// below may have filled in another way.
    /// </summary>
    /// <returns>Null when its own model is right, or when there is no better one.</returns>
    private CilMethod? OnItsClass(CilMethod callee, ModelValue? self, CilInstruction instruction, CodeState state)
    {
        // Before the constructor of a base class runs, some fields of the object have their values already. A model of a constructor begins with an empty object.
        if (callee.IsStatic || callee.IsConstructor || callee.HasNoObject || self is null || (self.Place is null && self.Type.Record is null) || callee.On is not null) return null;
        ModelType type = (self.Place is null ? self : Read(state, self, instruction)).Type;
        if (type.Record is not { IsObject: true, IsInterface: false, Definition: { } from } own || CodeTypes.OfThis(callee).Record is not { IsObject: true } declaring || own == declaring || !own.IsOrDerivesFrom(declaring)) return null;
        try
        {
            if (!_models(callee).ExactClasses.Contains(declaring)) return null;
        }
        catch (NotModeledException)
        {
            // It may call a method that its class leaves open.
        }
        CilType below = from.Assembly.Types.GetTypeFromDefinition(from.Assembly.Metadata, from.Type, 0);
        if (own.Arguments.Count > 0) below = from.Assembly.Types.GetGenericInstantiation(below, [.. own.Arguments]);
        return new CilMethod(callee.Assembly, callee.Handle, callee.Context, callee.Functions, callee.Initializer, callee.KnownTypes) { On = below };
    }

    /// <summary>
    /// Whether a variable gets a new object, which nothing can change, of a class that is derived from its own. As long as no ways meet, the variable has the place of the object, and so its class
    /// is known.
    /// </summary>
    private bool IsNewOfAnotherClass(ModelValue value, CilType type, CodeState state)
        => value.Place is { Path.IsEmpty: true } made && _new.Contains(made.Variable) && CodeTypes.IsFixed(type) && state.Variable(made.Variable)?.Type is { Record: { IsFixed: true } own } there
            && CodeTypes.Of(type) is { Record: { } wanted } into && there != into && own.IsOrDerivesFrom(wanted);

    /// <summary>Where ways may meet, a variable has the value of such an object, under the name of its own class.</summary>
    private void ForgetClasses(CodeState state)
    {
        for (int i = 0; i < state.Locals.Length; i++)
        {
            if (state.Locals[i] is not { } value || !IsNewOfAnotherClass(value, _localTypes[i], state)) continue;
            ModelPlace made = value.Place!;
            int[] same = [.. Enumerable.Range(i, state.Locals.Length - i).Where(j => state.Locals[j]?.Place == made)];
            ModelValue content = Settle(state, value, null);
            foreach (int j in same)
            {
                ModelType into = CodeTypes.Of(_localTypes[j]);
                Mix(content.Type, into);
                state.Locals[j] = AsBase(content, into, null) ?? throw Refuse("a value of another type than its variable");
            }
        }
    }

    /// <summary>Notes that an object is from now on known by the name of a class that its own is derived from.</summary>
    private void Mix(ModelType own, ModelType into)
    {
        (own, into) = (ContentOf(own), ContentOf(into));
        if (own != into && into.Record is { IsObject: true, IsInterface: false } known) _mixed.Add(known);
    }

    /// <summary>Notes that nobody knows of which classes the objects in a value are.</summary>
    private void MixAll(ModelType type)
    {
        foreach (ModelRecord record in ClassesIn([type]))
            if (record.Definition is not { } from || !from.Assembly.IsLast(from.Type)) _mixed.Add(record);
    }

    /// <summary>The object that a method is called on, as one of the class that the method knows it by. That class is noted when the object has another one.</summary>
    private ModelValue AsThisOf(CilMethod callee, ModelValue there, List<ModelType> handed, CilInstruction instruction)
    {
        ModelType known = CodeTypes.OfThis(callee);
        if (there.Type != known) handed.Add(known);
        return AsBase(there, known, instruction) ?? throw Refuse("a method of a base class", instruction);
    }

    /// <summary>What a method is given, as the model of the method takes it: an object as one of the class that the method knows it by, or tests it for.</summary>
    private ModelValue AsInputOf(CodeParameter parameter, ModelType known, ModelValue argument, List<ModelType> handed, CilInstruction instruction)
    {
        ModelType content = ContentOf(known);
        if (!IsNoObjectOfType(argument) && ContentOf(argument.Type) != content)
        {
            handed.Add(content);
            // An object that cannot change may be kept by the method that is called.
            if (!content.IsReference) Mix(argument.Type, content);
        }
        return HandedOver(argument, parameter, known, instruction);
    }

    /// <summary>What a method that is called needs to be true of the classes of its objects is needed here as well.</summary>
    /// <param name="model">The method.</param>
    /// <param name="isNew">Whether it is a constructor that makes an object of its own class.</param>
    /// <param name="handed">For each object that is known to the method by the name of another class than here, that class.</param>
    /// <param name="instruction">The call.</param>
    private void RequireClasses(MethodModel model, bool isNew, IEnumerable<ModelType> handed, CilInstruction instruction)
    {
        _mixed.UnionWith(model.Mixed);
        var asked = new HashSet<ModelRecord>(model.ExactClasses);
        if (model.IsOfItsOwnClass && !isNew) asked.Add(CodeTypes.OfThis(model.Method).Record!);
        if (handed.Any(h => h.Record is { } known && asked.Contains(known))) throw Refuse(AnotherMethod, instruction);
        _exact.UnionWith(asked);
    }

    /// <summary>The classes that a theorem has to speak about: those of the objects that the method is given.</summary>
    private ModelRecord[] ExactClasses(IEnumerable<ModelValue?> inputs)
    {
        if (_exact.Count == 0) return [];
        if (_exact.Overlaps(_mixed)) throw Refuse(AnotherMethod);
        ModelRecord[] given = ClassesIn(inputs.OfType<ModelValue>().Select(static i => i.Type));
        ModelRecord[] found = [.. given.Where(_exact.Contains).OrderBy(NameOf, StringComparer.Ordinal)];
        // The condition has nothing but the name.
        if (found.Any(f => given.Count(g => NameOf(g) == NameOf(f)) > 1)) throw Refuse("two classes with one name");
        return found;
    }

    /// <summary>A class as the code calls it.</summary>
    internal static string NameOf(ModelRecord record) => record.Definition is { } from ? CodeTypes.TextOf(from.Assembly.NameOf(from.Type), record.Arguments) : record.Name;

    /// <summary>The classes of the objects in values of some types, also of those that are in others.</summary>
    private static ModelRecord[] ClassesIn(IEnumerable<ModelType> types)
    {
        var found = new HashSet<ModelRecord>();
        foreach (ModelType type in types) Add(type);
        return [.. found];

        void Add(ModelType type)
        {
            if (type.Record is { IsObject: true, IsInterface: false } known) found.Add(known);
            if (type.Element is { } element) Add(element);
            else foreach (ModelField part in type.Parts) Add(part.Type);
        }
    }
}

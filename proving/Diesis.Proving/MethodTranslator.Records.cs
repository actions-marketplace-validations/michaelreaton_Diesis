// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>
/// The equality that the compiler writes for a record class: whether two references are to one object, whether both are of one type, and then field by field.
/// </summary>
internal sealed partial class MethodTranslator
{
    /// <summary>What stands for the type object of a class, by the name of the class. Only the equality of a record has them, and it only compares them.</summary>
    private readonly Dictionary<string, ModelValue> _typeObjects = [];

    /// <summary>The variables of the parameters.</summary>
    private ModelValue?[] _given = [];

    /// <summary>Whether the method asked if two references are to one object, and was followed for two.</summary>
    private bool _tookAsTwo;

    /// <summary>The answer to that question.</summary>
    private bool _isOne;

    /// <summary>Whether a method is <c>==</c>, or <c>Equals</c> for its own type, as the compiler writes it for a record class.</summary>
    private static bool IsEqualityOfRecord(CilMethod method)
        => method.IsMadeByCompiler && method.Name == (method.IsStatic ? "op_Equality" : "Equals") && !CodeTypes.IsStruct(method.Assembly, method.DeclaringType)
            && method.Parameters is [var a, { IsTested: false } b] && a.Type.SameAs(b.Type);

    /// <summary>
    /// Whether two references are to one object, asked in a method that gives a <c>bool</c> for two objects of one type, such as <c>Equals</c>. A model does not know that. The method is
    /// followed for two objects, and in the end it is shown that for one the same steps give <c>true</c>, which is what the method gives after a yes.
    /// </summary>
    private bool AsksForOneObject(ModelValue a, ModelValue b)
    {
        // Two numbers are compared as numbers.
        if (a.Type.IsBits && b.Type.IsBits) return false;
        if (_given is not [{ } one, { } other] || !IsOneType(one, other) || !_method.Signature.ReturnType.Is(PrimitiveTypeCode.Boolean)) return false;
        if (!(IsParameter(a, 0) && IsParameter(b, 1)) && !(IsParameter(a, 1) && IsParameter(b, 0))) return false;
        return _tookAsTwo = true;
    }

    private bool IsParameter(ModelValue value, int number)
        => _given[number] is { } given && (_parameters[number].IsPlace
            ? value.Place is { } place && place.Variable == _parameters.Count + _localTypes.Length + number && place.Path.AsSpan().SequenceEqual(PathToContent(given.Type).AsSpan())
            : given.Operation == ModelOperation.Variable && value == ContentOf(given));

    /// <summary>Whether two parameters have one type, apart from a <c>?</c>.</summary>
    private static bool IsOneType(ModelValue one, ModelValue other) => ContentOf(one.Type) == ContentOf(other.Type);

    /// <summary>The type of an object of which the real type is known, and the comparison of two such types.</summary>
    private bool? CallOfTypeObject(CilMethod callee, CilInstruction instruction, CodeState state)
    {
        if (!IsEqualityOfRecord(_method)) return null;
        if (callee is { Name: "get_EqualityContract", IsStatic: false, IsMadeByCompiler: true })
        {
            // A class may be derived from this one, and has a type of its own then. That of a sealed record is not virtual.
            if (instruction.Operation == ILOpCode.Callvirt && callee.IsOverridable) callee = Overriding(callee, instruction, state);
            if (!Exists(Pop(state, instruction), state, instruction)) throw Refuse("a reference that is null", instruction);
            string type = callee.TypeName;
            if (!_typeObjects.TryGetValue(type, out ModelValue? known)) _typeObjects.Add(type, known = _values.Variable(ModelType.Opaque, null));
            Push(state, known);
            return true;
        }
        if (callee is { TypeName: "System.Type", Name: "op_Equality", Assembly.Name: "System.Private.CoreLib" } && state.Stack.Count >= 2
            && _typeObjects.ContainsValue(state.Stack[^1]) && _typeObjects.ContainsValue(state.Stack[^2]))
        {
            Push(state, _values.FromBool(_values.Bool(Pop(state, instruction) == Pop(state, instruction))));
            return true;
        }
        return null;
    }

    /// <summary>A record class compared with <c>null</c>. The operator that the compiler writes gives the answer without a look at the fields.</summary>
    private bool? CallOfNullQuestion(CilMethod callee, CilInstruction instruction, CodeState state)
    {
        // With null on both sides nobody has made an object yet, so the operator can be what runs the static constructor.
        if (callee is not { IsStatic: true, IsMadeByCompiler: true, Name: "op_Equality" or "op_Inequality" } || CodeTypes.IsStruct(callee.Assembly, callee.DeclaringType) || MayRunStaticConstructor(callee)
            || state.Stack.Count < 2 || (state.Stack[^1] != _null && state.Stack[^2] != _null)) return null;
        // With a value on the left, the operator asks the Equals of the class, and what the compiler writes there asks that of the base class first. A person may have written any of them, with an answer of its own.
        CilMethod?[] asked = state.Stack[^2] == _null ? [] : [.. CilMethod.OfClassAndBases(callee).Select(static own => own.FirstOrDefault(IsEqualityOfRecordWithThis))];
        if (asked.Any(static own => own is null)) return null;
        bool areOne = !Exists(state.Stack[^2] == _null ? state.Stack[^1] : state.Stack[^2], state, instruction);
        // An object of a derived record has the Equals of that one, and a person may have written it.
        if (!areOne && asked is [{ IsOverridable: true } first, ..] && !Overriding(first, instruction, state).Equals(first)) throw Refuse(AnotherMethod, instruction);
        Pop(state, instruction);
        Pop(state, instruction);
        Push(state, _values.FromBool(_values.Bool(areOne == (callee.Name == "op_Equality"))));
        return true;

        static bool IsEqualityOfRecordWithThis(CilMethod method) => !method.IsStatic && IsEqualityOfRecord(method);
    }

    /// <summary>
    /// The model was made for two objects. One object that is given twice gets <c>true</c> from the code at once, which is looked at here for a method that no compiler wrote. So the model has to give
    /// <c>true</c> for it as well.
    /// </summary>
    private void RequireTrueOfOneObject(MethodModel model)
    {
        bool isRecord = IsEqualityOfRecord(_method);
        if (!model.IsTrueOfOne) throw Refuse(isRecord ? "a record that may not be equal to itself" : "a comparison of objects");
        if (isRecord) return;
        MethodModel ofOne = new MethodTranslator(_method, new ModelValues(), _models) { _isOne = true, _roundsMeet = _roundsMeet, _asksForNull = _asksForNull }.Run();
        if (!ofOne.IsTrueOfOne) throw Refuse("a comparison of objects");
    }

    /// <summary>Whether a method with two parameters of one type gives <c>true</c>, and nothing else, whenever it is given one value twice. It may do so without being found here.</summary>
    private bool IsTrueOfOne()
    {
        if (!_method.Signature.ReturnType.Is(PrimitiveTypeCode.Boolean) || _given is not [{ } one, { } other] || !IsOneType(one, other)) return false;
        return IsAlwaysTrue(_root, []);

        bool IsAlwaysTrue(StepPlace place, List<(ModelValue Question, bool Answer)> known)
        {
            switch (place.Step)
            {
                case ReturnStep { Result: { } result }:
                    return Decided(result, known, static (answer, _) => answer);
                case ChoiceStep choice:
                    return Decided(choice.Condition, known, (answer, all) => IsAlwaysTrue(answer ? choice.First : choice.Second, all));
                // Another such method, which was looked at in the same way.
                case CallStep { Method: { } method } call when call.Arguments is [var a, var b] && AreOne(a, b) && _models(method).IsTrueOfOne:
                    return IsAlwaysTrue(call.Rest, [.. known, (call.Result, true)]);
                case JoinStep join:
                    return IsAlwaysTrue(join.Rest, known);
                case GoStep go:
                    return IsAlwaysTrueWith(go, 0, known);
                default:
                    return false;
            }
        }

        // The steps after ways that meet, with the answers that this way brings along. Of other values nothing is known there.
        bool IsAlwaysTrueWith(GoStep go, int number, List<(ModelValue Question, bool Answer)> known)
        {
            if (number == go.Arguments.Count) return IsAlwaysTrue(go.Join.Joined, known);
            if (go.Join.Parameters[number] is not { } parameter || parameter.Type != ModelType.Bool) return IsAlwaysTrueWith(go, number + 1, known);
            return Decided(go.Arguments[number], known, (answer, all) => IsAlwaysTrueWith(go, number + 1, [.. all, (parameter, answer)]));
        }

        // What follows from the answer to a question. When it is not known, both answers are looked at.
        bool Decided(ModelValue question, List<(ModelValue Question, bool Answer)> known, Func<bool, List<(ModelValue Question, bool Answer)>, bool> follows)
        {
            if (Answer(question, known) is { } answer) return follows(answer, known);
            const int Most = 12;
            if (known.Count >= Most || Open(question, known) is not { } open) return false;
            return Decided(question, [.. known, (open, true)], follows) && Decided(question, [.. known, (open, false)], follows);
        }

        bool? Answer(ModelValue value, List<(ModelValue Question, bool Answer)> known)
        {
            switch (value.Operation)
            {
                case ModelOperation.True:
                    return true;
                case ModelOperation.False:
                    return false;
                case ModelOperation.BoolNot:
                    return !Answer(value.Arguments[0], known);
                case ModelOperation.BoolAnd or ModelOperation.BoolOr:
                    bool ends = value.Operation == ModelOperation.BoolOr;
                    bool? first = Answer(value.Arguments[0], known), second = Answer(value.Arguments[1], known);
                    return first == ends || second == ends ? ends : first is null || second is null ? null : !ends;
                case ModelOperation.Select:
                    return Answer(value.Arguments[0], known) is { } way ? Answer(value.Arguments[way ? 1 : 2], known) : null;
                // The one parameter is there, so the other one is.
                case ModelOperation.IsNone when (IsParameterItself(value.Arguments[0]) || IsContent(value.Arguments[0])) && !(one.Type.IsOptional && other.Type.IsOptional):
                    return false;
                case ModelOperation.Equal when AreSame(value.Arguments[0], value.Arguments[1]):
                // Of a decimal, which has no value that is not equal to itself. A double has one.
                case ModelOperation.Calculate when RealFunction.All[(int)value.Literal] == RealFunction.Of(ModelType.Decimal, "eq") && AreSame(value.Arguments[0], value.Arguments[1]):
                    return true;
                case ModelOperation.SignedLess or ModelOperation.UnsignedLess when AreSame(value.Arguments[0], value.Arguments[1]):
                    return false;
                default:
                    foreach ((ModelValue question, bool answer) in known)
                        if (AreSame(question, value)) return answer;
                    return null;
            }
        }

        // A question in this one that has no answer yet.
        ModelValue? Open(ModelValue value, List<(ModelValue Question, bool Answer)> known)
            => Answer(value, known) is not null ? null
                : value.Operation is ModelOperation.BoolNot or ModelOperation.BoolAnd or ModelOperation.BoolOr or ModelOperation.Select ? value.Arguments.Select(p => p.Type == ModelType.Bool ? Open(p, known) : null).FirstOrDefault(static p => p is not null)
                : value;

        bool IsParameterItself(ModelValue value) => value == one || value == other;

        bool IsContent(ModelValue value) => IsIn(one, value) || IsIn(other, value);

        bool IsIn(ModelValue whole, ModelValue value) => whole.Type.IsOptional && _values.Content(whole) is var content && (value == content || IsIn(content, value));

        // The same, for two parameters of which only one may be null: what is there is the same object.
        bool AreOne(ModelValue a, ModelValue b) => AreSame(ObjectIn(a), ObjectIn(b));

        ModelValue ObjectIn(ModelValue value) => ContentOf(value);

        // Whether two values are the same once both parameters are one object.
        bool AreSame(ModelValue a, ModelValue b)
            => a == b || (a.Type == b.Type && (IsParameterItself(a) || IsContent(a)) && (IsParameterItself(b) || IsContent(b)))
                || (a.Operation == b.Operation && a.Type == b.Type && a.Operation is not (ModelOperation.Variable or ModelOperation.Address) && a.Literal == b.Literal && a.Arguments.Count > 0
                    && a.Arguments.Count == b.Arguments.Count && a.Arguments.Zip(b.Arguments).All(p => AreSame(p.First, p.Second)));
    }
}

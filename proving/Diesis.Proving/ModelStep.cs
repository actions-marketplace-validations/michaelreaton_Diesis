// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Collections.Immutable;

namespace Diesis.Proving;

/// <summary>A place in a model where one step stands. The steps below it are in places of their own.</summary>
internal sealed class StepPlace(StepPlace? above)
{
    public StepPlace? Above { get; private set; } = above;

    /// <summary>For the first place of a round, the loop that it belongs to.</summary>
    public LoopStep? Loop { get; init; }

    /// <summary>The first place of the method, or of the round, that this place is in.</summary>
    public StepPlace Root
    {
        get
        {
            StepPlace place = this;
            while (place.Above is { } above) place = above;
            return place;
        }
    }

    public int Depth { get; private set; } = above is null ? 0 : above.Depth + 1;

    public ModelStep Step
    {
        get => field ?? throw new InvalidOperationException("A place in the model was left empty.");
        set
        {
            field = value;
            IsWritten = true;
        }
    }

    /// <summary>Whether the way that leads here has been followed to a step.</summary>
    public bool IsWritten { get; private set; }

    public StepPlace Below() => new(this);

    /// <summary>Puts this place under another one, with everything below it.</summary>
    public void MoveUnder(StepPlace above)
    {
        Above = above;
        var open = new Stack<StepPlace>([this]);
        while (open.TryPop(out StepPlace? place))
        {
            place.Depth = place.Above!.Depth + 1;
            foreach (StepPlace next in place.Step.Places) open.Push(next);
        }
    }

    /// <summary>The lowest place that has all of these below it, or is one of them.</summary>
    public static StepPlace Common(StepPlace a, StepPlace b)
    {
        while (a != b)
        {
            if (a.Depth >= b.Depth) a = a.Above ?? throw new InvalidOperationException("Two places of different models.");
            else b = b.Above!;
        }
        return a;
    }
}

/// <summary>What a method does next, once its values are known.</summary>
internal abstract class ModelStep
{
    /// <summary>The places of the steps that can follow.</summary>
    public virtual IEnumerable<StepPlace> Places => [];

    /// <summary>The values this step itself uses, in the order they are written.</summary>
    public virtual IEnumerable<ModelValue> Values => [];
}

/// <summary>The method ends with a result.</summary>
internal sealed class ReturnStep(ModelValue? result) : ModelStep
{
    /// <summary>What the method returns, and after it what it leaves in the places it was given. Null when there is nothing of either.</summary>
    public ModelValue? Result { get; } = result;

    /// <summary>What is in the places when the method ends. Once it is known which of them it writes, this is part of <see cref="Result"/>.</summary>
    public ModelValue?[]? Left { get; init; }

    public override IEnumerable<ModelValue> Values => Result is null ? [] : [Result];
}

/// <summary>The method ends with an exception.</summary>
internal sealed class ThrowStep(string exception, (CodeAssembly Assembly, System.Reflection.Metadata.TypeDefinitionHandle Type)? type = null) : ModelStep
{
    /// <summary>The full name of its type.</summary>
    public string Exception { get; } = exception;

    /// <summary>The defining assembly and type handle of the exception, when known.</summary>
    public (CodeAssembly Assembly, System.Reflection.Metadata.TypeDefinitionHandle Type)? Type { get; } = type;
}

internal sealed class ChoiceStep(ModelValue condition, StepPlace first, StepPlace second) : ModelStep
{
    public ModelValue Condition { get; } = condition;

    public StepPlace First { get; } = first;

    public StepPlace Second { get; } = second;

    public override IEnumerable<StepPlace> Places => [First, Second];

    public override IEnumerable<ModelValue> Values => [Condition];
}

/// <summary>Another method is called. If it throws, so does this one.</summary>
internal sealed class CallStep(CilMethod? method, ModelValue[] arguments, ModelValue result, StepPlace rest) : ModelStep
{
    /// <summary>Null when it is a calculation of <see cref="Function"/>.</summary>
    public CilMethod? Method { get; } = method;

    /// <summary>A calculation with <c>decimal</c>, which can throw as well.</summary>
    public RealFunction? Function { get; init; }

    public IReadOnlyList<ModelValue> Arguments { get; } = arguments;

    /// <summary>The variable that has the result in the steps that follow.</summary>
    public ModelValue Result { get; } = result;

    public StepPlace Rest { get; } = rest;

    public override IEnumerable<StepPlace> Places => [Rest];

    public override IEnumerable<ModelValue> Values => Arguments;
}

/// <summary>Several ways lead to the same steps, with different values.</summary>
internal sealed class JoinStep(StepPlace joined, StepPlace rest) : ModelStep
{
    /// <summary>The variables that differ from way to way.</summary>
    public List<ModelValue> Parameters { get; } = [];

    /// <summary>What all ways lead to.</summary>
    public StepPlace Joined { get; } = joined;

    /// <summary>Whether ways come out of rounds of loops below this step. The parameters are then all that <see cref="Joined"/> knows.</summary>
    public bool IsForRounds { get; init; }

    /// <summary>The ways. They end in a <see cref="GoStep"/> to this step.</summary>
    public StepPlace Rest { get; } = rest;

    public override IEnumerable<StepPlace> Places => [Joined, Rest];
}

/// <summary>Goes on at a <see cref="JoinStep"/>.</summary>
internal sealed class GoStep(JoinStep join, List<ModelValue> arguments) : ModelStep
{
    public JoinStep Join { get; } = join;

    public List<ModelValue> Arguments { get; } = arguments;

    public override IEnumerable<ModelValue> Values => Arguments;
}

/// <summary>Rounds that go on until one of them leaves. What comes after the loop is part of the round that leaves it, or stands in a <see cref="JoinStep"/> around the loop.</summary>
internal sealed class LoopStep : ModelStep
{
    public LoopStep(int first, StepPlace outside)
    {
        First = first;
        Outside = outside;
        Round = new StepPlace(null) { Loop = this };
    }

    /// <summary>The block of the code where each round begins.</summary>
    public int First { get; }

    /// <summary>The first place of the method, or of the round, that this loop is in.</summary>
    public StepPlace Outside { get; }

    /// <summary>What a round knows from outside, and which no round changes.</summary>
    public List<LoopVariable> Kept { get; } = [];

    /// <summary>What a round hands on to the next.</summary>
    public List<LoopVariable> State { get; } = [];

    /// <summary>The variables with a reference, which every round has to find as the first one did, and the place that each refers to. The path is empty but for the list of an enumerator.</summary>
    public List<(int Variable, ImmutableArray<int> Path, ModelValue Address)> References { get; } = [];

    /// <summary>For each variable in <see cref="Kept"/> that says which element of an array a reference is about, its value outside of the round.</summary>
    public Dictionary<ModelValue, ModelValue> Numbers { get; } = [];

    /// <summary>A round. It speaks only about its own variables, those of the two lists.</summary>
    public StepPlace Round { get; }

    public override IEnumerable<ModelValue> Values => [.. Kept.ConvertAll(static v => v.Value), .. State.ConvertAll(static v => v.Value)];
}

/// <param name="Variable">What stands for it in a round.</param>
/// <param name="Value">What it is before the first round, as the place of the loop has it.</param>
/// <param name="Number">Which variable of the code it is.</param>
/// <param name="Path">For a value with parts, which part.</param>
internal sealed record LoopVariable(ModelValue Variable, ModelValue Value, int Number, ImmutableArray<int> Path);

/// <summary>Begins the next round of a loop that this place is in.</summary>
internal sealed class NextStep(LoopStep loop, List<ModelValue> arguments) : ModelStep
{
    public LoopStep Loop { get; } = loop;

    /// <summary>The values of <see cref="LoopStep.State"/>.</summary>
    public List<ModelValue> Arguments { get; } = arguments;

    public override IEnumerable<ModelValue> Values => Arguments;
}

/// <summary>Goes on at a block of the code. No finished model has one.</summary>
internal sealed class JumpStep(int target, CodeState state) : ModelStep
{
    public int Target { get; } = target;

    public CodeState State { get; } = state;
}

/// <summary>What the variables and the evaluation stack hold at one point of the code.</summary>
internal sealed class CodeState(
    ModelValue?[] arguments, ModelValue?[] locals, ModelValue?[] places, List<ModelValue> stack,
    List<bool>? stackHasEffect = null, bool[]? localHasEffect = null,
    Dictionary<ModelValue, ModelValue?[]>? formatArrays = null, Dictionary<int, bool>? messageHandlers = null)
{
    /// <summary>Null where a value is not used any more.</summary>
    public ModelValue?[] Arguments { get; } = arguments;

    public ModelValue?[] Locals { get; } = locals;

    /// <summary>For each argument that is a reference to a place, what is there.</summary>
    public ModelValue?[] Places { get; } = places;

    public List<ModelValue> Stack { get; } = stack;

    /// <summary>Whether evaluating each value currently on <see cref="Stack"/> may throw, write to state, or fail to end.</summary>
    public List<bool> StackHasEffect { get; } = stackHasEffect ?? [.. new bool[stack.Count]];

    /// <summary>Whether the value in each local came from an effect since the last branch.</summary>
    public bool[] LocalHasEffect { get; } = localHasEffect ?? new bool[locals.Length];

    /// <summary>Non-escaping <c>object[]</c> arrays created on throw-only paths for <c>string.Format</c> or <c>FormattableString</c>.</summary>
    public Dictionary<ModelValue, ModelValue?[]>? FormatArrays { get; set; } = formatArrays;

    /// <summary>Live <c>DefaultInterpolatedStringHandler</c> locals on throw-only paths, mapped to whether the provider is <c>CultureInfo.InvariantCulture</c>.</summary>
    public Dictionary<int, bool>? MessageHandlers { get; set; } = messageHandlers;

    public void ClearStack()
    {
        Stack.Clear();
        StackHasEffect.Clear();
    }

    public void ClearLocalEffects() => Array.Clear(LocalHasEffect);

    /// <summary>A variable by its number: the arguments first, then the locals, then the places.</summary>
    public ref ModelValue? Variable(int number)
    {
        if (number < Arguments.Length) return ref Arguments[number];
        number -= Arguments.Length;
        if (number < Locals.Length) return ref Locals[number];
        return ref Places[number - Locals.Length];
    }

    public int VariableCount => Arguments.Length + Locals.Length + Places.Length;

    public CodeState Copy() => new(
        [.. Arguments], [.. Locals], [.. Places], [.. Stack], [.. StackHasEffect], [.. LocalHasEffect],
        FormatArrays is null ? null : FormatArrays.ToDictionary(static kv => kv.Key, static kv => (ModelValue?[])[.. kv.Value]),
        MessageHandlers is null ? null : new Dictionary<int, bool>(MessageHandlers));
}

// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;

namespace Diesis.Proving;

/// <summary>
/// A loop that goes through an array from one element on and builds something up: <c>for (int i = k; i &lt; a.Length; i++) s = f(s, a[i]);</c>. Such a loop is a fold, and about folds there are
/// general proofs. What is written here is a theorem that says which one it is. Lean checks it like every other.
/// </summary>
internal static class ArrayWalk
{
    /// <summary>The theorem for the only loop of a method, or null when the loop is of another kind.</summary>
    /// <param name="model">The model of the method.</param>
    /// <param name="name">The name of the theorem.</param>
    public static string? Theorem(MethodModel model, string name)
    {
        LoopStep[] loops = [.. LoopsUnder(model.Root)];
        if (loops is not [{ State.Count: > 1 } loop] || LoopsUnder(loop.Round).Any()) return null;
        ModelValue index = loop.State[0].Variable;
        if (index.Type != ModelType.Bits32 || Ends(loop.Round) is not var (next, last)) return null;
        ModelValue[] onward = [.. next.Arguments];
        if (onward[0] is not { Operation: ModelOperation.Add } step || step.Arguments[0] != index || !step.Arguments[1].IsLiteral || step.Arguments[1].Literal != 1) return null;
        ModelValue[] elements = [.. onward.Skip(1).SelectMany(ValuesOf).Where(v => v.Operation == ModelOperation.Element && v.Arguments[1] == index).Distinct()];
        if (elements is not [{ Arguments: [{ Operation: ModelOperation.Variable } array, ..] } element] || !loop.Kept.Any(k => k.Variable == array)) return null;

        // The steps of the fold in values of their own: the state without the index, and the element.
        var values = new ModelValues();
        ModelType state = ModelType.TupleOf([.. loop.State.Skip(1).Select(static s => s.Variable.Type)]);
        var known = new Dictionary<ModelValue, ModelValue>();
        ModelValue[] kept = [.. loop.Kept.Select(k => known[k.Variable] = values.Variable(k.Variable.Type, k.Variable.Name))];
        ModelValue s = values.Variable(state, "s"), x = values.Variable(element.Type, "x");
        for (int i = 1; i < loop.State.Count; i++) known[loop.State[i].Variable] = loop.State.Count == 2 ? s : values.Part(s, i - 1);
        ModelValue result = values.Copy(last, known);
        known[element] = x;
        ModelValue[] made = [.. onward.Skip(1).Select(v => values.Copy(v, known))];
        // Nothing but the element may say where the loop is.
        if (ValuesOf(result).Concat(made.SelectMany(ValuesOf)).Any(v => v.Operation == ModelOperation.Variable && v != s && v != x && !kept.Contains(v))) return null;

        var used = new HashSet<string> { "s", "x", "k", "start", "small", "within" };
        LeanBinder[] binders = [.. kept.Select(k => new LeanBinder(LeanNames.Fresh(k.Name ?? "x", k.Name is null, used), LeanSyntax.TypeOf(k.Type)))];
        (ModelValue, LeanBinder)[] around = [.. kept.Zip(binders)];
        string fold = ModelWriter.Function(around, [s, x], values.Tuple(made)!).Write(8), end = ModelWriter.Function(around, [s], result).Write(6);
        string a = binders[Array.IndexOf(kept, known[array])].Name, round = LeanNames.Of(model.Method) + ".loop1";
        string whole = LeanSyntax.TypeOfAll([.. loop.State.Select(static v => LeanSyntax.TypeOf(v.Variable.Type))]).Write();
        string call = string.Concat(binders.Select(static n => " " + n.Name)) + string.Concat(Enumerable.Range(0, loop.State.Count).Select(i => " s" + string.Concat(Enumerable.Repeat(".2", i)) + (i == loop.State.Count - 1 ? "" : ".1")));
        return $"""
            /-- What the loop in `{model.Method.TypeName}.{model.Method.Name}` does with each element. -/
            theorem {name}{string.Concat(binders.Select(static n => $" ({n.Name} : {n.Type.Write()})"))} (small : {a}.size < 2147483648) (k : Nat) (within : k ≤ {a}.size)
                (start : {LeanSyntax.TypeOf(state).Write()}) :
                loop (fun (s : {whole}) => {round}{call}) (BitVec.ofNat 32 k, start) = .value
                  (({end})
                    (({a}.toList.drop k).foldl ({fold}) start)) :=
              loop_over_rest {a} small ({ModelWriter.Function([], [], values.Zero(element.Type)).Write()})
                ({fold})
                ({end}) k within start (by round_of_fold {round}) (by round_of_fold {round})


            """.ReplaceLineEndings("\n");
    }

    /// <summary>What a round goes on with, and what it leaves the loop with, when there is one way for each and nothing is called on it.</summary>
    private static (NextStep Next, ModelValue Last)? Ends(StepPlace round)
    {
        NextStep? next = null;
        ModelValue? last = null;
        var open = new Stack<StepPlace>([round]);
        while (open.TryPop(out StepPlace? place))
        {
            switch (place.Step)
            {
                case ChoiceStep choice:
                    open.Push(choice.First);
                    open.Push(choice.Second);
                    break;
                case NextStep onward when next is null:
                    next = onward;
                    break;
                case ReturnStep { Result: { } result } when last is null:
                    last = result;
                    break;
                case ThrowStep:
                    break;
                default:
                    return null;
            }
        }
        return next is null || last is null ? null : (next, last);
    }

    private static IEnumerable<LoopStep> LoopsUnder(StepPlace root)
    {
        var open = new Stack<StepPlace>([root]);
        while (open.TryPop(out StepPlace? place))
        {
            if (place.Step is LoopStep loop) yield return loop;
            foreach (StepPlace next in place.Step.Places) open.Push(next);
        }
    }

    private static HashSet<ModelValue> ValuesOf(ModelValue value)
    {
        var found = new HashSet<ModelValue>();
        var open = new Stack<ModelValue>([value]);
        while (open.TryPop(out ModelValue? next))
            if (found.Add(next))
                foreach (ModelValue argument in next.Arguments) open.Push(argument);
        return found;
    }
}

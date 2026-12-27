// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Globalization;
using System.Linq;

namespace Diesis.Proving;

/// <summary>What one part of an old test asks, as a condition that has to be true for every value.</summary>
/// <param name="Model">The condition, as if the test were a method that returns it. The inputs are the numbers that the test counts through or draws.</param>
/// <param name="Definition">The same in Lean. No model has it: it is written out in the statement.</param>
/// <param name="Types">The types of the inputs in the code.</param>
/// <param name="Limits">What the test keeps its numbers to, as comparisons with <c>&amp;&amp;</c> between them.</param>
/// <param name="Beyond">What the test does that the condition does not have, for the person who compares the two.</param>
/// <param name="IsLoose">Whether an input is something that the rounds of the test build up. The condition speaks about more than the test can reach then.</param>
/// <param name="Steps">For a test that builds something up round by round, what a round does with it. <paramref name="Model"/> says then what there is before the first one.</param>
internal sealed record OldTestClaim(MethodModel Model, LeanDefinition Definition, IReadOnlyList<CilType> Types, string Limits, IReadOnlyList<string> Beyond, bool IsLoose, OldTestSteps? Steps = null);

/// <summary>A round of a test that does something with an object, or with other things that it keeps, and then asks.</summary>
/// <param name="Round">What a round makes of what there is and of what it draws. It throws when the test fails.</param>
/// <param name="Definition">The same in Lean.</param>
/// <param name="Drawn">The type in the code of each number that a round draws.</param>
/// <param name="Rules">What a round asks about what it leaves, as models that give a <c>bool</c>.</param>
/// <param name="Values">What made the values of the round.</param>
internal sealed record OldTestSteps(MethodModel Round, LeanDefinition Definition, IReadOnlyList<CilType> Drawn, IReadOnlyList<MethodModel> Rules, ModelValues Values);

/// <summary>
/// Finds the claims in an old test: for each loop with a question in it, what one round asks, and what the test asks outside of loops. A number that the test counts up becomes a number
/// for which the claim is made, and so does one that it draws by chance.
/// </summary>
internal sealed class OldTest
{
    /// <summary>A test with more ways through it than this is not turned into one statement.</summary>
    private const int MostPlaces = 2_000;

    private readonly CilMethod _test;
    private readonly TestCode _code;
    private readonly ModelValues _values;
    private readonly Func<CilMethod, MethodModel> _models;

    private OldTest(CilMethod test, TestCode code, Func<CilMethod, MethodModel> models)
    {
        _test = test;
        _code = code;
        _values = code.Values;
        _models = models;
    }

    /// <exception cref="NotModeledException">The test does something that cannot be read as a claim, and what.</exception>
    public static IReadOnlyList<OldTestClaim> Read(CilMethod test, Func<CilMethod, MethodModel> models)
    {
        var old = new OldTest(test, MethodTranslator.ReadTest(test, models), models);
        var claims = new List<OldTestClaim>();
        foreach (LoopStep[] path in old.Paths([]))
        {
            if (!Asks(path.Length == 0 ? old._code.Root : path[^1].Round) || new Reader(old, path).Run() is not { } claim) continue;
            claims.Add(claim.IsLoose ? new Reader(old, path).RunSteps() : claim);
        }
        return claims;
    }

    /// <summary>The place outside of all loops, and each loop by the loops around it.</summary>
    private IEnumerable<LoopStep[]> Paths(LoopStep[] around)
    {
        yield return around;
        foreach (LoopStep loop in Under(around.Length == 0 ? _code.Root : around[^1].Round).Select(static p => p.Step).OfType<LoopStep>())
            foreach (LoopStep[] path in Paths([.. around, loop])) yield return path;
    }

    private static bool Asks(StepPlace root) => Under(root).Any(static p => p.Step is ThrowStep { Exception: TestCode.Fails });

    /// <summary>A place and all below it, without the rounds of loops.</summary>
    private static IEnumerable<StepPlace> Under(StepPlace root)
    {
        var open = new Stack<StepPlace>([root]);
        while (open.TryPop(out StepPlace? place))
        {
            yield return place;
            foreach (StepPlace next in place.Step.Places.Reverse()) open.Push(next);
        }
    }

    /// <summary>The steps that can come after a place, with those after joined ways and in loops.</summary>
    private static HashSet<ModelStep> After(StepPlace place)
    {
        var seen = new HashSet<ModelStep>();
        var open = new Stack<StepPlace>([place]);
        while (open.TryPop(out StepPlace? next))
        {
            if (!seen.Add(next.Step)) continue;
            switch (next.Step)
            {
                case JoinStep join: open.Push(join.Rest); break;
                case GoStep go: open.Push(go.Join.Joined); break;
                case LoopStep loop: open.Push(loop.Round); break;
                default:
                    foreach (StepPlace below in next.Step.Places) open.Push(below);
                    break;
            }
        }
        return seen;
    }

    /// <summary>Follows the test to one loop and through one round of it.</summary>
    private sealed class Reader(OldTest old, LoopStep[] path)
    {
        private readonly ModelValues _values = old._values;
        private readonly List<ModelValue> _inputs = [];
        private readonly List<CilType> _types = [];
        private readonly HashSet<ModelValue> _loose = [];
        private readonly HashSet<string> _beyond = [];
        private int _places;

        public OldTestClaim? Run()
        {
            foreach ((ModelValue parameter, CilType type) in old._code.Open) AddInput(parameter, type);
            StepPlace root = Copy(old._code.Root, 0, [], null);
            if (IsYes(root)) return null;

            var limits = new List<(ModelValue Condition, bool Holds)>();
            while (root.Step is ChoiceStep choice && (IsYes(choice.First) || IsYes(choice.Second)))
            {
                bool holds = IsYes(choice.Second);
                // Where the test fails for every value that is left, the comparison is what it asks and no limit.
                if (!Split(choice.Condition, holds).All(l => IsLimit(l.Condition)) || !Under(holds ? choice.First : choice.Second).Any(IsYes)) break;
                limits.AddRange(Split(choice.Condition, holds));
                root = Alone(holds ? choice.First : choice.Second);
            }
            HashSet<ModelValue> used = VariablesIn(root);
            foreach (ModelValue unknown in used.Where(v => !_inputs.Contains(v) && !_results.Contains(v)))
                throw new NotModeledException(unknown.Type.CanBeNull ? "a test with an object that may be null" : "a test with a value that nothing gives", old._test.Display);
            // A limit of a number that nothing else speaks about says nothing.
            limits.RemoveAll(l => !VariablesOf(l.Condition).Any(used.Contains));
            foreach ((ModelValue condition, _) in limits) used.UnionWith(VariablesOf(condition));
            int[] kept = [.. Enumerable.Range(0, _inputs.Count).Where(i => used.Contains(_inputs[i]))];
            ModelValue[] inputs = [.. kept.Select(i => _inputs[i])];
            var model = new MethodModel(old._test, inputs, ModelType.Bool, root, inputs, [], false, false, [], MethodTranslator.InterfacesIn(inputs))
            {
                IsOfTest = true,
                NeedsBigIntegerLimit = MethodTranslator.NeedsBigIntegerLimitIn(root, old._models),
            };
            LeanDefinition definition = ModelWriter.Write(model)[0];
            // An input that only a limit has is one that the condition does not use, and its name has a mark that a statement does not need.
            Dictionary<ModelValue, string> names = inputs.Select((v, i) => (v, Name: definition.Parameters[i].Name)).ToDictionary();
            Dictionary<ModelValue, CilType> types = kept.ToDictionary(i => _inputs[i], i => _types[i]);
            return new OldTestClaim(model, definition, [.. kept.Select(i => _types[i])], string.Join(" && ", limits.Select(l => TextOf(l.Condition, l.Holds, names, types))), [.. _beyond], inputs.Any(_loose.Contains));
        }

        private readonly HashSet<ModelValue> _results = [];

        // ---- a test that builds something up ----------------------------------------------

        /// <summary>One thing that rounds hand on: a variable of the test, whole.</summary>
        /// <param name="Of">The number of the variable.</param>
        /// <param name="Type">Its type.</param>
        /// <param name="Leaves">Its parts that the loop has as variables, with the values before the first round and how they are found in it.</param>
        private sealed record Kept(int Of, ModelType Type, List<LoopVariable> Leaves);

        private List<Kept>? _kept;
        private ModelValue? _state;
        private LoopStep? _loop;

        /// <summary>What a round does with what there is, as a step after any number of others.</summary>
        public OldTestClaim RunSteps()
        {
            LoopStep loop = _loop = path[^1];
            HashSet<ModelValue> needed = Needed(loop);
            _kept = [];
            foreach (LoopVariable variable in loop.State.Concat(loop.Kept))
            {
                if (old._code.Same.ContainsKey(variable.Variable)) continue;
                bool isState = loop.State.Contains(variable);
                ModelType whole = variable.Path.IsEmpty ? variable.Variable.Type : CodeTypes.Of(old._code.Types[variable.Number]);
                if (_kept.FirstOrDefault(k => k.Of == variable.Number) is { } known) known.Leaves.Add(variable);
                else if (isState && (needed.Contains(variable.Variable) || !variable.Path.IsEmpty)) _kept.Add(new Kept(variable.Number, whole, [variable]));
            }
            // A part that no round changes belongs to the whole.
            foreach (LoopVariable variable in loop.Kept.Concat(loop.State))
                if (!variable.Path.IsEmpty && _kept.FirstOrDefault(k => k.Of == variable.Number) is { } known && !known.Leaves.Contains(variable)) known.Leaves.Add(variable);
            if (_kept.Count == 0) throw new NotModeledException("a test that builds up something that has no model", old._test.Display);

            ModelType type = ModelType.TupleOf([.. _kept.Select(static k => k.Type)]);
            string? name = _kept.Count == 1 ? old._code.Names.GetValueOrDefault(_kept[0].Of) : null;
            _state = _values.Variable(type, name ?? "s");
            foreach ((ModelValue parameter, CilType open) in old._code.Open) AddInput(parameter, open);

            var before = new Dictionary<ModelValue, ModelValue>();
            StepPlace start = Copy(old._code.Root, 0, before, null);
            var limits = new List<(ModelValue Condition, bool Holds)>();
            while (start.Step is ChoiceStep choice && (IsYes(choice.First) || IsYes(choice.Second)))
            {
                bool holds = IsYes(choice.Second);
                if (!Split(choice.Condition, holds).All(l => IsLimit(l.Condition))) break;
                limits.AddRange(Split(choice.Condition, holds));
                start = Alone(holds ? choice.First : choice.Second);
            }
            if (Under(start).Any(IsYes)) throw new NotModeledException("a test with ways around its rounds", old._test.Display);
            HashSet<ModelValue> used = VariablesIn(start);

            StepPlace round = Copy(loop.Round, path.Length, before, null);
            HashSet<ModelValue> usedInRound = VariablesIn(round);
            // What a round draws comes new each time. All else was there before.
            int[] drawn = [.. Enumerable.Range(0, _inputs.Count).Where(i => usedInRound.Contains(_inputs[i]) && IsDrawnIn(loop.Round, _inputs[i]))];
            if (Enumerable.Range(0, _inputs.Count).Any(i => usedInRound.Contains(_inputs[i]) && !drawn.Contains(i))) throw new NotModeledException("a round that needs a number from before the first one", old._test.Display);
            ModelType drawnType = ModelType.TupleOf([.. drawn.Select(i => _inputs[i].Type)]);
            ModelValue draw = _values.Variable(drawnType, drawn.Length == 1 ? _inputs[drawn[0]].Name ?? "x" : "x");
            var parts = drawn.Select((i, k) => (_inputs[i], Value: drawn.Length == 1 ? draw : _values.Part(draw, k))).ToDictionary();
            round = Put(round, parts, null);
            foreach (ModelValue unknown in used.Union(VariablesIn(round)).Where(v => v != _state && v != draw && !_inputs.Contains(v) && !_results.Contains(v)))
                throw new NotModeledException(unknown.Type.CanBeNull ? "a test with an object that may be null" : "a test with a value that nothing gives", old._test.Display);

            limits.RemoveAll(l => !VariablesOf(l.Condition).Any(used.Contains));
            foreach ((ModelValue condition, _) in limits) used.UnionWith(VariablesOf(condition));
            int[] given = [.. Enumerable.Range(0, _inputs.Count).Where(i => used.Contains(_inputs[i]))];
            ModelValue[] inputs = [.. given.Select(i => _inputs[i])];
            var first = new MethodModel(old._test, inputs, type, start, inputs, [], false, false, [], MethodTranslator.InterfacesIn(inputs))
            {
                IsOfTest = true,
                NeedsBigIntegerLimit = MethodTranslator.NeedsBigIntegerLimitIn(start, old._models),
            };
            LeanDefinition text = ModelWriter.Write(first)[0];
            Dictionary<ModelValue, string> names = inputs.Select((v, i) => (v, Name: text.Parameters[i].Name)).ToDictionary();
            Dictionary<ModelValue, CilType> types = given.ToDictionary(i => _inputs[i], i => _types[i]);
            var step = new MethodModel(old._test, [_state, draw], type, round, [_state, draw], [], false, false, [], MethodTranslator.InterfacesIn([_state, draw]))
            {
                IsOfTest = true,
                NeedsBigIntegerLimit = MethodTranslator.NeedsBigIntegerLimitIn(round, old._models),
            };
            return new OldTestClaim(first, text, [.. given.Select(i => _types[i])], string.Join(" && ", limits.Select(l => TextOf(l.Condition, l.Holds, names, types))), [.. _beyond], true,
                new OldTestSteps(step, ModelWriter.Write(step)[0], [.. drawn.Select(i => _types[i])], RulesIn(round), _values));
        }

        /// <summary>Whether a number is drawn in a round, and not before it.</summary>
        private bool IsDrawnIn(StepPlace round, ModelValue number) => old._code.DrawnIn.TryGetValue(number, out StepPlace? root) && root == round;

        /// <summary>
        /// The variables of a loop on which it depends what a round does. A number that is only counted up until the test has done enough is none of them: the claim is about any number of
        /// rounds.
        /// </summary>
        private static HashSet<ModelValue> Needed(LoopStep loop)
        {
            var needed = new HashSet<ModelValue>();
            var next = new List<NextStep>();
            var open = new Stack<StepPlace>([loop.Round]);
            var seen = new HashSet<ModelStep>();
            while (open.TryPop(out StepPlace? place))
            {
                if (!seen.Add(place.Step)) continue;
                if (place.Step is NextStep end && end.Loop == loop)
                {
                    next.Add(end);
                    continue;
                }
                if (place.Step is ChoiceStep choice && (LeavesFor(loop, choice.First, choice.Second) || LeavesFor(loop, choice.Second, choice.First)) && VariablesOf(choice.Condition).All(v => loop.State.Any(s => s.Variable == v) || loop.Kept.Any(k => k.Variable == v)))
                {
                    open.Push(LeavesFor(loop, choice.First, choice.Second) ? choice.Second : choice.First);
                    continue;
                }
                foreach (ModelValue value in place.Step.Values) needed.UnionWith(VariablesOf(value));
                foreach (StepPlace below in place.Step is GoStep go ? [go.Join.Joined] : place.Step is LoopStep inner ? [inner.Round] : place.Step.Places) open.Push(below);
            }
            for (bool changed = true; changed;)
            {
                changed = false;
                for (int i = 0; i < loop.State.Count; i++)
                    if (needed.Contains(loop.State[i].Variable))
                        foreach (NextStep end in next)
                            foreach (ModelValue from in VariablesOf(end.Arguments[i])) changed |= needed.Add(from);
            }
            return needed;
        }

        /// <summary>Whether one of two ways leaves a loop while the other one can go on.</summary>
        private static bool LeavesFor(LoopStep loop, StepPlace side, StepPlace other)
        {
            HashSet<ModelStep> after = After(side);
            return !after.Any(IsNext) && After(other).Any(IsNext) && after.Any(static s => s is ReturnStep or NextStep);

            bool IsNext(ModelStep step) => step is NextStep next && next.Loop == loop;
        }

        /// <summary>What there is, made of what its parts are.</summary>
        private ModelValue Whole(Func<LoopVariable, ModelValue> part)
            => _values.Tuple([.. _kept!.Select(k => k.Leaves is [{ Path.IsEmpty: true } only] ? part(only) : Build(k, k.Type, []))])!;

        private ModelValue Build(Kept kept, ModelType type, ImmutableArray<int> path, Func<LoopVariable, ModelValue>? part = null)
        {
            if (kept.Leaves.FirstOrDefault(l => l.Path.AsSpan().SequenceEqual(path.AsSpan())) is { } leaf) return (part ?? _part!)(leaf);
            return type.HasParts ? _values.Whole(type, [.. type.Parts.Select((p, i) => Build(kept, p.Type, path.Add(i), part))]) : throw new NotModeledException("a test with an object of which only a part is known", old._test.Display);
        }

        private Func<LoopVariable, ModelValue>? _part;

        /// <summary>The conditions that a round asks, as far as they speak only about what the next round finds.</summary>
        private List<MethodModel> RulesIn(StepPlace round)
        {
            var rules = new List<MethodModel>();
            var found = new HashSet<string>();
            Walk(round, [], []);
            return rules;

            void Walk(StepPlace place, List<ModelValue> asked, List<CallStep> calls)
            {
                switch (place.Step)
                {
                    case ReturnStep { Result: { } result }:
                        var there = new Dictionary<ModelValue, ModelValue> { [result] = _state! };
                        Leaves(result, _state!, there);
                        foreach (ModelValue condition in asked)
                            if (RuleOf(Now(condition, there), calls, there) is { } rule && found.Add(ModelWriter.Write(rule)[0].Body.Write())) rules.Add(rule);
                        break;
                    case CallStep call:
                        Walk(call.Rest, asked, [.. calls, call]);
                        break;
                    case ChoiceStep choice when choice.Second.Step is ThrowStep { Exception: TestCode.Fails }:
                        Walk(choice.First, [.. asked, choice.Condition], calls);
                        break;
                    case ChoiceStep choice when choice.First.Step is ThrowStep { Exception: TestCode.Fails }:
                        Walk(choice.Second, [.. asked, _values.Not(choice.Condition)], calls);
                        break;
                    default:
                        foreach (StepPlace next in place.Step.Places) Walk(next, asked, calls);
                        break;
                }
            }

            // The condition with the calls that it needs, when all of them are about what the round leaves.
            MethodModel? RuleOf(ModelValue condition, List<CallStep> calls, Dictionary<ModelValue, ModelValue> there)
            {
                var needed = VariablesOf(condition);
                var kept = new Stack<CallStep>();
                foreach (CallStep call in calls.AsEnumerable().Reverse())
                {
                    if (!needed.Remove(call.Result)) continue;
                    kept.Push(call);
                    foreach (ModelValue argument in call.Arguments) needed.UnionWith(VariablesOf(Now(argument, there)));
                }
                if (!needed.SetEquals([_state!])) return null;
                StepPlace root = new(null), last = root;
                foreach (CallStep call in kept)
                {
                    StepPlace rest = last.Below();
                    last.Step = new CallStep(call.Method, [.. call.Arguments.Select(a => Now(a, there))], call.Result, rest) { Function = call.Function };
                    last = rest;
                }
                last.Step = new ReturnStep(condition);
                return new MethodModel(old._test, [_state!], ModelType.Bool, root, [_state!], [], false, false, [], MethodTranslator.InterfacesIn([_state!]))
                {
                    IsOfTest = true,
                    NeedsBigIntegerLimit = MethodTranslator.NeedsBigIntegerLimitIn(root, old._models),
                };
            }

            void Leaves(ModelValue value, ModelValue at, Dictionary<ModelValue, ModelValue> there)
            {
                if (!value.IsLiteral && value != _values.True && value != _values.False) there.TryAdd(value, at);
                for (int i = 0; i < value.Type.Parts.Count; i++) Leaves(_values.Part(value, i), _values.Part(at, i), there);
            }
        }

        /// <summary>A copy of steps with other values.</summary>
        private StepPlace Put(StepPlace place, Dictionary<ModelValue, ModelValue> values, StepPlace? above)
        {
            var copy = new StepPlace(above);
            copy.Step = place.Step switch
            {
                ReturnStep { Result: { } result } => new ReturnStep(Now(result, values)),
                ChoiceStep choice => new ChoiceStep(Now(choice.Condition, values), Put(choice.First, values, copy), Put(choice.Second, values, copy)),
                CallStep call => new CallStep(call.Method, [.. call.Arguments.Select(a => Now(a, values))], call.Result, Put(call.Rest, values, copy)) { Function = call.Function },
                var end => end,
            };
            return copy;
        }

        private void AddInput(ModelValue variable, CilType type)
        {
            _inputs.Add(variable);
            _types.Add(type);
        }

        // ---- steps ------------------------------------------------------------------------

        private bool IsYes(StepPlace place) => place.Step is ReturnStep { Result: { } result } && result == _values.True;

        private StepPlace Yes(StepPlace? above) => new(above) { Step = new ReturnStep(_values.True) };

        /// <summary>A place with what is below it as the first one of a method.</summary>
        private static StepPlace Alone(StepPlace place)
        {
            var first = new StepPlace(null) { Step = place.Step };
            foreach (StepPlace next in place.Step.Places) next.MoveUnder(first);
            return first;
        }

        /// <param name="place">A place of the test.</param>
        /// <param name="depth">How many loops of the path are around it.</param>
        /// <param name="known">What the variables of the test are.</param>
        /// <param name="above">Where the copy goes.</param>
        private StepPlace Copy(StepPlace place, int depth, Dictionary<ModelValue, ModelValue> known, StepPlace? above)
        {
            if (++_places > MostPlaces) throw new NotModeledException("a test with so many ways through it", old._test.Display);
            bool isHere = depth == path.Length;
            var copy = new StepPlace(above);
            if (_state is not null && isHere)
            {
                // A round that the test would not begin, or for which nothing can be drawn, leaves everything as it is.
                if (place.Step is ThrowStep { Exception: TestCode.NeverDrawn } or ReturnStep || (place.Step is NextStep other && other.Loop != _loop)) return new StepPlace(above) { Step = new ReturnStep(_state) };
                if (place.Step is NextStep next)
                {
                    _part = v => _loop!.State.IndexOf(v) is >= 0 and var number ? Now(next.Arguments[number], known) : Now(v.Variable, known);
                    copy.Step = new ReturnStep(Whole(_part));
                    return copy;
                }
                if (place.Step is ThrowStep failed)
                {
                    copy.Step = failed;
                    return copy;
                }
                if (place.Step is LoopStep) throw new NotModeledException("a test with a loop in a round that builds something up", old._test.Display);
            }
            switch (place.Step)
            {
                case ThrowStep { Exception: TestCode.NeverDrawn }:
                    return Yes(above);
                case ThrowStep fail:
                    // What comes before the loop has a claim of its own.
                    copy.Step = !isHere ? new ReturnStep(_values.True) : fail.Exception == TestCode.Fails ? new ReturnStep(_values.False) : new ThrowStep(fail.Exception);
                    return copy;
                case ReturnStep or NextStep:
                    return Yes(above);

                case ChoiceStep choice:
                {
                    ModelValue condition = Now(choice.Condition, known);
                    if (condition == _values.True) return Copy(choice.First, depth, known, above);
                    if (condition == _values.False) return Copy(choice.Second, depth, known, above);
                    StepPlace first = IsOutside(choice.First, choice.Second) ? Yes(copy) : Copy(choice.First, depth, known, copy);
                    StepPlace second = IsOutside(choice.Second, choice.First) ? Yes(copy) : Copy(choice.Second, depth, known, copy);
                    if (_state is not null && isHere && LeavesFor(_loop!, choice.First, choice.Second) && VariablesOf(condition).All(IsCounted)) return Copy(choice.Second, depth, known, above);
                    if (_state is not null && isHere && LeavesFor(_loop!, choice.Second, choice.First) && VariablesOf(condition).All(IsCounted)) return Copy(choice.First, depth, known, above);
                    copy.Step = IsYes(first) && IsYes(second) ? new ReturnStep(_values.True)
                        : condition.Operation == ModelOperation.BoolNot ? new ChoiceStep(condition.Arguments[0], second, first) : new ChoiceStep(condition, first, second);
                    return copy;
                }
                case CallStep call:
                {
                    ModelValue result = _values.Variable(call.Result.Type, null);
                    _results.Add(result);
                    known[call.Result] = result;
                    copy.Step = new CallStep(call.Method, [.. call.Arguments.Select(a => Now(a, known))], result, Copy(call.Rest, depth, known, copy)) { Function = call.Function };
                    return copy;
                }
                case JoinStep join:
                    return Copy(join.Rest, depth, known, above);
                case GoStep go:
                {
                    var there = new Dictionary<ModelValue, ModelValue>(known);
                    for (int i = 0; i < go.Arguments.Count; i++) there[go.Join.Parameters[i]] = Now(go.Arguments[i], known);
                    return Copy(go.Join.Joined, depth, there, above);
                }
                case LoopStep loop when !isHere && loop == path[depth]:
                    return Enter(loop, depth, known, above);
                case LoopStep loop:
                    if (isHere && After(loop.Round).Any(static s => s is ThrowStep { Exception: TestCode.Fails }) && !path.Contains(loop) && Asks(loop.Round)) _beyond.Add("It has another loop, for which there is a claim of its own.");
                    return Yes(above);
                default:
                    throw new InvalidOperationException($"A test with an unfinished step {place.Step.GetType().Name}.");
            }

            // What comes after the last round knows what all rounds together have made. A claim about one round says nothing about it.
            bool IsOutside(StepPlace side, StepPlace other)
            {
                if (depth == 0 || !isHere || _state is not null) return false;
                HashSet<ModelStep> after = After(side);
                if (after.Any(IsNext) || !After(other).Any(IsNext) || !after.Any(static s => s is ReturnStep or NextStep)) return false;
                if (after.Any(static s => s is ThrowStep { Exception: TestCode.Fails })) _beyond.Add("What the test asks after the last round is not in this claim.");
                return true;
            }

            bool IsNext(ModelStep step) => step is NextStep next && next.Loop == path[^1];
        }

        /// <summary>Whether a variable of the loop was left out of what the rounds hand on.</summary>
        private bool IsCounted(ModelValue variable) => _loop!.State.Any(v => v.Variable == variable && !_kept!.Any(k => k.Leaves.Contains(v)));

        private StepPlace Enter(LoopStep loop, int depth, Dictionary<ModelValue, ModelValue> known, StepPlace? above)
        {
            foreach (LoopVariable kept in loop.Kept) known[kept.Variable] = Now(kept.Value, known);
            if (loop == _loop)
            {
                _part = v => Now(v.Value, known);
                var before = new StepPlace(above) { Step = new ReturnStep(Whole(_part)) };
                for (int k = 0; k < _kept!.Count; k++)
                    foreach (LoopVariable leaf in _kept[k].Leaves) known[leaf.Variable] = _values.At(_kept.Count == 1 ? _state! : _values.Part(_state!, k), leaf.Path.AsSpan());
                return before;
            }
            var edges = new List<ModelValue>();
            for (int i = 0; i < loop.State.Count; i++)
            {
                LoopVariable state = loop.State[i];
                if (old._code.Same.ContainsKey(state.Variable)) continue;
                CilType type = TypeOf(state);
                known[state.Variable] = state.Variable;
                if (!_inputs.Contains(state.Variable)) AddInput(state.Variable, type);
                ModelValue start = Now(state.Value, known);
                if (StepOf(loop, i) is not { } step)
                {
                    _loose.Add(state.Variable);
                    continue;
                }
                bool isSigned = new ClaimInput("", state.Variable.Type, type).IsSigned;
                ModelOperation less = isSigned ? ModelOperation.SignedLess : ModelOperation.UnsignedLess;
                edges.Add(step > 0 ? _values.Compare(less, state.Variable, start) : _values.Compare(less, start, state.Variable));
                if (step is not (1 or -1)) _beyond.Add($"The test goes through {state.Variable.Name ?? "the numbers"} in steps of {Math.Abs(step).ToString(CultureInfo.InvariantCulture)}. The claim is about the numbers between them too.");
            }
            var first = new StepPlace(above);
            StepPlace last = first;
            foreach (ModelValue edge in edges)
            {
                StepPlace rest = last.Below();
                last.Step = new ChoiceStep(edge, Yes(last), rest);
                last = rest;
            }
            StepPlace round = Copy(loop.Round, depth + 1, known, last.Above);
            last.Step = round.Step;
            foreach (StepPlace next in round.Step.Places) next.MoveUnder(last);
            return first;
        }

        /// <summary>What every round adds to a variable, or null when it is not one and the same number.</summary>
        private static long? StepOf(LoopStep loop, int number)
        {
            ModelValue variable = loop.State[number].Variable;
            if (!variable.Type.IsBits) return null;
            long? step = null;
            foreach (NextStep next in After(loop.Round).OfType<NextStep>().Where(n => n.Loop == loop))
            {
                ModelValue to = next.Arguments[number];
                if (to.Operation is not (ModelOperation.Add or ModelOperation.Subtract) || to.Arguments[0] != variable || !to.Arguments[1].IsLiteral) return null;
                UInt128 literal = to.Arguments[1].Literal;
                int unused = 128 - variable.Type.Width;
                var by = (long)((Int128)(literal << unused) >> unused);
                if (to.Operation == ModelOperation.Subtract) by = -by;
                if (by == 0 || (step is not null && step != by)) return null;
                step = by;
            }
            return step;
        }

        private CilType TypeOf(LoopVariable variable)
        {
            CilType type = old._code.Types[variable.Number];
            ModelType model = variable.Path.IsEmpty ? variable.Variable.Type : CodeTypes.Of(type);
            foreach (int part in variable.Path) (type, model) = (model.Parts[part].Code!, model.Parts[part].Type);
            return type;
        }

        // ---- values -----------------------------------------------------------------------

        private ModelValue Now(ModelValue value, Dictionary<ModelValue, ModelValue> known)
        {
            if (known.TryGetValue(value, out ModelValue? there)) return there;
            if (old._code.Same.TryGetValue(value, out ModelValue? same)) return Now(same, known);
            if (value.Arguments.Count == 0) return value;
            ModelValue[] arguments = [.. value.Arguments.Select(a => Now(a, known))];
            return arguments.SequenceEqual(value.Arguments) ? value : _values.Again(value, arguments);
        }

        private static HashSet<ModelValue> VariablesOf(ModelValue value)
        {
            var found = new HashSet<ModelValue>();
            var seen = new HashSet<ModelValue>();
            var open = new Stack<ModelValue>([value]);
            while (open.TryPop(out ModelValue? next))
            {
                if (!seen.Add(next)) continue;
                if (next.Operation == ModelOperation.Variable) found.Add(next);
                foreach (ModelValue argument in next.Arguments) open.Push(argument);
            }
            return found;
        }

        private static HashSet<ModelValue> VariablesIn(StepPlace root) => [.. Under(root).SelectMany(static p => p.Step.Values).SelectMany(VariablesOf)];

        // ---- limits -----------------------------------------------------------------------

        /// <summary>The comparisons that have to hold one and all so that a condition is true, or false.</summary>
        private static IEnumerable<(ModelValue Condition, bool Holds)> Split(ModelValue condition, bool holds)
            => condition.Operation == ModelOperation.BoolNot ? Split(condition.Arguments[0], !holds)
                : condition.Operation == (holds ? ModelOperation.BoolAnd : ModelOperation.BoolOr) ? condition.Arguments.SelectMany(a => Split(a, holds)) : [(condition, holds)];

        /// <summary>Whether a person can read it as a comparison of inputs and numbers, and <see cref="ClaimLimit"/> too.</summary>
        private bool IsLimit(ModelValue condition)
        {
            if (condition.Operation is not (ModelOperation.SignedLess or ModelOperation.UnsignedLess or ModelOperation.Equal) || condition.Arguments.All(static a => a.IsLiteral)) return false;
            bool? signed = condition.Operation switch { ModelOperation.SignedLess => true, ModelOperation.UnsignedLess => false, _ => null };
            return condition.Arguments.All(a =>
            {
                if (a.IsLiteral) return true;
                ModelValue inner = a.Operation is ModelOperation.SignExtend or ModelOperation.ZeroExtend ? a.Arguments[0] : a;
                int number = _inputs.IndexOf(inner);
                if (number < 0 || !inner.Type.IsBits) return false;
                bool isSigned = new ClaimInput("", inner.Type, _types[number]).IsSigned;
                return a == inner ? signed is null || signed == isSigned : isSigned == (a.Operation == ModelOperation.SignExtend);
            });
        }

        private static string TextOf(ModelValue condition, bool holds, Dictionary<ModelValue, string> names, Dictionary<ModelValue, CilType> types)
        {
            string a = Side(condition.Arguments[0], condition.Arguments[1]), b = Side(condition.Arguments[1], condition.Arguments[0]);
            return condition.Operation == ModelOperation.Equal ? $"{a} {(holds ? "==" : "!=")} {b}" : holds ? $"{a} < {b}" : $"{b} <= {a}";

            string Side(ModelValue value, ModelValue other)
            {
                if (!value.IsLiteral) return names[Inner(value)];
                bool isSigned = condition.Operation == ModelOperation.SignedLess || (condition.Operation == ModelOperation.Equal && new ClaimInput("", Inner(other).Type, types[Inner(other)]).IsSigned);
                int unused = 128 - value.Type.Width;
                return isSigned ? ((Int128)(value.Literal << unused) >> unused).ToString(CultureInfo.InvariantCulture) : value.Literal.ToString(CultureInfo.InvariantCulture);
            }

            static ModelValue Inner(ModelValue value) => value.Operation is ModelOperation.SignExtend or ModelOperation.ZeroExtend ? value.Arguments[0] : value;
        }
    }
}

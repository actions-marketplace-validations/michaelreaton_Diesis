// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.Linq;

namespace Diesis.Proving;

/// <summary>
/// Guesses what is true of an object before every round of a test. It must be true at the beginning, each round must keep it, and it must be enough for the test to pass. What the
/// test asks is tried first, then comparisons of the numbers in the object. A guess that a round breaks is dropped, until none does. It is only a guess: Lean proves it or not.
/// </summary>
internal sealed class RoundRule
{
    private const long Steps = 20_000;

    private readonly OldTestSteps _steps;
    private readonly MethodClaim _claim;
    private readonly ModelRunner _runner;
    private readonly ClaimSearch _values;
    private readonly ModelValue _state;
    private readonly List<object> _reached = [];

    public RoundRule(MethodClaim claim)
    {
        _claim = claim;
        _steps = claim.Test!.Steps!;
        _runner = new ModelRunner(claim.Models);
        _values = new ClaimSearch(claim);
        _state = _steps.Round.Parameters[0];
    }

    /// <summary>The rule, or null when no guess is kept by all rounds that were tried.</summary>
    public MethodModel? Find(TimeSpan most)
    {
        var clock = Stopwatch.StartNew();
        Reach(most / 4);
        foreach (IEnumerable<MethodModel> guesses in (IEnumerable<MethodModel>[])[_steps.Rules, _steps.Rules.Concat(Comparisons().Select(Model))])
        {
            List<MethodModel> left = [.. guesses.Where(g => _reached.TrueForAll(s => IsTrue(g, s)))];
            if (Settle(left, clock.Elapsed + most / 3, clock)) return Together(left);
        }
        return null;
    }

    private MethodModel Model(ModelValue rule) => Model(new StepPlace(null) { Step = new ReturnStep(rule) });

    private MethodModel Model(StepPlace root) => _steps.Round with { Parameters = [_state], Result = ModelType.Bool, Root = root, Inputs = [_state] };

    /// <summary>All of them as one. Each is some calls and then a condition.</summary>
    private MethodModel Together(List<MethodModel> rules)
    {
        StepPlace root = new(null), last = root;
        ModelValue all = _steps.Values.True;
        var made = new HashSet<ModelValue>();
        foreach (MethodModel rule in rules)
        {
            StepPlace place = rule.Root;
            for (; place.Step is CallStep call; place = call.Rest)
            {
                // Two questions about one call are about its one result.
                if (!made.Add(call.Result)) continue;
                StepPlace rest = last.Below();
                last.Step = new CallStep(call.Method, [.. call.Arguments], call.Result, rest) { Function = call.Function };
                last = rest;
            }
            all = _steps.Values.And(all, ((ReturnStep)place.Step).Result!);
        }
        last.Step = new ReturnStep(all);
        return Model(root);
    }

    private bool IsTrue(MethodModel rule, object state) => _runner.Follow(rule, [state], Steps) is { Ended: true, Result: true };

    /// <summary>Collects what the test comes to when it goes on by chance.</summary>
    private void Reach(TimeSpan most)
    {
        var clock = Stopwatch.StartNew();
        for (int run = 0; run < 400 && clock.Elapsed < most; run++)
        {
            object[] given = [.. _claim.Inputs.SkipLast(1).Select(i => _values.Any(i.Type))];
            if (!_claim.IsMeant([.. given, Array.Empty<object>()])) continue;
            ModelEnd end = _runner.Follow(_claim.First, given, Steps);
            for (int i = 0; i < 20 && end is { Ended: true, Exception: null }; i++)
            {
                _reached.Add(end.Result!);
                end = _runner.Follow(_steps.Round, [end.Result!, _values.Any(_steps.Round.Parameters[1].Type)], Steps);
            }
        }
    }

    /// <summary>Drops every guess that a round breaks. False when what is left does not keep the test from failing.</summary>
    private bool Settle(List<MethodModel> left, TimeSpan until, Stopwatch clock)
    {
        int good = 0;
        var chance = new Random(406);
        while (good < 3_000 && clock.Elapsed < until)
        {
            object state = _reached.Count > 0 && chance.Next(2) == 0 ? Changed(_reached[chance.Next(_reached.Count)], _state.Type, chance) : _values.Any(_state.Type);
            if (!left.TrueForAll(g => IsTrue(g, state))) continue;
            ModelEnd end = _runner.Follow(_steps.Round, [state, _values.Any(_steps.Round.Parameters[1].Type)], Steps);
            if (!end.Ended) continue;
            if (end.Exception is not null) return false;
            good = left.RemoveAll(g => !IsTrue(g, end.Result!)) > 0 ? 0 : good + 1;
        }
        return good > 0;
    }

    /// <summary>The same with another number in one place.</summary>
    private object Changed(object value, ModelType type, Random chance)
    {
        if (!type.HasParts || type.Parts.Count == 0) return chance.Next(2) == 0 ? value : _values.Any(type);
        object[] parts = [.. (object[])value];
        int part = chance.Next(parts.Length);
        parts[part] = Changed(parts[part], type.Parts[part].Type, chance);
        return parts;
    }

    /// <summary>That a number is not negative, and that one is at most another.</summary>
    private IEnumerable<ModelValue> Comparisons()
    {
        var numbers = new List<(ModelValue Value, bool IsSigned)>();
        Collect(_state, null);
        if (numbers.Count > 8) yield break;
        ModelValues values = _steps.Values;
        foreach ((ModelValue number, bool isSigned) in numbers)
            if (isSigned) yield return values.Not(values.Compare(ModelOperation.SignedLess, number, values.Literal(number.Type.Width, 0)));
        foreach ((ModelValue a, bool isSigned) in numbers)
            foreach ((ModelValue b, bool other) in numbers)
                if (a != b && a.Type == b.Type && isSigned == other)
                    yield return values.Not(values.Compare(isSigned ? ModelOperation.SignedLess : ModelOperation.UnsignedLess, b, a));

        void Collect(ModelValue value, CilType? type)
        {
            if (value.Type.IsBits) numbers.Add((value, type is null || new ClaimInput("", value.Type, type).IsSigned));
            for (int i = 0; i < value.Type.Parts.Count; i++) Collect(_steps.Values.Part(value, i), value.Type.Parts[i].Code);
        }
    }
}

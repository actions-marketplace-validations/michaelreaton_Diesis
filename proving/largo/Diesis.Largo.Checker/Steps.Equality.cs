// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Diesis.Rules;

namespace Diesis.Largo;

/// <summary>Steps that say that two terms are equal.</summary>
public sealed partial class Steps
{
    public int TurnRound(int same) => same == 0 ? 0 : Must(_rules.TurnRound(same));

    /// <summary>Two terms are equal, because what they reduce to is.</summary>
    public int EqualReduced(int left, int leftReduces, int right, int rightReduces, int same) => Must(_rules.EqualReduced(left, leftReduces, right, rightReduces, same));

    public int EqualSorts(int left, int right)
    {
        (int atMost, int atLeast) = SameLevels(_rules.Term(left).First, _rules.Term(right).First);
        return Must(_rules.EqualSorts(left, right, atMost, atLeast));
    }

    public int EqualConstants(int left, int right) => Must(_rules.EqualConstants(left, right, EqualLists(_rules.Term(left).Second, _rules.Term(right).Second)));

    /// <summary>Two applications with equal heads and equal arguments.</summary>
    /// <param name="facts">Where the facts about the arguments stand.</param>
    public int EqualApplications(int left, int right, int heads, int facts)
    {
        int count = ArgumentCount(left), start = PushApplications(left, right, count), fact = heads;
        for (int i = 0; i < count; i++)
        {
            int one = Slots[start + i], other = Slots[start + count + i];
            fact = one == other ? 0 : Must(_rules.EqualApplications(one, other, fact, Slots[facts + i]));
        }
        Top = start;
        return fact;
    }

    public int EqualProjections(int left, int right, int same) => Must(_rules.EqualProjections(left, right, same));

    /// <summary>Two terms with so many binders. The variables have the domains of the right one.</summary>
    /// <param name="domains">Where the facts about the domains stand.</param>
    /// <param name="bodies">The bodies with variables are equal.</param>
    /// <param name="leftTyped">The type of the left body, for two lambdas.</param>
    /// <param name="sameTypes">The types of the bodies are equal, for two lambdas.</param>
    public int EqualBinders(int left, int right, int count, int domains, int bodies, int leftTyped, int rightTyped, int sameTypes)
    {
        bool lambdas = Kind(left) == Kinds.Lambda;
        Tower tower = Open(right, Math.Max(_rules.Term(left).Fresh, _rules.Term(right).Fresh), count);
        int start = Top, leftBody = left;
        Top += count;
        for (int i = 0; i < count; i++)
        {
            Slots[start + i] = leftBody;
            leftBody = _rules.Term(leftBody).Second;
        }
        int withLeft = Substitute(leftBody, tower.Values, count), withRight = Substitute(tower.Inner, tower.Values, count);
        int fact = Must(_rules.OpenEqual(bodies, lambdas, leftTyped, rightTyped, sameTypes, leftBody, withLeft, tower.Inner, withRight, tower.Values));
        for (int i = count - 1; i >= 0; i--)
        {
            int one = Slots[start + i], other = BinderAt(tower, i);
            int withOne = OpenDomain(tower, one, i), withOther = OpenDomain(tower, other, i);
            fact = Must(_rules.EqualBinders(fact, one, other, Slots[domains + i], withOne, withOther));
        }
        Top = tower.Start;
        return fact;
    }

    /// <summary>A lambda equals a term that gives the same for a new variable.</summary>
    public int EqualByEta(int lambda, int other, int typed, int reduces, int domains, int bodies, int bodyTyped, int types)
    {
        Node node = _rules.Term(lambda);
        int variable = Free(Math.Max(node.Fresh, _rules.Term(other).Fresh), node.First), values = Values(variable, NoValues), type = After(reduces, Right(typed));
        int withBody = Substitute(node.Second, values, 1), applied = Apply(other, variable), withType = Substitute(_rules.Term(type).Second, values, 1);
        return Must(_rules.EqualByEta(lambda, other, typed, reduces, domains, values, withBody, applied, bodies, bodyTyped, withType, types));
    }

    /// <summary>Two proofs of the same proposition.</summary>
    public int EqualProofs(int left, int leftTyped, int leftProposition, int right, int rightTyped, int rightProposition)
    {
        int leftZero = SameLevels(Right(leftProposition), Zero).AtMost, rightZero = SameLevels(Right(rightProposition), Zero).AtMost;
        return Must(_rules.EqualProofs(left, leftTyped, leftProposition, leftZero, right, rightTyped, rightProposition, rightZero));
    }

    /// <summary>A constructor equals a value that has the same fields.</summary>
    /// <param name="facts">Where the facts about the parameters and the fields stand.</param>
    public int EqualByFields(int made, int other, int typed, int reduces, int facts)
    {
        int type = After(reduces, Right(typed)), constructor = _rules.Term(Head(made)).First, family = _rules.Term(Head(type)).First;
        int expanded = MakeFromProjections(type, constructor, family, other);
        int constructorFact = ConstructorFact(constructor), projections = ProjectionsFact(family);
        int levels = EqualLists(_rules.Term(Head(made)).Second, _rules.Term(Head(expanded)).Second), arguments = SameArguments(made, expanded, ArgumentCount(made), facts);
        return Must(_rules.EqualByFields(made, other, constructorFact, projections, typed, reduces, expanded, levels, arguments));
    }

    /// <summary>Two values of a structure without fields.</summary>
    public int EqualUnits(int left, int leftTyped, int leftReduces, int right, int rightTyped, int rightReduces, int types)
    {
        int family = _rules.Term(Head(After(leftReduces, Right(leftTyped)))).First;
        int projections = ProjectionsFact(family), constructorFact = ConstructorFact(Constants.Known(family).Constructors[0]);
        return Must(_rules.EqualUnits(left, leftTyped, leftReduces, right, rightTyped, rightReduces, projections, constructorFact, types));
    }

    /// <summary>The same number, as a number and as the constant for zero.</summary>
    public int EqualNumbers(int left, int right) => Must(_rules.EqualNumbers(left, right));

    /// <summary>Two numbers or successors, because the numbers before them are equal.</summary>
    public int EqualSuccessors(int left, int right, int same)
    {
        if (Kind(left) == Kinds.Apply && Kind(right) == Kinds.Apply) return Must(_rules.EqualApplications(left, right, 0, same));
        int before;
        if (Kind(left) == Kinds.Number)
        {
            HasPredecessor(left, out before);
            return Must(_rules.EqualSuccessors(left, before, right, same));
        }
        HasPredecessor(right, out before);
        return TurnRound(Must(_rules.EqualSuccessors(right, before, left, TurnRound(same))));
    }
}

// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

namespace Diesis.Rules;

/// <summary>The rules about recursors, constructors and structures. What the environment says of them comes as facts.</summary>
public sealed partial class Rules
{
    // ---- lists of arguments

    /// <summary>The last arguments are equal, and so many before them as the fact says.</summary>
    public int EqualLast(int before, int left, int right, int same)
    {
        Node first = Term(left), second = Term(right);
        if (first.Kind != Kinds.Apply || second.Kind != Kinds.Apply || !Same(same, first.Second, second.Second)) return 0;
        if (before == 0) return Say(Says.EqualLast | 1 << 5, left, right, 0);
        Fact others = Fact(before);
        if (others.Kind != Says.EqualLast || others.Left != first.First || others.Right != second.First || others.Number >= MostLoose) return 0;
        return Say(Says.EqualLast | others.Number + 1 << 5, left, right, 0);
    }

    private bool AreEqualLast(int fact, int left, int right, int count)
    {
        if (count == 0) return true;
        if (count < 0 || count > Arguments(left) || count > Arguments(right)) return false;
        if (left == right) return true;
        Fact same = Fact(fact);
        return same.Kind == Says.EqualLast && same.Left == left && same.Right == right && same.Number == count;
    }

    /// <summary>The list of values without its last ones, if these are the last arguments of the term. Otherwise 0.</summary>
    private int WithoutArguments(int values, int term, int count)
    {
        if (count < 0 || count > Arguments(term)) return 0;
        for (int i = 0; i < count; i++)
        {
            Node value = Term(values), argument = Term(term);
            if (value.Kind != Kinds.Values || value.Second != argument.Second) return 0;
            values = value.First;
            term = argument.First;
        }
        return values;
    }

    // ---- recursors

    /// <summary>The constructor fits the recursor: its levels, its parameters and its indices are the ones of the recursor, and its arguments belong into its type.</summary>
    /// <param name="from">The recursor with all arguments up to the value that it looks at.</param>
    /// <param name="major">What that value is reduced to.</param>
    /// <param name="typed">The type of <paramref name="major"/>.</param>
    /// <param name="ruleLevels">The levels that the rule has for the constructor, if they are not the parameters of the constructor.</param>
    /// <param name="comparands">These with the levels of the recursor.</param>
    public int Fits(int from, int major, int recursor, int rule, int constructor, int typed, int ruleLevels, int comparands, int sameLevels, int sameParameters, int sameIndices)
    {
        int head = Head(from);
        Node name = Term(head), made = Term(Head(major));
        Fact shape = Fact(recursor), fires = Fact(rule), makes = Fact(constructor), has = Fact(typed);
        if (name.Kind != Kinds.Constant || made.Kind != Kinds.Constant || !HasRightLevels(name)) return 0;
        if (shape.Kind != Says.Recursor || shape.Left != name.First || fires.Kind != Says.Rule || fires.Left != name.First || fires.Subject != made.First) return 0;
        if (makes.Kind != Says.Constructor || makes.Left != made.First || makes.Number != fires.Number >> 4 || has.Kind != Says.HasType || has.Left != major) return 0;
        int parameters = makes.Right, indices = shape.Right - shape.Subject;
        if (Arguments(from) != shape.Right + 1 || parameters > shape.Right || Arguments(major) != parameters + (fires.Number >> 4)) return 0;
        Constant known = Constant(made.First);
        if (known.Kind == Declared.Nothing) return 0;
        int own = known.Levels;
        if ((fires.Number & IsPlain) == 0)
        {
            Fact others = Fact(ruleLevels);
            if (others.Kind != Says.RuleLevels || others.Left != name.First || others.Subject != made.First) return 0;
            own = others.Right;
        }
        int levels = WithLevels(comparands, own, head);
        if (levels == 0 || !AreSameLevels(sameLevels, made.Second, levels)) return 0;
        if (!AreEqualLast(sameParameters, Function(major, fires.Number >> 4), Function(from, shape.Right + 1 - parameters), parameters)) return 0;
        if (indices != 0 && (Arguments(has.Right) != parameters + indices || !AreEqualLast(sameIndices, has.Right, Function(from, 1), indices))) return 0;
        return Say(Says.Fits, from, major, 0);
    }

    /// <summary>A recursor meets a constructor. The values are its first arguments and then the fields of the constructor.</summary>
    public int Recurse(int before, int from, int reduces, int recursor, int rule, int constructor, int fits, int withLevels, int values, int with, int to)
    {
        Fact shape = Fact(recursor), fires = Fact(rule), makes = Fact(constructor);
        int rest = Arguments(from) - shape.Right - 1, head = Head(from);
        Node name = Term(head);
        if (name.Kind != Kinds.Constant || !HasRightLevels(name) || shape.Kind != Says.Recursor || shape.Left != name.First || rest < 0) return 0;
        int redex = Function(from, rest), major = Reduced(reduces, Term(redex).Second);
        Node made = Term(Head(major));
        if (made.Kind != Kinds.Constant || fires.Kind != Says.Rule || fires.Left != name.First || fires.Subject != made.First || makes.Kind != Says.Constructor || makes.Left != made.First) return 0;
        int fields = fires.Number >> 4;
        if (Arguments(major) != makes.Right + fields || shape.Subject > shape.Right) return 0;
        if ((fires.Number & IsFree) == 0)
        {
            Fact fit = Fact(fits);
            if (fit.Kind != Says.Fits || fit.Left != redex || fit.Right != major) return 0;
        }
        int none = WithoutArguments(WithoutArguments(values, major, fields), Function(redex, shape.Right + 1 - shape.Subject), shape.Subject);
        if (Term(none).Kind != Kinds.NoValues || !SameArguments(from, to, rest)) return 0;
        int body = WithLevels(withLevels, fires.Right, head);
        int result = body == 0 ? 0 : WithValues(with, body, values, shape.Subject + fields);
        return result != 0 && result == Function(to, rest) ? Step(before, from, to) : 0;
    }

    /// <summary>The recursor goes on with the only constructor of a proposition, whatever the proof is, if the types are the same.</summary>
    public int BecomesConstructor(int term, int rule, int constructor, int typed, int reduces, int to, int toTyped, int same, int isProposition, int atMostZero)
    {
        Fact fires = Fact(rule), makes = Fact(constructor), has = Fact(typed), made = Fact(toTyped);
        int type = has.Kind is Says.HasType or Says.WouldHaveType && has.Left == term ? Reduced(reduces, has.Right) : 0;
        if (type == 0 || fires.Kind != Says.Rule || (fires.Number & IsOnly) == 0 || (fires.Number & IsSingle) == 0 || makes.Kind != Says.Constructor || makes.Left != fires.Subject) return 0;
        Node family = Term(Head(type)), name = Term(Head(to));
        if (family.Kind != Kinds.Constant || family.First != makes.Subject || name.Kind != Kinds.Constant || name.First != makes.Left || name.Second != family.Second || !HasRightLevels(name)) return 0;
        int parameters = makes.Right;
        if (Term(to).Loose != 0 || Arguments(to) != parameters || Arguments(type) < parameters || !SameArguments(to, Function(type, Arguments(type) - parameters), parameters)) return 0;
        if (made.Kind is not (Says.HasType or Says.WouldHaveType) || made.Left != to || !Same(same, type, made.Right)) return 0;
        return IsProof(term, typed, isProposition, atMostZero) ? Say(Says.Reduces, term, to, 0) : 0;
    }

    // ---- structures

    /// <summary>Whether the last so many arguments are the projections of the term, the first one first.</summary>
    private bool AreProjections(int applied, int count, int structure, int term)
    {
        if (count > Arguments(applied)) return false;
        for (int i = count - 1; i >= 0; i--)
        {
            Node node = Term(applied), field = Term(node.Second);
            if (field.Kind != Kinds.Projection || field.First != structure || field.Second != i || field.Third != term) return false;
            applied = node.First;
        }
        return true;
    }

    /// <summary>Whether this is the constructor of the structure with the parameters of this type and the projections of the term.</summary>
    private bool IsExpanded(int expanded, int type, int term, Fact structure)
    {
        int fields = structure.Number >> 1, head = Head(type);
        Node family = Term(head), made = Term(Head(expanded));
        if (structure.Kind != Says.Projections || (structure.Number & 1) == 0 || family.Kind != Kinds.Constant || family.First != structure.Left || !HasRightLevels(family)) return false;
        if (made.Kind != Kinds.Constant || made.First != structure.Subject || made.Second != family.Second || Arguments(type) != structure.Right || Arguments(expanded) != structure.Right + fields) return false;
        return AreProjections(expanded, fields, family.First, term) && Function(expanded, fields) != 0 && SameArguments(Function(expanded, fields), type, structure.Right);
    }

    /// <summary>The value of a structure becomes the constructor with its projections, where a recursor looks at it.</summary>
    public int BecomesExpanded(int term, int rule, int constructor, int projections, int typed, int reduces, int to)
    {
        Fact fires = Fact(rule), makes = Fact(constructor), has = Fact(typed), structure = Fact(projections);
        int type = has.Kind is Says.HasType or Says.WouldHaveType && has.Left == term ? Reduced(reduces, has.Right) : 0;
        if (type == 0 || fires.Kind != Says.Rule || (fires.Number & IsOnly) == 0 || makes.Kind != Says.Constructor || makes.Left != fires.Subject) return 0;
        if (Term(to).Loose != 0 || structure.Left != makes.Subject || structure.Subject != makes.Left) return 0;
        return IsExpanded(to, type, term, structure) ? Say(Says.Reduces, term, to, 0) : 0;
    }

    /// <summary>A constructor with all its arguments equals a value of the structure whose projections they are.</summary>
    public int EqualByFields(int made, int other, int constructor, int projections, int typed, int reduces, int expanded, int sameLevels, int sameArguments)
    {
        Fact makes = Fact(constructor), has = Fact(typed), structure = Fact(projections);
        int type = has.Kind is Says.HasType or Says.WouldHaveType && has.Left == other ? Reduced(reduces, has.Right) : 0;
        Node name = Term(Head(made)), copy = Term(Head(expanded));
        if (type == 0 || name.Kind != Kinds.Constant || makes.Kind != Says.Constructor || makes.Left != name.First || structure.Subject != name.First || structure.Left != makes.Subject) return 0;
        if (Arguments(made) != makes.Right + makes.Number || Arguments(made) != Arguments(expanded) || !IsExpanded(expanded, type, other, structure)) return 0;
        return AreSameLevels(sameLevels, name.Second, copy.Second) && AreEqualLast(sameArguments, made, expanded, Arguments(made)) ? Say(Says.Equal, made, other, 0) : 0;
    }

    /// <summary>Two values of a structure without fields are equal.</summary>
    public int EqualUnits(int left, int leftTyped, int leftReduces, int right, int rightTyped, int rightReduces, int projections, int constructor, int types)
    {
        Fact first = Fact(leftTyped), second = Fact(rightTyped), structure = Fact(projections), makes = Fact(constructor);
        if (first.Kind is not (Says.HasType or Says.WouldHaveType) || second.Kind is not (Says.HasType or Says.WouldHaveType) || first.Left != left || second.Left != right) return 0;
        int type = Reduced(leftReduces, first.Right), other = Reduced(rightReduces, second.Right);
        Node family = Term(Head(type));
        if (type == 0 || other == 0 || Term(other).Kind == Kinds.ForAll || family.Kind != Kinds.Constant || !HasRightLevels(family)) return 0;
        if (structure.Kind != Says.Projections || structure.Number != 1 || structure.Left != family.First || Arguments(type) != structure.Right) return 0;
        if (makes.Kind != Says.Constructor || makes.Left != structure.Subject || makes.Right != structure.Right) return 0;
        return Same(types, type, other) ? Say(Says.Equal, left, right, 0) : 0;
    }

    /// <summary>A projection of a constructor is its argument.</summary>
    public int Project(int before, int from, int reduces, int constructor, int projections, int to)
    {
        int rest = Arguments(from), projection = Function(from, rest);
        Node node = Term(projection);
        if (node.Kind != Kinds.Projection) return 0;
        int value = Reduced(reduces, node.Third);
        Node name = Term(Head(value));
        Fact makes = Fact(constructor), structure = Fact(projections);
        int fields = structure.Number >> 1;
        if (name.Kind != Kinds.Constant || !HasRightLevels(name) || makes.Kind != Says.Constructor || makes.Left != name.First || structure.Kind != Says.Projections || structure.Left != node.First || structure.Subject != name.First) return 0;
        Constant family = Constant(node.First);
        if (family.Kind == Declared.Nothing || Term(name.Second).Third != Term(family.Levels).Third || node.Second < 0 || node.Second >= fields || makes.Right != structure.Right || makes.Number != fields || Arguments(value) != structure.Right + fields) return 0;
        int result = Term(Function(value, fields - 1 - node.Second)).Second;
        return SameArguments(from, to, rest) && result == Function(to, rest) ? Step(before, from, to) : 0;
    }

    /// <summary>Whether a level is not always zero, because a successor or a parameter is in it that counts. The way there takes the first or the second part of each maximum, by the last binary digit of the number.</summary>
    private bool IsNotAlwaysZero(int level, int way)
    {
        while (true)
        {
            Node node = Term(level);
            if (node.Kind is Kinds.Successor or Kinds.Parameter) return true;
            if (node.Kind == Kinds.ImpredicativeMaximum) level = node.Second;
            else if (node.Kind == Kinds.Maximum) level = (way & 1) == 0 ? node.First : node.Second;
            else return false;
            way >>= 1;
        }
    }

    /// <summary>The type of a projection out of a structure that is not a proposition. The values are the parameters and then the value of the structure.</summary>
    /// <param name="sort">The sort that the type of the structure ends in.</param>
    /// <param name="way">The way to a part of its level that is not always zero.</param>
    /// <param name="givesProof">If there is no such way: that the projection is a proof.</param>
    public int ProjectionTyped(int term, int typed, int reduces, int projections, int field, int sort, int way, int givesProof, int withLevels, int values, int with)
    {
        Node node = Term(term);
        Fact fact = Fact(typed), structure = Fact(projections), known = Fact(field);
        if (node.Kind != Kinds.Projection || fact.Kind is not (Says.HasType or Says.WouldHaveType) || fact.Left != node.Third) return 0;
        int type = Reduced(reduces, fact.Right), head = Head(type);
        Node family = Term(head), value = Term(values), end = Term(sort);
        if (type == 0 || family.Kind != Kinds.Constant || family.First != node.First || !HasRightLevels(family)) return 0;
        if (structure.Kind != Says.Projections || structure.Left != node.First || node.Second < 0 || node.Second >= structure.Number >> 1 || Arguments(type) != structure.Right) return 0;
        if (known.Kind != Says.Field || known.Left != node.First || known.Number != node.Second) return 0;
        if (end.Kind != Kinds.Sort || !EndsIn(Constant(node.First).Type, sort) || (!IsNotAlwaysZero(end.First, way) && !IsProofGiven(givesProof, structure.Subject, family.Second, structure.Right, node.Second))) return 0;
        if (value.Kind != Kinds.Values || value.Second != node.Third || Term(WithoutArguments(value.First, type, structure.Right)).Kind != Kinds.NoValues) return 0;
        int open = WithLevels(withLevels, known.Right, head);
        int result = open == 0 ? 0 : WithValues(with, open, values, structure.Right + 1);
        return result == 0 ? 0 : Say(fact.Kind, term, result, 0);
    }

    private bool IsProofGiven(int fact, int constructor, int levels, int parameters, int number)
    {
        Fact gives = Fact(fact);
        Node made = Term(gives.Left);
        return gives.Kind == Says.GivesProof && gives.Number == number && gives.Right == parameters && made.Kind == Kinds.Constant && made.First == constructor && made.Second == levels;
    }

    // ---- projections out of a proposition

    /// <summary>The type of a constructor, before any parameter.</summary>
    public int OpenConstructor(int made, int withLevels)
    {
        Node name = Term(made);
        if (name.Kind != Kinds.Constant || !HasRightLevels(name)) return 0;
        int type = WithLevels(withLevels, Constant(name.First).Type, made);
        return type == 0 || Term(type).Fresh != 0 ? 0 : Say(Says.OpenParameters, made, type, 0);
    }

    /// <summary>One binder of this type is opened with the free variable that is the only value here. The answer is what stands under it, or 0.</summary>
    private int Opened(int type, int variable, int values, int with)
    {
        Node node = Term(type), list = Term(values), free = Term(list.Second);
        if (node.Kind != Kinds.ForAll || list.Kind != Kinds.Values || list.Third != 1 || free.Kind != Kinds.Free || free.First != variable || free.Second != node.First) return 0;
        return WithValues(with, node.Second, values, 1);
    }

    /// <summary>One parameter more.</summary>
    public int OpenParameter(int open, int values, int with)
    {
        Fact before = Fact(open);
        if (before.Kind != Says.OpenParameters || before.Number >= MostLoose) return 0;
        int type = Opened(before.Right, before.Number, values, with);
        return type == 0 ? 0 : Say(Says.OpenParameters | before.Number + 1 << 5, before.Left, type, 0);
    }

    /// <summary>All parameters are open, and the fields come next.</summary>
    public int OpenFields(int open, int constructor)
    {
        Fact before = Fact(open), makes = Fact(constructor);
        if (before.Kind != Says.OpenParameters || makes.Kind != Says.Constructor || makes.Left != Term(before.Left).First || makes.Right != before.Number) return 0;
        return Say(Says.OpenFields, before.Left, before.Right, before.Number);
    }

    /// <summary>A field that nothing behind it uses is passed. Any other one has to be a proof, and is opened.</summary>
    public int PassField(int open, int isType, int atMostZero, int values, int with)
    {
        Fact before = Fact(open);
        Node node = Term(before.Right);
        if (before.Kind != Says.OpenFields || node.Kind != Kinds.ForAll || node.Loose != 0 || before.Number >= MostLoose || before.Subject >= MostLoose) return 0;
        if (Term(node.Second).Loose == 0) return Say(Says.OpenFields | before.Number + 1 << 5, before.Left, node.Second, before.Subject + 1);
        int type = Opened(before.Right, before.Subject, values, with);
        return type == 0 || !IsProposition(node.First, isType, atMostZero) ? 0 : Say(Says.OpenFields | before.Number + 1 << 5, before.Left, type, before.Subject + 1);
    }

    /// <summary>The next field is a proof.</summary>
    public int GivesProof(int open, int constructor, int isType, int atMostZero)
    {
        Fact before = Fact(open), makes = Fact(constructor);
        if (makes.Kind != Says.Constructor || makes.Left != Term(before.Left).First) return 0;
        Node node = Term(before.Right);
        return before.Kind == Says.OpenFields && node.Kind == Kinds.ForAll && IsProposition(node.First, isType, atMostZero) ? Say(Says.GivesProof | before.Number << 5, before.Left, makes.Right, 0) : 0;
    }

    private bool IsProposition(int term, int isType, int atMostZero)
    {
        Fact type = Fact(isType);
        if (type.Kind is not (Says.IsType or Says.WouldBeType) || type.Left != term) return false;
        if (Term(type.Right).Kind == Kinds.Zero) return true;
        Fact zero = Fact(atMostZero);
        return zero.Info == Says.AtMost && zero.Left == type.Right && Term(zero.Right).Kind == Kinds.Zero && Term(zero.Subject).Kind == Kinds.NoLevels;
    }

    /// <summary>Whether this sort stands behind all function arrows of the type.</summary>
    private bool EndsIn(int type, int sort)
    {
        while (Term(type).Kind == Kinds.ForAll) type = Term(type).Second;
        return type == sort;
    }
}

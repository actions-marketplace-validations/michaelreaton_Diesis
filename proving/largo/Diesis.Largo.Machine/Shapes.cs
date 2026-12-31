// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

namespace Diesis.Rules;

/// <summary>What the environment says of recursors, constructors and structures, as facts. The caller says what is there, and it is compared.</summary>
public sealed partial class Rules
{
    private const int MostFields = 1 << 20;

    /// <summary>The constant is a recursor that looks at the argument with the number <paramref name="major"/>, and so many arguments are for its rules.</summary>
    public int RecursorIs(int name, int major, int leading)
    {
        Constant recursor = Constant(name);
        if (recursor.Kind == Declared.Nothing || major < 0 || major >= MostLoose || leading < 0 || leading >= MostLoose || _largo.Tag(recursor.All) != 5) return 0;
        if (!_largo.IsNumber(_largo.Branch(recursor.All, 1), major) || !_largo.IsNumber(_largo.Branch(recursor.All, 2), leading)) return 0;
        return Under(Kinds.ForAll, recursor.Type, major + 1) == 0 ? 0 : Say(Says.Recursor, name, major, leading);
    }

    /// <summary>The constant is a constructor of this family, which is there too, with so many parameters and fields.</summary>
    public int ConstructorIs(int name, int parameters, int fields, int family)
    {
        Constant constructor = Constant(name), type = Constant(family);
        if (constructor.Kind == Declared.Nothing || type.Kind == Declared.Nothing || parameters < 0 || parameters >= MostLoose || fields < 0 || fields >= MostFields) return 0;
        if (_largo.Tag(constructor.All) != 4 || _largo.Tag(type.All) != 3 || !IsName(_largo.Branch(constructor.All, 3), family)) return 0;
        if (!_largo.IsNumber(_largo.Branch(constructor.All, 1), parameters) || !_largo.IsNumber(_largo.Branch(constructor.All, 2), fields)) return 0;
        return Under(Kinds.ForAll, constructor.Type, parameters + fields) == 0 ? 0 : Say(Says.Constructor | fields << 5, name, parameters, family);
    }

    /// <summary>The marks of a rule: it takes the levels and parameters of the recursor, it needs no proof that the constructor fits, it is the only rule, and the recursor is one that needs no constructor.</summary>
    private const int IsPlain = 1, IsFree = 2, IsOnly = 4, IsSingle = 8;

    /// <summary>The rule at this place of a recursor is the first one for this constructor. Its right side is this pair.</summary>
    public int RuleIs(int name, int place, int constructor, int leading, int fields, int family, int right)
    {
        Constant recursor = Constant(name), made = Constant(constructor);
        if (recursor.Kind == Declared.Nothing || made.Kind == Declared.Nothing || constructor <= 0 || constructor >= _nameCount || leading < 0 || leading >= MostLoose || fields < 0 || fields >= MostFields) return 0;
        if (_largo.Tag(recursor.All) != 5 || _largo.Tag(made.All) != 4) return 0;
        int rules = RuleAt(_largo.Branch(recursor.All, 4), place, _names[constructor]);
        if (rules < 0) return 0;
        int rule = _largo.Branch(rules, 0);
        Pair body = PairAt(right);
        if (!IsName(_largo.Branch(rule, 0), constructor) || !_largo.IsNumber(_largo.Branch(rule, 1), fields) || !_largo.IsNumber(_largo.Branch(recursor.All, 2), leading)) return 0;
        if (!IsTerm(Term(body.Term).Kind) || body.Value != _largo.Branch(rule, 3)) return 0;
        int under = Under(Kinds.Lambda, body.Term, leading + fields);
        if (under == 0) return 0;
        int fires = _largo.Branch(rule, 2), marks = 0;
        bool plain = _largo.Tag(fires) == 0;
        if (plain) marks = IsPlain;
        if (place == 0 && _largo.Tag(_largo.Branch(rules, 1)) == 0) marks |= IsOnly;
        if (_largo.Tag(_largo.Branch(recursor.All, 3)) == 1) marks |= IsSingle | IsFree;
        else if (IsName(_largo.Branch(made.All, 3), family) && IsNeverProposition(family, plain ? Term(made.Levels).Third : Length(_largo.Branch(fires, 0)))) marks |= IsFree;
        return Say(Says.Rule | marks << 5 | fields << 9, name, under, constructor);
    }

    /// <summary>The rule at this place of a recursor uses the constructor with levels of its own, and this pair is their list.</summary>
    public int RuleLevelsAre(int name, int place, int constructor, int levels)
    {
        Constant recursor = Constant(name);
        if (recursor.Kind == Declared.Nothing || constructor <= 0 || constructor >= _nameCount || _largo.Tag(recursor.All) != 5) return 0;
        int rules = RuleAt(_largo.Branch(recursor.All, 4), place, _names[constructor]);
        if (rules < 0) return 0;
        int rule = _largo.Branch(rules, 0);
        if (!IsName(_largo.Branch(rule, 0), constructor)) return 0;
        int fires = _largo.Branch(rule, 2);
        Pair list = PairAt(levels);
        if (_largo.Tag(fires) != 2 || Term(list.Term).Kind is not (Kinds.Levels or Kinds.NoLevels) || list.Value != _largo.Branch(fires, 0)) return 0;
        return Say(Says.RuleLevels, name, list.Term, constructor);
    }

    /// <summary>The list of rules from this place on, if there is a rule and no rule before it is for the constructor with this name. Otherwise a negative number.</summary>
    private int RuleAt(int rules, int place, int constructor)
    {
        while (_largo.Tag(rules) != 0)
        {
            if (place == 0) return rules;
            if (_largo.AreSame(constructor, _largo.Branch(_largo.Branch(rules, 0), 0))) return -1;
            rules = _largo.Branch(rules, 1);
            place--;
        }
        return -1;
    }

    /// <summary>The length of a list.</summary>
    private int Length(int list)
    {
        int length = 0;
        while (_largo.Tag(list) != 0)
        {
            if (length >= MostLoose) return -1;
            list = _largo.Branch(list, 1);
            length++;
        }
        return length;
    }

    /// <summary>The environment has noted that this family is no proposition for any levels, and it has so many level parameters.</summary>
    private bool IsNeverProposition(int family, int levels)
    {
        Constant type = Constant(family);
        return type.Kind != Declared.Nothing && _largo.Tag(type.All) == 3 && _largo.Tag(_largo.Branch(_largo.Branch(type.All, 1), 5)) == 1 && Term(type.Levels).Third == levels;
    }

    /// <summary>The rules get to know the projections of a structure. They stand at this place in the environment's list.</summary>
    public bool LearnProjections(int name, int place)
    {
        Constant type = Constant(name);
        if (type.Kind == Declared.Nothing || name <= 0 || name >= _nameCount) return false;
        int table = TableAt(name, place);
        if (table < 0) return false;
        SetConstant(name, new Constant(type.Kind, type.Levels, type.Type, type.Value, type.Operation, type.All, table));
        return true;
    }

    /// <summary>The structure has so many parameters and fields. The caller says whether it has eta too.</summary>
    public int ProjectionsAre(int name, int constructor, int parameters, int fields, bool hasEta)
    {
        Constant type = Constant(name);
        int table = type.Projections;
        if (type.Kind == Declared.Nothing || table < 0 || _largo.Tag(type.All) != 3 || constructor <= 0 || parameters < 0 || parameters >= MostLoose || fields < 0 || fields >= MostFields) return 0;
        if (!_largo.IsNumber(_largo.Branch(table, 2), parameters) || !IsName(_largo.Branch(table, 3), constructor) || !_largo.IsNumber(_largo.Branch(table, 4), fields)) return 0;
        if (!AreParameters(_largo.Branch(table, 1), type.Levels)) return 0;
        if (hasEta)
        {
            Constant made = Constant(constructor);
            if (made.Kind == Declared.Nothing || type.Levels != made.Levels || _largo.Tag(_largo.Branch(_largo.Branch(type.All, 1), 0)) != 1) return 0;
        }
        return Say(Says.Projections | (hasEta ? 1 : 0) << 5 | fields << 6, name, parameters, constructor);
    }

    /// <summary>The type of the projection with this number is this pair.</summary>
    public int FieldIs(int name, int number, int type)
    {
        Constant structure = Constant(name);
        int table = structure.Projections;
        if (structure.Kind == Declared.Nothing || table < 0 || number < 0 || number >= MostFields) return 0;
        int types = _largo.Branch(_largo.Branch(table, 5), 0);
        for (int i = 0; i < number; i++)
        {
            if (_largo.Tag(types) == 0) return 0;
            types = _largo.Branch(types, 1);
        }
        Pair pair = PairAt(type);
        if (_largo.Tag(types) == 0 || !IsTerm(Term(pair.Term).Kind) || pair.Value != _largo.Branch(types, 0)) return 0;
        return Say(Says.Field | number << 5, name, pair.Term, 0);
    }

    /// <summary>What the environment has about the projections of this structure, if it stands at this place and at none before. Otherwise a negative number.</summary>
    private int TableAt(int name, int place)
    {
        int tables = _largo.Branch(_largo.Environment(), 1), value = _names[name];
        while (_largo.Tag(tables) != 0)
        {
            int table = _largo.Branch(tables, 0);
            if (place == 0) return IsName(_largo.Branch(table, 0), name) ? table : -1;
            if (_largo.AreSame(value, _largo.Branch(table, 0))) return -1;
            tables = _largo.Branch(tables, 1);
            place--;
        }
        return -1;
    }
}

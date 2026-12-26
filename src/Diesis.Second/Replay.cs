// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;

namespace Diesis.Second;

/// <summary>Adds the constants of a file one after the other, each after those it uses (Lean/Replay.lean).</summary>
internal sealed class Replay
{
    private readonly Run _run;
    private readonly Terms _t;
    private readonly Dictionary<Name, Constant> _file;
    private readonly Dictionary<Name, Constant> _blocks;
    private readonly HashSet<Name> _remaining;
    private readonly HashSet<Name> _pending = [];
    private readonly HashSet<Expr> _settled = [];
    private readonly Environment _env = new();

    private readonly bool _termsToo;

    /// <param name="run">The run.</param>
    /// <param name="constants">The constants of the file.</param>
    /// <param name="termsToo">Whether the terms of axioms, definitions and theorems are checked.</param>
    /// <param name="stricter">What the reader found of <see cref="Stricter"/>.</param>
    public Replay(Run run, Dictionary<Name, Constant> constants, bool termsToo = true, string? stricter = null)
    {
        Stricter = stricter;
        _run = run;
        _termsToo = termsToo;
        _t = run.Terms;

        // Unsafe and partial constants are left out, and count as missing where they are used.
        // Up to 4.37 the members of an inductive block are taken all the same.
        _file = constants.Where(p => !p.Value.Skipped).ToDictionary();
        _blocks = run.Rules >= 38 ? _file : constants;
        _remaining = [.. _file.Keys];
        Skipped = constants.Count - _file.Count;
        foreach (Constant c in constants.Values)
        {
            if (c.Skipped)
            {
                Stricter ??= $"'{c.Name}' is unsafe or partial";
            }
        }
    }

    /// <summary>What has been added.</summary>
    public Environment Env => _env;

    /// <summary>How many constants were unsafe or partial.</summary>
    public int Skipped { get; }

    /// <summary>
    /// What Diesis asks of a file and Lean does not, if the file breaks it: every constant comes after those it uses,
    /// none is unsafe or partial, what belongs to a type or a quotient is there in full and stated as it is, a record
    /// holds one family in its order, and the bytes of a string can be written out where <c>String.ofList</c> is declared.
    /// </summary>
    public string? Stricter { get; private set; }

    /// <summary>How many constants have been added.</summary>
    public int Done { get; private set; }

    /// <summary>How many of them were added without a check of their terms.</summary>
    public int Taken { get; private set; }

    /// <summary>The constant at which the replay is.</summary>
    public Name? Current { get; private set; }

    public void All()
    {
        string[] first = _run.Rules >= 38 ? ["String", "ByteArray", "UInt8.ofNat"] : ["String.ofList", "Char.ofNat"];
        foreach (string name in first)
        {
            One(_t.Names.Of(name));
        }

        if (_run.Rules >= 38 && _file.GetValueOrDefault(_t.Names.Of("UInt8.ofNat")) is { } ofNat
            && _file.GetValueOrDefault(_run.Known.StringOfList) is { } ofList && ofNat.Line > ofList.Line)
        {
            Stricter ??= $"'{ofNat.Name}', which writes out the bytes of a string, is declared after '{ofList.Name}'";
        }

        // Those came first with all they use, wherever they stand, and the four quotient constants come together. What such
        // a constant uses is asked when the file comes to it, so that every term is met first where it first stands.
        HashSet<Name> early = [.. _file.Keys.Where(n => !_remaining.Contains(n))];
        _settled.Clear();
        foreach (Constant c in _file.Values)
        {
            One(c.Name);
            if (c is Quotient || early.Contains(c.Name))
            {
                Uses(c);
            }
        }

        // LeanChecker.lean, checkExport, up to 4.37: these three are looked for among what the kernel made.
        foreach (string name in _run.Rules < 38 ? ["Quot.mk", "Quot.lift", "Quot.ind"] : Array.Empty<string>())
        {
            Name of = _t.Names.Of(name);
            if (_blocks.ContainsKey(of) && _env.Find(of) is not Quotient)
            {
                Current = of;
                throw new RefusedException("it has the name of a quotient constant and is none");
            }
        }

        // checkPostponedConstructors and checkPostponedRecursors
        foreach (Constant c in _file.Values)
        {
            Current = c.Name;
            if (c is Constructor or Recursor && _env.Find(c.Name) != c)
            {
                throw new RefusedException($"'{c.Name}' does not belong to any declared type");
            }
        }
    }

    /// <summary>replayConstant: adds one constant after those it uses.</summary>
    public void One(Name name)
    {
        if (!_remaining.Remove(name))
        {
            return;
        }

        System.Runtime.CompilerServices.RuntimeHelpers.EnsureSufficientExecutionStack();
        _pending.Add(name);
        Constant c = _file[name];
        Uses(c);
        if (!_pending.Remove(name))
        {
            return;
        }

        Current = name;
        switch (c)
        {
            case Axiom or Definition:
                AddPlain(c);
                break;
            case Inductive type:
                AddInductive(type);
                break;
            case Quotient:
                AddQuotients(name);
                break;
        }

        _t.Forget();
    }

    /// <summary>replayConstants of getUsedConstantsAsSet, with the types of literals.</summary>
    private void Uses(params ReadOnlySpan<Constant> constants)
    {
        List<Name> used = [];
        HashSet<Expr> seen = [];
        Stack<Expr> open = [];
        foreach (Constant c in constants)
        {
            Push(c.Type);
            Push((c as Definition)?.Value);
            used.AddRange((c as Inductive)?.Constructors ?? []);
        }

        while (open.TryPop(out Expr? e))
        {
            if (e.Kind == ExprKind.Const)
            {
                used.Add(e.Name);
            }
            else if (e.Kind is ExprKind.Nat or ExprKind.String or ExprKind.Bytes)
            {
                used.Add(_t.Names.Of(e.Kind == ExprKind.Bytes ? "ByteArray" : e.Kind.ToString()));
            }

            Push(e.A);
            Push(e.B);
            Push(e.C);
        }

        foreach (Name name in used)
        {
            if (_file.TryGetValue(name, out Constant? c) && c.Line > constants[0].Line)
            {
                Stricter ??= $"'{constants[0].Name}' uses '{name}', which is declared after it";
            }

            One(name);
        }

        // Whoever uses these terms again finds their constants added.
        _settled.UnionWith(seen);

        void Push(Expr? e)
        {
            if (e is not null && !_settled.Contains(e) && seen.Add(e))
            {
                open.Push(e);
            }
        }
    }

    /// <summary>environment.cpp, add_axiom, add_definition, add_theorem, add_opaque.</summary>
    private void AddPlain(Constant c)
    {
        _env.CheckNew(c.Name);
        Block.CheckDistinct(c.Params);
        if (!_termsToo)
        {
            _env.Add(c);
            Done++;
            Taken++;
            return;
        }

        Checker checker = new(_run, _env, c.Params);
        checker.EnsureSort(checker.Check(c.Type));
        if (c is Definition d)
        {
            if (d.IsTheorem && !checker.IsProp(d.Type))
            {
                throw new RefusedException("a theorem whose type is no proposition");
            }

            if (!checker.Equal(checker.Check(d.Value), d.Type))
            {
                throw new RefusedException("the value has not the type given");
            }
        }

        _env.Add(c);
        Done++;
    }

    /// <summary>replayConstant, the case .inductInfo.</summary>
    private void AddInductive(Inductive info)
    {
        if (!info.All.Contains(info.Name))
        {
            throw new RefusedException("it is not listed among its own mutual types");
        }

        Inductive[] types = Array.ConvertAll(info.All, n =>
            _blocks.GetValueOrDefault(n) as Inductive ?? throw new RefusedException($"'{n}', a mutual type of it, is not in the file"));
        foreach (Inductive type in types)
        {
            _remaining.Remove(type.Name);
            _pending.Remove(type.Name);
        }

        Constructor[][] constructors = Array.ConvertAll(types, t => Array.ConvertAll(t.Constructors, n =>
            _blocks.GetValueOrDefault(n) as Constructor ?? throw new RefusedException($"its constructor '{n}' is not in the file")));
        Uses([.. types, .. constructors.SelectMany(c => c)]);
        Current = info.Name;

        // The parameters of the declaration are those of the type the replay came to first.
        Inductive[] declared = Array.ConvertAll(types, t => WithParameters(t, info));
        Nested nested = new(_run, _env, declared, constructors);
        AddMade(nested.Add(), nested);
    }

    private static Inductive WithParameters(Inductive t, Inductive info) => t == info ? t : new Inductive
    {
        Name = t.Name,
        Params = info.Params,
        Type = t.Type,
        NumParams = info.NumParams,
        NumIndices = t.NumIndices,
        All = t.All,
        Constructors = t.Constructors,
        NumNested = t.NumNested,
        IsRecursive = t.IsRecursive,
        IsReflexive = t.IsReflexive,
        IsImpredicative = t.IsImpredicative,
        IsK = t.IsK,
        HasProjections = t.HasProjections,
        HasEta = t.HasEta,
        HasLargeElim = t.HasLargeElim,
    };

    /// <summary>replayConstant, the case .quotInfo.</summary>
    private void AddQuotients(Name name)
    {
        // Up to 4.37 a quotient constant of any name stands for the four, but Quot itself must be there
        // (LeanChecker.lean, the check after the replay).
        string[] four = ["Quot", "Quot.mk", "Quot.lift", "Quot.ind"];
        bool known = four.Any(n => _t.Names.Of(n) == name);
        if (_run.Rules >= 38 ? !known : known && !_file.ContainsKey(_t.Names.Of("Quot")))
        {
            throw new RefusedException(known ? "it is stated without 'Quot'" : "it is not one of the four quotient constants");
        }

        foreach (string n in four)
        {
            _remaining.Remove(_t.Names.Of(n));
            _pending.Remove(_t.Names.Of(n));
        }

        One(_t.Names.Of("Eq"));
        Current = name;
        AddMade(Quotients.Make(_run, _env), null);
        _env.HasQuotients = true;
    }

    /// <summary>Adds what the kernel made. Whatever the file says about the same constants must be the same.</summary>
    private void AddMade(IEnumerable<Constant> made, Nested? nested)
    {
        Constant[] all = [.. made];
        for (int i = 0; i < all.Length; i++)
        {
            Constant c = all[i];
            _env.CheckNew(c.Name);

            // Up to 4.37 nothing is compared that the file says about the type itself. It is made anew.
            if (!_file.TryGetValue(c.Name, out Constant? stated))
            {
                Stricter ??= $"'{c.Name}' is not in the file";
            }
            else if (_run.Rules < 38 && c is Inductive)
            {
                Stricter ??= Comparison.Differs(stated, c) is string what ? $"'{c.Name}' differs in {what} from what its declaration gives" : null;
            }
            else
            {
                Current = c.Name;
                Comparison.MustMatch(_t.Levels, stated, c, nested is { TookBindersForEqual: true },
                    nested is { PutUniversesIn: true });
                all[i] = stated;
            }
        }

        foreach (Constant c in all)
        {
            _env.Add(c is Inductive || _file.ContainsKey(c.Name) ? c : Kept(c));
            Done++;
        }
    }

    private Constant Kept(Constant c) => c switch
    {
        Recursor r => new Recursor
        {
            Name = r.Name,
            Params = r.Params,
            Type = _t.Keep(r.Type),
            All = r.All,
            NumParams = r.NumParams,
            NumIndices = r.NumIndices,
            NumMotives = r.NumMotives,
            NumMinors = r.NumMinors,
            Rules = Array.ConvertAll(r.Rules, x => x with { Value = _t.Keep(x.Value) }),
            IsK = r.IsK,
        },
        Constructor => _blocks[c.Name],
        Quotient => c,
        _ => throw new CannotFinishException($"'{c.Name}' was made and is not in the file"),
    };
}

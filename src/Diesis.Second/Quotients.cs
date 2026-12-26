// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Linq;

namespace Diesis.Second;

/// <summary>The four constants of the quotient type (kernel/quot.cpp).</summary>
internal static class Quotients
{
    /// <summary>environment::add_quot.</summary>
    public static Quotient[] Make(Run run, Environment env)
    {
        Terms t = run.Terms;
        Names n = t.Names;
        CheckEq(t, env);

        Name uName = n.Of("u"), vName = n.Of("v");
        Level u = t.Levels.Param(uName), v = t.Levels.Param(vName);
        Expr prop = t.Sort(t.Levels.Zero);
        Expr alpha = t.FVar(t.Sort(u)), r = t.FVar(t.Pi(alpha, t.Pi(alpha, prop)));
        Expr a = t.FVar(alpha), b = t.FVar(alpha);
        Expr quot = t.App(t.Const("Quot", u), alpha, r);

        // Quot.{u} {α : Sort u} (r : α → α → Prop) : Sort (max 1 u), up to 4.37 Sort u
        Expr type = t.Pi([alpha, r], t.Sort(run.Rules >= 38 ? t.Levels.Max(t.Levels.One, u) : u));

        // Quot.mk.{u} {α : Sort u} (r : α → α → Prop) (a : α) : Quot r
        Expr mk = t.Pi([alpha, r, a], quot);

        // Quot.lift.{u, v} {α} {r} {β : Sort v} (f : α → β) : (∀ a b, r a b → f a = f b) → Quot r → β
        Expr beta = t.FVar(t.Sort(v)), f = t.FVar(t.Pi(alpha, beta));
        Expr same = t.App(t.Const("Eq", v), beta, t.App(f, a), t.App(f, b));
        Expr respects = t.Pi([a, b], t.Pi(t.App(r, a, b), same));
        Expr lift = t.Pi([alpha, r, beta, f], t.Pi(respects, t.Pi(quot, beta)));

        // Quot.ind.{u} {α} {r} {β : Quot r → Prop} (mk : ∀ a, β (Quot.mk r a)) : ∀ q, β q
        Expr motive = t.FVar(t.Pi(quot, prop)), q = t.FVar(quot);
        Expr all = t.Pi([a], t.App(motive, t.App(t.Const("Quot.mk", u), alpha, r, a)));
        Expr ind = t.Pi([alpha, r, motive], t.Pi(all, t.Pi([q], t.App(motive, q))));

        return
        [
            new() { Name = n.Of("Quot"), Params = [uName], Type = t.Keep(type), Role = "type" },
            new() { Name = n.Of("Quot.mk"), Params = [uName], Type = t.Keep(mk), Role = "ctor" },
            new() { Name = n.Of("Quot.lift"), Params = [uName, vName], Type = t.Keep(lift), Role = "lift" },
            new() { Name = n.Of("Quot.ind"), Params = [uName], Type = t.Keep(ind), Role = "ind" },
        ];
    }

    /// <summary>check_eq_type: the types above mention <c>Eq</c>, which must be equality.</summary>
    private static void CheckEq(Terms t, Environment env)
    {
        if (env.Get(t.Names.Of("Eq")) is not Inductive { Params: [Name p], Constructors: [Name refl] } eq)
        {
            throw new RefusedException("quotients need 'Eq' with one universe parameter and one constructor");
        }

        Constant c = env.Get(refl);
        Expr alpha = t.FVar(t.Sort(t.Levels.Param(p)));
        Expr type = t.Pi([alpha], t.Pi(alpha, t.Pi(alpha, t.Sort(t.Levels.Zero))));
        Expr a = t.FVar(alpha);
        Expr made = t.Pi([alpha, a], t.App(t.Const(eq.Name, t.Levels.Param(p)), alpha, a, a));
        if (eq.Type != type || c.Type != made || !c.Params.SequenceEqual(eq.Params))
        {
            throw new RefusedException("quotients need 'Eq' and its constructor with the types they have in Lean");
        }
    }
}

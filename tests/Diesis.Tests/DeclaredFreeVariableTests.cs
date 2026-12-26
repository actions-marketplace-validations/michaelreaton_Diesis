// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// No declared term names a free variable. The check of an application under other variables rests
/// on that without looking (proofs/reuse), so every way for a declaration into the kernel refuses one.
/// </summary>
public sealed class DeclaredFreeVariableTests
{
    private readonly NameTable _names = new();
    private readonly LevelArena _levels = new();
    private readonly ExprArena _a;
    private readonly TypeChecker _tc;

    public DeclaredFreeVariableTests()
    {
        _a = new ExprArena(_levels);
        _tc = new TypeChecker(new Env(), _a) { UseValueChecker = true, MotiveUniverse = N("u") };
        _tc.AddDeclaration(ConstantKind.Axiom, N("A"), [], Type, null);
        _tc.AddDeclaration(ConstantKind.Axiom, N("a"), [], C("A"), null);
    }

    private NameId N(string name) => _names.FromParts(name);
    private ExprId C(string name) => _a.Const(N(name), ReadOnlySpan<LevelId>.Empty);
    private ExprId Type => _a.Sort(_levels.Literal(1));

    // Inside a term, so that a look at its root alone would miss it.
    private ExprId Hidden(ExprId type, ExprId rest) => _a.App(_a.Lam(N("x"), type, rest), _a.FVar(0));

    private static void Refuses(Action admit)
        => Assert.Contains("free variable", Assert.Throws<TypeCheckException>(admit).Message, StringComparison.Ordinal);

    public enum Way
    {
        Check,
        Register,
        Preverified,
        Vouched,
    }

    private void Admit(Way way, ConstantKind kind, ExprId type, ExprId? value)
    {
        NameId name = N("new");
        switch (way)
        {
            case Way.Check: _tc.AddDeclaration(kind, name, [], type, value); break;
            case Way.Register: _tc.Register(kind, name, [], type, value); break;
            case Way.Preverified: _tc.AdmitPreverified(kind, name, [], type, value, ReducibilityKind.Regular, null); break;
            default: _tc.AdmitVouched(kind, name, [], type, value, ReducibilityKind.Regular, null); break;
        }
    }

    [Theory]
    [InlineData(Way.Check)]
    [InlineData(Way.Register)]
    [InlineData(Way.Preverified)]
    [InlineData(Way.Vouched)]
    public void A_constant_that_names_a_free_variable_is_refused(Way way)
    {
        ExprId type = Hidden(C("A"), C("A")), value = Hidden(C("A"), C("a"));
        Refuses(() => Admit(way, ConstantKind.Axiom, type, null));
        Refuses(() => Admit(way, ConstantKind.Definition, type, C("a")));
        foreach (ConstantKind kind in (ConstantKind[])[ConstantKind.Definition, ConstantKind.Theorem, ConstantKind.Opaque])
            Refuses(() => Admit(way, kind, C("A"), value));

        // The same declaration without the variable goes in, so nothing else was refused above.
        Admit(way, ConstantKind.Definition, C("A"), C("a"));
    }

    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    public void An_inductive_type_that_names_a_free_variable_is_refused(int members)
    {
        // The last member is the one that varies. Types declared together go a way of their own.
        void Add(ExprId type, ExprId field)
        {
            var decls = new InductiveDecl[members];
            var recursors = new NameId[members];
            for (int i = 0; i < members; i++)
            {
                NameId name = N("T" + i);
                bool last = i == members - 1;
                ExprId constructor = _a.Forall(N("x"), last ? field : C("A"), C("T" + i));
                decls[i] = new(name, [], last ? type : Type, 0, 0, [new ConstructorDecl(_names.Str(name, "mk"), constructor)]);
                recursors[i] = _names.Str(name, "rec");
            }
            if (members == 1) _tc.AddInductive(decls[0], recursors[0]);
            else _tc.AddInductiveFamily(decls, recursors);
        }

        Refuses(() => Add(Hidden(C("A"), Type), C("A")));
        Refuses(() => Add(Type, Hidden(C("A"), C("A"))));
        Add(Type, C("A"));
    }
}

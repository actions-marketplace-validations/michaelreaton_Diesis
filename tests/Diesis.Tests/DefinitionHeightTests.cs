// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The height of a definition is one more than the largest among the constants of its type and its value,
/// unless the file states it. It decides which of two definitions unfolds first.
/// </summary>
public sealed class DefinitionHeightTests
{
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_definition_stands_above_what_its_type_and_its_value_name(bool useValueChecker)
    {
        var names = new NameTable();
        var levels = new LevelArena();
        var a = new ExprArena(levels);
        var tc = new TypeChecker(new Env(), a) { UseValueChecker = useValueChecker };
        ExprId type = a.Sort(levels.Literal(1));
        ConstantInfo Add(ConstantKind kind, string name, ExprId of, ExprId? value,
            ReducibilityKind reducibility = ReducibilityKind.Regular, uint? stated = null)
            => tc.AddDeclaration(kind, names.FromParts(name), [], of, value, reducibility, stated);
        ExprId C(string name) => a.Const(names.FromParts(name), []);

        Assert.Equal(0u, Add(ConstantKind.Axiom, "A", type, null).Height);
        Assert.Equal(0u, Add(ConstantKind.Axiom, "x", C("A"), null).Height);
        Assert.Equal(1u, Add(ConstantKind.Definition, "d1", C("A"), C("x")).Height);
        Assert.Equal(2u, Add(ConstantKind.Definition, "d2", C("A"), C("d1")).Height);
        Assert.Equal(3u, Add(ConstantKind.Definition, "d3", C("A"), C("d2")).Height);
        // The type alone can be what stands highest.
        Assert.Equal(1u, Add(ConstantKind.Definition, "T1", type, C("A")).Height);
        Assert.Equal(2u, Add(ConstantKind.Definition, "T2", type, C("T1")).Height);
        Assert.Equal(3u, Add(ConstantKind.Definition, "y", C("T2"), C("x")).Height);
        Assert.Equal(7u, Add(ConstantKind.Definition, "stated", C("A"), C("d3"), stated: 7).Height);
        Assert.Equal(0u, Add(ConstantKind.Definition, "zero", C("A"), C("d3"), stated: 0).Height);
        Assert.Equal(0u, Add(ConstantKind.Definition, "short", C("A"), C("d3"), ReducibilityKind.Abbrev).Height);
        Assert.Equal(0u, Add(ConstantKind.Opaque, "opaque", C("A"), C("d3")).Height);
    }
}

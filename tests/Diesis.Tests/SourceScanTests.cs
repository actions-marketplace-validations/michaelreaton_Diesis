// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Linq;
using Diesis.Cli.Project;
using Xunit;

namespace Diesis.Tests;

/// <summary>Which words in a source file state a theorem, and at which place.</summary>
public sealed class SourceScanTests
{
    [Theory]
    [InlineData("theorem one : A := a", "1:0 one")]
    [InlineData("lemma one : A := a", "1:0 one")]
    [InlineData("@[simp] protected theorem N.one : A := a", "1:18 N.one")]
    [InlineData("\n  private theorem\n    one : A := a", "2:10 one")]
    [InlineData("theorem /- why -/ one : A := a", "1:0 one")]
    [InlineData("theorem «a b».«c» : A := a", "1:0 «a b».«c»")]
    [InlineData("theorem x₁' (n : ℕ) : A := a", "1:0 x₁'")]
    [InlineData("theorem one : A := a theorem two : B := b", "1:0 one, 1:21 two")]
    [InlineData("def 𝔸 := 1; theorem one : A := a", "1:12 one")]
    [InlineData("theorem _root_.N.one : A := a", "1:0 _root_.N.one")]
    [InlineData("theorem one.{u} : A := a", "1:0 one")]
    [InlineData("macro \"m\" : command => `(theorem one : A := a) theorem two : B := b", "1:47 two")]
    [InlineData("theorem a : A := a lemma b", "1:0 a, 1:19 b?")]
    [InlineData("@[simp] lemma a : A := a", "1:8 a")]
    [InlineData("  add lemma kind\n  lemma b", "1:6 kind?, 2:2 b")]
    [InlineData("def a := `(b theorem one : A := a", "1:13 one")]
    public void Finds_what_is_stated(string source, string expected) => Assert.Equal(expected, Scan(source));

    [Theory]
    [InlineData("-- theorem one : A := a")]
    [InlineData("/- theorem one : /- theorem two -/ theorem three -/")]
    [InlineData("def text := \"theorem one : \\\" theorem two\"")]
    [InlineData("def text := r#\"theorem \"one\" : A\"#")]
    [InlineData("def quote := '\"' /- theorem one : \" -/")]
    [InlineData("def my_theorem := `theorem")]
    [InlineData("def x.theorem := 1")]
    [InlineData("syntax \"theorem\" : command")]
    [InlineData("def f' := g'theorem")]
    [InlineData("<div> loading theorem in the file </div>")]
    [InlineData("macro \"m\" : command => `(theorem one : (A) := \")\" /- ) -/ theorem two : A := ')')")]
    public void Leaves_out_what_only_looks_like_it(string source) => Assert.Equal("", Scan(source));

    [Fact]
    public void Counts_the_examples()
    {
        SourceScan.Theorems("example : A := a\n-- example\nexample := b\ndef example' := 1", out int examples);
        Assert.Equal(2, examples);
    }

    private static string Scan(string source)
        => string.Join(", ", SourceScan.Theorems(source, out _).Select(theorem => $"{theorem.Line}:{theorem.Column} {theorem.Name}{(theorem.IsCertain ? "" : "?")}"));
}

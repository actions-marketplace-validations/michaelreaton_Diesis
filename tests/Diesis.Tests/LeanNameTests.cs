// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using Diesis.Cli;
using Xunit;

namespace Diesis.Tests;

/// <summary>The text of a name in a report is that of no other name, and reads back as the same one.</summary>
public sealed class LeanNameTests
{
    [Theory]
    [InlineData("«x.y».«w.z»", "x.y", "w.z")]
    [InlineData("«x.y»».«w.z»", "x.y».«w.z")]
    [InlineData("«»»»", "»")]
    [InlineData("«»", "")]
    [InlineData("a.«12».«».b", "a", "12", "", "b")]
    public void Texts_are_these(string text, params string[] parts)
    {
        var names = new NameTable();
        NameId name = names.FromParts(parts);
        Assert.Equal(text, LeanName.Format(names, name));
        Assert.True(LeanName.TryParse(names, text, out NameId again));
        Assert.Equal(name, again);
    }

    [Fact]
    public void No_two_names_have_one_text()
    {
        var random = new Random(5);
        var names = new NameTable();
        var byText = new Dictionary<string, NameId>();
        for (int i = 0; i < 40_000; i++)
        {
            NameId name = NameId.Anonymous;
            for (int parts = random.Next(1, 4); parts > 0; parts--)
            {
                if (random.Next(5) == 0)
                {
                    name = names.Num(name, (long)random.Next(3));
                    continue;
                }
                char[] part = new char[random.Next(0, 5)];
                for (int c = 0; c < part.Length; c++) part[c] = "a1.«»"[random.Next(5)];
                name = names.Str(name, new string(part));
            }
            string text = LeanName.Format(names, name);
            Assert.True(LeanName.TryParse(names, text, out NameId again) && again == name, text);
            Assert.Equal(name, byText.TryGetValue(text, out NameId known) ? known : byText[text] = name);
        }
        Assert.True(byText.Count > 10_000);
    }
}

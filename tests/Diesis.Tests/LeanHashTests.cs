// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.IO;
using Diesis.Load.Compiled;
using Xunit;

namespace Diesis.Tests;

/// <summary>A file is hashed piece by piece. That must give what its whole content gives, wherever a piece ends.</summary>
public sealed class LeanHashTests
{
    [Theory]
    [InlineData(0)]
    [InlineData(1)]
    [InlineData(7)]
    [InlineData(8)]
    [InlineData((1 << 16) - 1)]
    [InlineData(1 << 16)]
    [InlineData((1 << 16) + 1)]
    [InlineData((1 << 17) + 13)]
    public void A_file_read_in_pieces_has_the_hash_of_its_whole_content(int length)
    {
        var content = new byte[length];
        new Random(length).NextBytes(content);
        string path = Path.GetTempFileName();
        try
        {
            File.WriteAllBytes(path, content);
            Assert.Equal(LeanHash.OfFile(content), LeanHash.OfFile(path));
        }
        finally
        {
            File.Delete(path);
        }
    }

    [Fact]
    public void A_part_that_is_not_the_last_one_ends_with_a_whole_word() =>
        Assert.Throws<ArgumentException>(() => LeanHash.Next(LeanHash.Begin(20), new byte[12]));
}

// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Linq;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>A library gives its memory back when it is closed, and what stands there later is anything. So whoever still reads has to hear of it.</summary>
public class ClosedLibraryTests
{
    private static readonly string Samples = CompiledCodeSupport.Samples(true);

    [Fact]
    public void Nothing_is_read_from_a_library_that_is_closed()
    {
        CodeAssembly code;
        CilMethod method;
        int address;
        using (CodeLibrary library = CodeLibrary.Beside(Samples))
        {
            code = library.Open(Samples);
            method = Assert.Single(CodeModels.Find(code, "Diesis.Samples.Integers.Midpoint"));
            address = method.Address;
            Assert.NotEmpty(method.ParameterNames());
        }

        Func<object?>[] reads =
        [
            () => code.Metadata, () => code.BodyAt(address), () => code.DataAt(address, 1).Length, () => code.NameOf(code.Metadata.TypeDefinitions.First()),
            () => method.Address, () => method.DeclaringType, () => method.Implementation, () => method.IsVirtual, () => method.IsAbstract, () => method.IsFinal, () => method.IsPrivate,
            () => method.IsForDerivedClasses, () => method.IsMadeByCompiler, () => method.IsIntrinsic, () => method.ParameterNames(),
        ];
        Assert.All(reads, static read => Assert.Throws<ObjectDisposedException>(read));

        // What a message says of a method is there all the same.
        Assert.Equal("Diesis.Samples.Integers.Midpoint(int, int)", method.Display);
        Assert.False(method.IsConstructor || method.IsStaticConstructor);
    }

    [Fact]
    public void A_file_that_was_opened_twice_is_closed_twice()
    {
        CodeAssembly[] both;
        using (CodeLibrary library = CodeLibrary.Beside(Samples)) both = [library.Open(Samples), library.Open(Samples)];
        Assert.NotSame(both[0], both[1]);
        Assert.All(both, static code => Assert.Throws<ObjectDisposedException>(() => code.Metadata));
    }
}

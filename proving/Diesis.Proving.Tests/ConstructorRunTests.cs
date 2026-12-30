// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Runtime.CompilerServices;
using System.Threading;
using Xunit;
using Xunit.Abstractions;

namespace Diesis.Proving.Tests;

/// <summary>What is known about static constructors without running them, against what .NET has when it has run them.</summary>
public class ConstructorRunTests(ITestOutputHelper output)
{
    /// <summary>The libraries of the running .NET have hundreds of static constructors that nobody wrote for this test.</summary>
    [Theory]
    [InlineData("System.Private.CoreLib", 100, 150)]
    [InlineData("System.Private.Xml", 40, 40)]
    [InlineData("System.Text.RegularExpressions", 5, 0)]
    [InlineData("System.Text.Json", 5, 1)]
    [InlineData("System.Collections.Immutable", 5, 0)]
    public void The_static_fields_of_a_library_of_NET_have_the_values_that_were_calculated(string name, int leastTypes, int leastFields)
    {
        Assembly real = Assembly.Load(name);
        string path = real.Location;
        int types = 0, same = 0;
        List<string> wrong = [];
        Exception? failure = null;
        // Constructors that call each other in depth can need more than the stack of a test.
        var thread = new Thread(() =>
        {
            try
            {
                using CodeLibrary library = CodeLibrary.Beside(path);
                CodeAssembly assembly = library.Open(path);
                foreach (TypeDefinitionHandle type in assembly.Metadata.TypeDefinitions) Compare(library, assembly, type);
            }
            catch (Exception problem)
            {
                failure = problem;
            }
        }, maxStackSize: 256 << 20);
        thread.Start();
        thread.Join();
        if (failure is not null) System.Runtime.ExceptionServices.ExceptionDispatchInfo.Throw(failure);
        output.WriteLine($"{name}: {types} static constructors followed to their end, {same} fields with a value, {wrong.Count} of them with another one in .NET");
        Assert.True(wrong.Count == 0, string.Join("\n", wrong));
        Assert.True(types >= leastTypes && same >= leastFields, $"only {types} types with {same} fields");

        void Compare(CodeLibrary library, CodeAssembly assembly, TypeDefinitionHandle type)
        {
            MetadataReader metadata = assembly.Metadata;
            TypeDefinition definition = metadata.GetTypeDefinition(type);
            if (definition.GetGenericParameters().Count > 0 || !definition.GetMethods().Any(m => metadata.StringComparer.Equals(metadata.GetMethodDefinition(m).Name, ".cctor"))) return;
            ConstructorRun run;
            try
            {
                run = library.StaticFields.RunOf(assembly, type, []);
            }
            catch (NotModeledException)
            {
                return;
            }
            types++;
            foreach (FieldDefinitionHandle handle in definition.GetFields())
            {
                FieldAttributes attributes = metadata.GetFieldDefinition(handle).Attributes;
                // One that can change may have been changed since then.
                if ((attributes & (FieldAttributes.Static | FieldAttributes.Literal | FieldAttributes.InitOnly)) != (FieldAttributes.Static | FieldAttributes.InitOnly)) continue;
                ModelValue? known;
                try
                {
                    known = run.ModelOf(handle);
                }
                catch (NotModeledException)
                {
                    continue;
                }
                if (known is null || (known.Type.Kind == ModelTypeKind.Array && !library.StaticFields.IsOnlyRead(assembly, handle, isMadeByRun: true, isDeep: true))) continue;
                FieldInfo field = real.ManifestModule.ResolveField(MetadataTokens.GetToken(handle))!;
                RuntimeHelpers.RunClassConstructor(field.DeclaringType!.TypeHandle);
                ModelValue there = CompiledCodeSupport.ValueOf(library.StaticFields.Values, known.Type, field.GetValue(null));
                if (AreSame(ModelRunner.OfConstant(known), ModelRunner.OfConstant(there))) same++;
                else wrong.Add($"{assembly.NameOf(type)}.{field.Name}: {ModelRunner.OfConstant(known)}, and in .NET {field.GetValue(null)}");
            }
        }
    }

    private static bool AreSame(object one, object other) => (one, other) switch
    {
        (object[] all, object[] others) => all.Length == others.Length && all.Zip(others).All(static p => AreSame(p.First, p.Second)),
        // Zero and minus zero are two numbers, and so are 1 and 1.0 of the type decimal.
        (double a, double b) => BitConverter.DoubleToInt64Bits(a) == BitConverter.DoubleToInt64Bits(b),
        (decimal a, decimal b) => decimal.GetBits(a).SequenceEqual(decimal.GetBits(b)),
        _ => one.Equals(other),
    };
}

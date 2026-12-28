// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Linq;
using System.Net;
using System.Reflection;
using System.Runtime.CompilerServices;
using Diesis.Cli;
using Xunit;

namespace System
{
    /// <summary>Has the name of the class in which each assembly of .NET keeps its error texts, and is none: it can throw.</summary>
    internal static class SR
    {
        public static string Checked(int number) => number < 0 ? throw new OverflowException() : "a text";
    }
}

namespace Diesis.Proving.Tests
{
    /// <summary>Methods that call .NET where it throws with a text of its own. They are read in their compiled form.</summary>
    internal static class ProposedMessages
    {
        public enum Side { Left, Right }

        /// <summary>The check of the number is in System.Net.Primitives, which has its texts in its own resource file.</summary>
        public static int PortOf(int port) => new DnsEndPoint("localhost", port).Port;

        /// <summary>Wrong: a port has 16 bits.</summary>
        public static bool EveryNumberIsAPort(int port) => new DnsEndPoint("localhost", port).Port == port;

        public static bool SixteenBitsAreAPort(int port) => (uint)port > 65535 || new DnsEndPoint("localhost", port).Port == port;

        public static int WithOwnText(int number) => throw new InvalidOperationException(SR.Checked(number));

        public static int KindsWithReferences(int number)
            => (RuntimeHelpers.IsReferenceOrContainsReferences<int>() ? 1 : 0) + (RuntimeHelpers.IsReferenceOrContainsReferences<char>() ? 2 : 0) + (RuntimeHelpers.IsReferenceOrContainsReferences<Side>() ? 4 : 0)
                + (RuntimeHelpers.IsReferenceOrContainsReferences<nint>() ? 8 : 0) + (RuntimeHelpers.IsReferenceOrContainsReferences<double>() ? 16 : 0) + (RuntimeHelpers.IsReferenceOrContainsReferences<string>() ? 32 : 0)
                + (RuntimeHelpers.IsReferenceOrContainsReferences<object>() ? 64 : 0) + (RuntimeHelpers.IsReferenceOrContainsReferences<int[]>() ? 128 : 0) + number;

        public static bool OfAStruct() => RuntimeHelpers.IsReferenceOrContainsReferences<(int, string)>();
    }

    /// <summary>The error texts of .NET, which have no place in a model, and the question what kind of type a generic method is used for.</summary>
    public class MessageTests
    {
        private static readonly string Here = typeof(ProposedMessages).Assembly.Location;

        [Theory]
        [InlineData(nameof(ProposedMessages.PortOf), 2)]
        [InlineData(nameof(ProposedMessages.WithOwnText), 2)]
        [InlineData(nameof(ProposedMessages.KindsWithReferences), 0)]
        public void A_model_ends_as_the_method_does(string method, int kindsOfException)
        {
            CodeModels models = CompiledCodeTests.ModelsOf(Here, $"{typeof(ProposedMessages).FullName}.{method}");
            var runner = new ModelRunner(models);
            MethodModel model = models.Methods.Single(m => m.Model.Method.Name == method).Model;
            MethodBase compiled = typeof(ProposedMessages).GetMethod(method)!;
            var exceptions = new System.Collections.Generic.HashSet<string>();
            foreach (int number in (int[])[int.MinValue, -65536, -1, 0, 1, 80, 65534, 65535, 65536, 65537, 1 << 20, int.MaxValue])
            {
                (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, [number], static place => Assert.Fail(place));
                Assert.True(runner.Agrees(model, given, result, exception, out string ends), $"{number}: the model {ends}, the method {exception ?? "returns"}");
                if (exception is not null) exceptions.Add(exception);
            }
            Assert.Equal(kindsOfException == 0, exceptions.Count == 0);
            if (method == nameof(ProposedMessages.WithOwnText)) Assert.Equal(kindsOfException, exceptions.Count);
        }

        [Fact]
        public void A_struct_has_no_answer_yet()
        {
            using CodeLibrary library = CodeLibrary.Beside(Here);
            CilMethod found = Assert.Single(CodeModels.Find(library.Open(Here), $"{typeof(ProposedMessages).FullName}.{nameof(ProposedMessages.OfAStruct)}"));
            Assert.Equal("a method that the runtime replaces", Assert.Throws<NotModeledException>(() => new CodeModels().Add(found)).Construct);
        }

        /// <summary>Nobody can say anything about such a text, so a method that gives one back is refused by name. Only a caller that throws with it has a model.</summary>
        [Fact]
        public void A_method_that_gives_back_such_a_text_is_refused_by_name()
        {
            string path = typeof(DnsEndPoint).Assembly.Location;
            using CodeLibrary library = CodeLibrary.Beside(path);
            CodeAssembly assembly = library.Open(path);
            CilMethod[] texts = [.. assembly.Metadata.TypeDefinitions.SelectMany(t => CilMethod.OfType(assembly, t)).Where(static m => m.TypeName == "System.SR" && m.Name.StartsWith("get_", StringComparison.Ordinal) && m.Signature.ReturnType.Text == "string")];
            Assert.NotEmpty(texts);
            Assert.All(texts, static text => Assert.Equal("a text that is not known", Assert.Throws<NotModeledException>(() => new CodeModels().Add(text)).Construct));
        }

        /// <summary>
        /// Helpers in these types take one text from the resource files and another from their own code. Together they are a text of which nothing is known: each method has a model or is refused by
        /// name, and none ends with an error of the translator.
        /// </summary>
        [Fact]
        public void A_text_that_is_known_on_one_way_only_is_no_error()
        {
            string path = typeof(object).Assembly.Location;
            using CodeLibrary library = CodeLibrary.Beside(path);
            CodeAssembly assembly = library.Open(path);
            int models = 0, refused = 0;
            foreach (CilMethod method in assembly.Metadata.TypeDefinitions.SelectMany(t => CilMethod.OfType(assembly, t))
                .Where(static m => m.TypeName is "System.ParseNumbers" or "System.Text.Rune" or "System.Text.UTF8Encoding" or "System.Buffers.Text.Utf8Parser" && m.Address != 0))
            {
                try
                {
                    new CodeModels().Add(method);
                    models++;
                }
                catch (NotModeledException)
                {
                    refused++;
                }
            }
            Assert.True(models > 20 && refused > 20, $"{models} models, {refused} refused");
            Assert.NotEmpty(CodeModels.Find(assembly, "System.ParseNumbers.GrabInts").Select(static m => new CodeModels().AddWithCondition(m)));
        }

        [Fact]
        public void A_claim_that_forgets_the_check_gets_an_example()
        {
            (int exit, string text) = ProposeTests.Propose($"{typeof(ProposedMessages).FullName}.{nameof(ProposedMessages.EveryNumberIsAPort)}");
            Assert.Equal(CheckExport.ExitRejected, exit);
            Assert.Contains("throws System.ArgumentOutOfRangeException", text, StringComparison.Ordinal);
            Assert.Equal(CheckExport.ExitAccepted, ProposeTests.Propose($"{typeof(ProposedMessages).FullName}.{nameof(ProposedMessages.SixteenBitsAreAPort)}").Exit);
        }

        [Theory]
        [InlineData("System.ArgumentException")]
        [InlineData("System.ArgumentOutOfRangeException")]
        [InlineData("System.BadImageFormatException")]
        [InlineData("System.Globalization.CultureNotFoundException")]
        [InlineData("System.IO.FileNotFoundException")]
        [InlineData("System.TypeLoadException")]
        public void Storing_an_unknown_error_text_in_a_field_is_refused_by_name(string exceptionType)
        {
            string path = typeof(object).Assembly.Location;
            using CodeLibrary library = CodeLibrary.Beside(path);
            CilMethod getter = Assert.Single(CodeModels.Find(library.Open(path), $"{exceptionType}.get_Message"));
            Assert.Equal("a text that is not known", Assert.Throws<NotModeledException>(() => new CodeModels().Add(getter)).Construct);
        }
    }
}

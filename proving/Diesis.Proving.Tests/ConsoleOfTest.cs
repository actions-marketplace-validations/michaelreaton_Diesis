// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.IO;
using System.Text;
using System.Threading;

namespace Diesis.Proving.Tests;

/// <summary>
/// Reads what one test writes to the console, and nothing of what the tests beside it write. There is one console for the whole process, so it is replaced once by a writer
/// that asks to which test the caller belongs. Threads and tasks belong to the test that started them.
/// </summary>
internal sealed class ConsoleOfTest : TextWriter
{
    private static readonly AsyncLocal<TextWriter?> OutOfTest = new(), ErrorOfTest = new();
    private readonly AsyncLocal<TextWriter?> _ofTest;
    private readonly TextWriter _otherwise;

    static ConsoleOfTest()
    {
        Console.SetOut(new ConsoleOfTest(OutOfTest, Console.Out));
        Console.SetError(new ConsoleOfTest(ErrorOfTest, Console.Error));
    }

    private ConsoleOfTest(AsyncLocal<TextWriter?> ofTest, TextWriter otherwise) => (_ofTest, _otherwise) = (ofTest, otherwise);

    public override Encoding Encoding => _otherwise.Encoding;

    private TextWriter Now => _ofTest.Value ?? _otherwise;

    /// <summary>Runs a command. Its errors go to <paramref name="error"/>, and so does the rest when <paramref name="both"/> is true.</summary>
    public static int Run(Func<int> command, TextWriter error, bool both)
    {
        TextWriter shared = Synchronized(error);
        (TextWriter? output, TextWriter? before) = (OutOfTest.Value, ErrorOfTest.Value);
        ErrorOfTest.Value = shared;
        if (both) OutOfTest.Value = shared;
        try
        {
            return command();
        }
        finally
        {
            (OutOfTest.Value, ErrorOfTest.Value) = (output, before);
        }
    }

    public override void Write(char value) => Now.Write(value);

    public override void Write(string? value) => Now.Write(value);

    public override void Write(char[] buffer, int index, int count) => Now.Write(buffer, index, count);

    public override void Flush() => Now.Flush();
}

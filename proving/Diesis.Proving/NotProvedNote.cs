// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.IO;
using System.Security.Cryptography;
using System.Text;
using System.Threading;
using Diesis.Cli.Compare;

namespace Diesis.Proving;

/// <summary>Says that an old test has run where a proof should have been, also when that test passes.</summary>
/// <remarks>
/// The common runners show nothing that a passing test has written, neither to the console nor to its errors. So the note is also a file, and
/// <c>build/Diesis.Proving.targets</c> makes a warning of each after <c>dotnet test</c>. A test program that runs itself has no target behind it, so <c>build/NotProvedWarning.cs</c> in it shows those of its own
/// process.
/// </remarks>
internal static class NotProvedNote
{
    /// <summary>The folder beside the program. The build file has the same name.</summary>
    public const string Folder = "diesis-not-proved";

    /// <summary>What the notes of this process are kept under, all of them in one array of texts. The file that shows them has the same name.</summary>
    public const string Data = "Diesis.Proving.NotProved";

    private static readonly Lock s_writing = new();

    /// <summary>Comes before the old test, so that it is there even if that test never ends.</summary>
    /// <exception cref="IOException">The file could not be written. A claim without a proof and without a note would look like a proof.</exception>
    public static void Write(string theorem, string test, string reason)
    {
        string note = SafeText.Of($"NOT PROVED: {theorem} is not proved for this code, and the old test ran instead, in {test}. {reason.Split('\n')[0].Trim()}");
        Console.Out.WriteLine(note);
        string folder = Path.Combine(AppContext.BaseDirectory, Folder);
        string name = Convert.ToHexStringLower(SHA256.HashData(Encoding.UTF8.GetBytes(note)).AsSpan(0, 16)) + ".txt";
        try
        {
            lock (s_writing)
            {
                AppDomain.CurrentDomain.SetData(Data, (string[])[.. AppDomain.CurrentDomain.GetData(Data) as string[] ?? [], note]);
                Directory.CreateDirectory(folder);
                File.WriteAllText(Path.Combine(folder, name), note + "\n");
            }
        }
        catch (UnauthorizedAccessException problem)
        {
            throw new IOException(problem.Message, problem);
        }
    }
}

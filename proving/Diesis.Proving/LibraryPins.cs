// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.IO.Compression;
using System.Reflection;
using Diesis.Cli;

namespace Diesis.Proving;

/// <summary>
/// What the constants that models are written with are in each version of Lean: the fingerprint of each
/// declaration, which covers everything it means.
/// </summary>
/// <remarks>
/// A proof file brings its own definitions. Without this table, one with another <c>BitVec.add</c> would speak about other
/// methods than ours. <c>proving/scripts/compiled-code-library.sh</c> writes the table from Lean.
/// </remarks>
internal static class LibraryPins
{
    public const string Resource = "library-pins.txt";

    /// <summary>The names of the definitions and types in Lean's own library, of all versions together, one on each line.</summary>
    public const string NamesResource = "library-names.txt.gz";

    private static readonly Lazy<HashSet<string>> LeanNames = new(static () =>
    {
        using Stream stream = Assembly.GetExecutingAssembly().GetManifestResourceStream(NamesResource)
            ?? throw new InvalidOperationException("The list of Lean's names is missing from this build.");
        using var reader = new StreamReader(new GZipStream(stream, CompressionMode.Decompress));
        var names = new HashSet<string>();
        while (reader.ReadLine() is { } name) names.Add(name);
        return names;
    });

    /// <summary>
    /// Whether Lean's library has a definition of this name. Only for what a person is shown: a file can define the
    /// name in its own way, and then the fingerprint of a statement that uses it is another one.
    /// </summary>
    public static bool ComesWithLean(string name) => LeanNames.Value.Contains(name);

    /// <summary>The fingerprints for a version, by name, or null when this version is not in the table.</summary>
    public static IReadOnlyDictionary<string, Fingerprint>? For(string leanVersion)
    {
        using Stream stream = Assembly.GetExecutingAssembly().GetManifestResourceStream(Resource)
            ?? throw new InvalidOperationException("The table of library fingerprints is missing from this build.");
        using var reader = new StreamReader(stream);
        Dictionary<string, Fingerprint>? pins = null;
        while (reader.ReadLine() is { } line)
        {
            if (line.Length == 0 || line[0] == '#') continue;
            string[] parts = line.Split(' ');
            if (parts[0] != leanVersion) continue;
            if (parts.Length != 3 || !Fingerprint.TryParseHex(parts[2], out Fingerprint fingerprint))
                throw new InvalidOperationException("The table of library fingerprints is damaged.");
            (pins ??= []).Add(parts[1], fingerprint);
        }
        return pins;
    }
}

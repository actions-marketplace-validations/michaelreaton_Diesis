// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Runtime.InteropServices;
using System.Security.Cryptography;
using System.Text;
using Diesis.Cli;

namespace Diesis.Proving;

/// <summary>
/// Remembers that the second kernel has accepted a proof file. It is many times slower than the first one, and gives the same answer to the same bytes each time. So it is asked once
/// for each file and each build of Diesis. The first kernel checks the file in every run.
/// </summary>
/// <remarks>
/// Whoever can write into the folder can write such a record, but also the program beside it. A build server keeps no record and reads none, so there both kernels check each time,
/// unless it is given a folder for them, see <see cref="CodeProofs.RecordsVariable"/>.
/// </remarks>
/// <param name="folder">Where the records are, or null to have none.</param>
/// <param name="proofs">The bytes of the proof file.</param>
internal sealed class SecondOpinions(string? folder, byte[] proofs)
{
    /// <summary>The folder beside the program. The build file has the same name.</summary>
    public const string Folder = "diesis-second-kernel";

    private const string Day = "yyyy-MM-dd";

    private readonly string? _path = folder is null ? null : Path.Combine(folder, Key(proofs, Builds()) + ".txt");

    /// <summary>The name of the record.</summary>
    public string Name => Path.GetFileName(_path) ?? "";

    /// <summary>The day on which the second kernel accepted these bytes, or null when it has to be asked.</summary>
    public string? AcceptedOn
    {
        get
        {
            try
            {
                return _path is not null && File.Exists(_path) && File.ReadAllText(_path).Trim() is var day && DateOnly.TryParseExact(day, Day, CultureInfo.InvariantCulture, DateTimeStyles.None, out _) ? day : null;
            }
            catch (Exception problem) when (problem is IOException or UnauthorizedAccessException)
            {
                return null;
            }
        }
    }

    /// <summary>Keeps an acceptance of today. If that is not possible, the second kernel is asked again next time.</summary>
    public void Keep()
    {
        if (_path is null || AcceptedOn is not null) return;
        string part = $"{_path}.{Environment.ProcessId}";
        try
        {
            Directory.CreateDirectory(folder!);
            File.WriteAllText(part, DateTime.UtcNow.ToString(Day, CultureInfo.InvariantCulture) + "\n");
            File.Move(part, _path, overwrite: true);
        }
        catch (Exception problem) when (problem is IOException or UnauthorizedAccessException)
        {
            // Nothing depends on it.
        }
    }

    /// <summary>All parts of Diesis that have to do with the answer, each with the number of its build. A test compares them with what these parts refer to.</summary>
    internal static SortedDictionary<string, Guid> Builds()
    {
        Assembly[] parts = [typeof(SecondOpinions).Assembly, typeof(AcceptedExport).Assembly, Assembly.Load("Diesis.Core"), Assembly.Load("Diesis.Load"), Assembly.Load("Diesis.Ref"), Assembly.Load("Diesis.Second")];
        return new SortedDictionary<string, Guid>(parts.ToDictionary(static p => p.GetName().Name!, static p => p.ManifestModule.ModuleVersionId), StringComparer.Ordinal);
    }

    /// <summary>Another file, another build of any part of Diesis, another version of Lean or .NET, and another kind of processor each have another key.</summary>
    internal static string Key(byte[] proofs, SortedDictionary<string, Guid> builds)
    {
        using var hash = IncrementalHash.CreateHash(HashAlgorithmName.SHA256);
        hash.AppendData(SHA256.HashData(proofs));
        foreach ((string part, Guid build) in builds) hash.AppendData(Encoding.UTF8.GetBytes($"{part} {build} "));
        hash.AppendData(Encoding.UTF8.GetBytes($"{LeanProfile.Version} {Environment.Version} {RuntimeInformation.ProcessArchitecture}"));
        return Convert.ToHexStringLower(hash.GetHashAndReset());
    }
}

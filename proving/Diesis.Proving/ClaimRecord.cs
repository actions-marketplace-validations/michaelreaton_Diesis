// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Security.Cryptography;
using System.Text;
using System.Text.Json;

namespace Diesis.Proving;

/// <summary>A method that a theorem speaks about.</summary>
/// <param name="Module">The number that the compiler gave the build in which it was.</param>
/// <param name="Token">Its number there. All choices of type arguments have one.</param>
/// <param name="Text">How it is written, for a reader.</param>
/// <param name="IsNamed">Whether the statement itself has it, and not only a method that calls it.</param>
/// <param name="HasArguments">Whether the theorem is about one choice of type arguments.</param>
internal sealed record ProvedMethod(Guid Module, int Token, string Text, bool IsNamed, bool HasArguments);

/// <summary>What a test run found about one claim. Each has a file of its own, so that tests in several processes can write at the same time.</summary>
internal sealed record ClaimRecord
{
    /// <summary>The environment variable with the folder for the records.</summary>
    public const string Variable = "DIESIS_PROOFS_REPORT";

    private const string Kind = "diesis claim 1";
    private const string Ending = ".claim.json";

    /// <summary>The folder of the test program, which tells two test projects apart.</summary>
    public required string Project { get; init; }

    /// <summary>The method with the call.</summary>
    public required string Test { get; init; }

    public required string Theorem { get; init; }
    public required string States { get; init; }

    /// <summary>Whether the theorem is proved for the code that was loaded, and takes the place of the old test.</summary>
    public required bool IsProved { get; init; }

    /// <summary>How many kernels have accepted the proof file.</summary>
    public required int Kernels { get; init; }

    public required string Message { get; init; }
    public required DateTime Time { get; init; }
    public required string ProofFile { get; init; }

    /// <summary>How long it took to read and check the proof file. All claims of a run share that.</summary>
    public required TimeSpan FileTime { get; init; }

    /// <summary>How long it took to make the models again and to compare them.</summary>
    public required TimeSpan ClaimTime { get; init; }

    /// <summary>How long the old test took in the same run, or null when there is none or it did not run.</summary>
    public TimeSpan? OldTestTime { get; init; }

    /// <summary>What the old test threw, or null.</summary>
    public string? OldTestFailure { get; init; }

    public required IReadOnlyList<ProvedMethod> Methods { get; init; }

    /// <summary>What the old test uses and the claim leaves out on purpose.</summary>
    public required IReadOnlyList<string> Apart { get; init; }

    /// <exception cref="IOException">The file could not be written.</exception>
    public void WriteTo(string folder)
    {
        using var text = new MemoryStream();
        using (var w = new Utf8JsonWriter(text, new JsonWriterOptions { Indented = true }))
        {
            w.WriteStartObject();
            w.WriteString("kind", Kind);
            w.WriteString("project", Project);
            w.WriteString("test", Test);
            w.WriteString("theorem", Theorem);
            w.WriteString("states", States);
            w.WriteBoolean("proved", IsProved);
            w.WriteNumber("kernels", Kernels);
            w.WriteString("message", Message);
            w.WriteString("time", Time);
            w.WriteString("proofFile", ProofFile);
            w.WriteNumber("fileSeconds", FileTime.TotalSeconds);
            w.WriteNumber("claimSeconds", ClaimTime.TotalSeconds);
            if (OldTestTime is { } old) w.WriteNumber("oldTestSeconds", old.TotalSeconds);
            if (OldTestFailure is { } failure) w.WriteString("oldTestFailure", failure);
            w.WriteStartArray("methods");
            foreach (ProvedMethod method in Methods)
            {
                w.WriteStartObject();
                w.WriteString("module", method.Module);
                w.WriteNumber("token", method.Token);
                w.WriteString("text", method.Text);
                w.WriteBoolean("named", method.IsNamed);
                w.WriteBoolean("arguments", method.HasArguments);
                w.WriteEndObject();
            }
            w.WriteEndArray();
            w.WriteStartArray("apart");
            foreach (string apart in Apart) w.WriteStringValue(apart);
            w.WriteEndArray();
            w.WriteEndObject();
        }
        Directory.CreateDirectory(folder);
        byte[] name = SHA256.HashData(Encoding.UTF8.GetBytes(string.Join('\0', Project, Test, Theorem)));
        File.WriteAllBytes(Path.Combine(folder, Convert.ToHexStringLower(name.AsSpan(0, 16)) + Ending), text.ToArray());
    }

    /// <summary>All records in a folder, in the order of their projects and theorems.</summary>
    /// <exception cref="IOException">One could not be read.</exception>
    /// <exception cref="InvalidDataException">One is not a record.</exception>
    public static IReadOnlyList<ClaimRecord> ReadAll(string folder)
        => [.. Directory.EnumerateFiles(folder, "*" + Ending).Select(Read)
            .OrderBy(static r => r.Project, StringComparer.Ordinal).ThenBy(static r => r.Theorem, StringComparer.Ordinal).ThenBy(static r => r.Test, StringComparer.Ordinal)];

    private static ClaimRecord Read(string path)
    {
        try
        {
            using JsonDocument document = JsonDocument.Parse(File.ReadAllBytes(path));
            JsonElement all = document.RootElement;
            if (Text(all, "kind") != Kind) throw new InvalidDataException($"{path} was written by another version of diesis.");
            return new ClaimRecord
            {
                Project = Text(all, "project"),
                Test = Text(all, "test"),
                Theorem = Text(all, "theorem"),
                States = Text(all, "states"),
                IsProved = all.GetProperty("proved").GetBoolean(),
                Kernels = all.GetProperty("kernels").GetInt32(),
                Message = Text(all, "message"),
                Time = all.GetProperty("time").GetDateTime(),
                ProofFile = Text(all, "proofFile"),
                FileTime = Seconds(all.GetProperty("fileSeconds")),
                ClaimTime = Seconds(all.GetProperty("claimSeconds")),
                OldTestTime = all.TryGetProperty("oldTestSeconds", out JsonElement old) ? Seconds(old) : null,
                OldTestFailure = all.TryGetProperty("oldTestFailure", out _) ? Text(all, "oldTestFailure") : null,
                Methods = [.. all.GetProperty("methods").EnumerateArray().Select(static m => new ProvedMethod(m.GetProperty("module").GetGuid(), m.GetProperty("token").GetInt32(),
                    Text(m, "text"), m.GetProperty("named").GetBoolean(), m.GetProperty("arguments").GetBoolean()))],
                Apart = [.. all.GetProperty("apart").EnumerateArray().Select(static a => a.GetString() ?? "")],
            };
        }
        catch (Exception problem) when (problem is JsonException or KeyNotFoundException or InvalidOperationException or FormatException or OverflowException)
        {
            throw new InvalidDataException($"{path} is not what a test run writes about a claim.", problem);
        }

        static string Text(JsonElement of, string name) => of.GetProperty(name).GetString() ?? "";
        static TimeSpan Seconds(JsonElement number) => TimeSpan.FromSeconds(number.GetDouble());
    }
}

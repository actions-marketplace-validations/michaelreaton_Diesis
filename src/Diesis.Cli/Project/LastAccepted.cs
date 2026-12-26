// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Text.Json;
using Diesis.Cli.Compare;

namespace Diesis.Cli.Project;

/// <summary>What is kept of one declaration of the project: where it stands and what it means.</summary>
/// <param name="Name">The name the kernel has for it.</param>
/// <param name="Meaning">For a theorem the fingerprint of its statement, for anything else that of all it says.</param>
internal sealed record KeptDeclaration(string Name, string Module, bool IsTheorem, string Meaning);

/// <summary>
/// What the project stated when it last passed, kept in its <c>.lake</c> folder, so that the next
/// answer can say what is new.
/// </summary>
/// <remarks>
/// The file is evidence of nothing. Anyone who can write to the project can write it. It is read after the
/// kernel is done and can only add sentences to an answer: no check is left out because of
/// it, and no verdict or exit status depends on it. A file that cannot be read counts as none.
/// </remarks>
internal sealed class LastAccepted
{
    public const string Schema = "diesis-last-accepted-v1";

    /// <summary>When the project passed, in UTC.</summary>
    public required DateTime When { get; init; }

    public required string LeanVersion { get; init; }

    public required IReadOnlyList<KeptDeclaration> Declarations { get; init; }

    /// <summary>Where the file of a project is.</summary>
    public static string PathIn(string project) => Path.Combine(project, ".lake", "diesis", "last-accepted.json");

    /// <summary>What was kept, or null when there is nothing or it cannot be understood.</summary>
    public static LastAccepted? Read(string project)
    {
        try
        {
            using JsonDocument document = JsonDocument.Parse(File.ReadAllBytes(PathIn(project)));
            JsonElement root = document.RootElement;
            if (root.GetProperty("schema").GetString() != Schema) return null;
            var declarations = new List<KeptDeclaration>();
            foreach (JsonElement one in root.GetProperty("declarations").EnumerateArray())
                declarations.Add(new KeptDeclaration(Text(one, "name"), Text(one, "module"), one.GetProperty("theorem").GetBoolean(), Text(one, "meaning")));
            return new LastAccepted { When = root.GetProperty("when").GetDateTime().ToUniversalTime(), LeanVersion = Text(root, "lean"), Declarations = declarations };
        }
        catch (Exception ex) when (ex is IOException or UnauthorizedAccessException or JsonException or KeyNotFoundException or InvalidOperationException or FormatException)
        {
            return null;
        }

        static string Text(JsonElement of, string property) => of.GetProperty(property).GetString() ?? throw new FormatException(property);
    }

    /// <summary>Keeps it for the next run. A project that cannot be written to has no such file, and that is no fault.</summary>
    public void Write(string project)
    {
        string path = PathIn(project);
        if (!Directory.Exists(Path.Combine(project, ".lake"))) return;
        string part = $"{path}.{Environment.ProcessId}";
        try
        {
            Directory.CreateDirectory(Path.GetDirectoryName(path)!);
            using (FileStream file = File.Create(part))
            using (var w = new Utf8JsonWriter(file, new JsonWriterOptions { Indented = true }))
            {
                w.WriteStartObject();
                w.WriteString("schema", Schema);
                w.WriteString("note", "What this project stated when Diesis last accepted it. It proves nothing, and nothing is left unchecked because of it.");
                w.WriteString("when", When);
                w.WriteString("lean", LeanVersion);
                w.WriteStartArray("declarations");
                foreach (KeptDeclaration one in Declarations)
                {
                    w.WriteStartObject();
                    w.WriteString("name", one.Name);
                    w.WriteString("module", one.Module);
                    w.WriteBoolean("theorem", one.IsTheorem);
                    w.WriteString("meaning", one.Meaning);
                    w.WriteEndObject();
                }
                w.WriteEndArray();
                w.WriteEndObject();
            }
            File.Move(part, path, overwrite: true);
        }
        catch (Exception ex) when (ex is IOException or UnauthorizedAccessException)
        {
            Discard(part);
        }
    }

    private static void Discard(string path)
    {
        try
        {
            File.Delete(path);
        }
        catch (Exception ex) when (ex is IOException or UnauthorizedAccessException)
        {
            // It could not be written either, or lies there as a file nobody reads.
        }
    }
}

/// <summary>How the theorems of the project differ from those of the last run that passed. Names as in the source.</summary>
/// <param name="When">When that was, in UTC.</param>
/// <param name="OtherMeaning">Theorems that state something else now.</param>
/// <param name="Because">Definitions of the project that say something else now, and use nothing else of the project that does.</param>
internal sealed record SinceLastAccepted(DateTime When, IReadOnlyList<string> New, IReadOnlyList<string> OtherMeaning, IReadOnlyList<string> Because, IReadOnlyList<string> Gone)
{
    public bool IsNothing => New.Count + OtherMeaning.Count + Gone.Count == 0;

    /// <summary>One sentence, the changed statements first: a new meaning under an old name is what a person overlooks.</summary>
    public string ToText(int shown)
    {
        var parts = new List<string>();
        if (OtherMeaning.Count > 0)
            parts.Add($"{ReportText.Count(OtherMeaning.Count, "theorem")} {(OtherMeaning.Count == 1 ? "states" : "state")} something else: {Names(OtherMeaning)}" + (Because.Count > 0 ? $", because of a change in {Names(Because)}" : ""));
        if (Gone.Count > 0) parts.Add($"no longer there: {Names(Gone)}");
        if (New.Count > 0) parts.Add($"new: {Names(New)}");
        return string.Create(CultureInfo.InvariantCulture, $"since the last PASS ({When:yyyy-MM-dd HH:mm} UTC): {string.Join("; ", parts)}");

        string Names(IReadOnlyList<string> names) => ReportText.JoinNames([.. names.Take(shown)], names.Count);
    }
}

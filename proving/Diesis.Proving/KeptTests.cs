// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Text.Json;

namespace Diesis.Proving;

/// <summary>A class of tests that has passed.</summary>
/// <param name="Reach">The hash of all code that it could reach then.</param>
/// <param name="Tests">How many results it had.</param>
/// <param name="Seconds">What they took together.</param>
internal sealed record KeptClass(string Reach, int Tests, double Seconds);

/// <summary>What is remembered of the last time that each class of tests has passed.</summary>
/// <param name="Machine">The hash of what the machine was like.</param>
/// <param name="Files">The hashes of the files beside the tests.</param>
/// <param name="Classes">The classes by name, as the results name them.</param>
internal sealed record KeptTests(string Machine, IReadOnlyDictionary<string, string> Files, IReadOnlyDictionary<string, KeptClass> Classes)
{
    private const int Version = 1;

    /// <returns>What a file remembers, or null when there is none or it cannot be read: then every test runs.</returns>
    public static KeptTests? Read(string path)
    {
        try
        {
            if (!File.Exists(path)) return null;
            using JsonDocument json = JsonDocument.Parse(File.ReadAllBytes(path));
            JsonElement root = json.RootElement;
            if (root.GetProperty("version").GetInt32() != Version) return null;
            return new KeptTests(root.GetProperty("machine").GetString()!, root.GetProperty("files").EnumerateObject().ToDictionary(static f => f.Name, static f => f.Value.GetString()!),
                root.GetProperty("classes").EnumerateObject().ToDictionary(static c => c.Name, static c => new KeptClass(c.Value.GetProperty("reach").GetString()!, c.Value.GetProperty("tests").GetInt32(), c.Value.GetProperty("seconds").GetDouble())));
        }
        catch (Exception problem) when (problem is IOException or UnauthorizedAccessException or JsonException or KeyNotFoundException or InvalidOperationException or FormatException or ArgumentException)
        {
            return null;
        }
    }

    public void Write(string path)
    {
        Directory.CreateDirectory(Path.GetDirectoryName(Path.GetFullPath(path))!);
        string made = $"{path}.{Guid.NewGuid():N}.new";
        using (FileStream file = File.Create(made))
        using (var json = new Utf8JsonWriter(file, new JsonWriterOptions { Indented = true }))
        {
            json.WriteStartObject();
            json.WriteNumber("version", Version);
            json.WriteString("machine", Machine);
            json.WriteStartObject("files");
            foreach ((string name, string hash) in Files.OrderBy(static f => f.Key, StringComparer.Ordinal)) json.WriteString(name, hash);
            json.WriteEndObject();
            json.WriteStartObject("classes");
            foreach ((string name, KeptClass kept) in Classes.OrderBy(static c => c.Key, StringComparer.Ordinal))
            {
                json.WriteStartObject(name);
                json.WriteString("reach", kept.Reach);
                json.WriteNumber("tests", kept.Tests);
                json.WriteNumber("seconds", Math.Round(kept.Seconds, 3));
                json.WriteEndObject();
            }
            json.WriteEndObject();
            json.WriteEndObject();
        }
        // Whole or not at all, also when two runs end together.
        File.Move(made, path, overwrite: true);
    }
}

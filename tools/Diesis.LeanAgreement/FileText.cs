// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Text;
using System.Text.Json;
using System.Text.RegularExpressions;

namespace Diesis.LeanAgreement;

/// <summary>Changes to the text of a file: what only the two readers see.</summary>
internal static partial class FileText
{
    private static readonly string[] s_numbers =
    [
        "-1", "1", "00", "1.0", "1e0", "\"1\"", "null", "2147483648", "4294967295", "4294967296", "9223372036854775808", "18446744073709551616",
    ];

    private static readonly string[] s_strings =
        ["\"\"", "\"\\u0061\"", "\"\\u0000\"", "\"\\ud83d\\ude00\"", "\"\\ud83d\"", "\"\\x\"", "\"a\tb\"", "\"Safe\"", "null", "1"];

    private static readonly string[] s_others = ["null", "0", "\"true\"", "{}", "[]"];

    public static IEnumerable<TestFile> Changes(Samples samples)
    {
        string[] lines = WithEveryRecord(samples).ToString().TrimEnd('\n').Split('\n');
        yield return new("text: no line end after the last line", "", null, string.Join('\n', lines));
        yield return new("text: carriage returns", "", null, string.Join("\r\n", lines) + "\r\n");
        yield return new("text: empty file", "", null, "");
        // One line of each shape is changed, the last one, because the most in front of it may matter.
        foreach (int at in lines.Select(static (line, i) => (Shape: Shape().Replace(line, "0"), i)).GroupBy(static x => x.Shape)
            .Select(static same => same.Last().i))
        {
            string line = lines[at], kind = string.Join(' ', Key().Matches(line).Select(static key => key.Value.Trim('"', ':')).Distinct().Take(2));
            yield return Lines("line left out", []);
            yield return Lines("line twice", [line, line]);
            yield return Lines("empty line in front", ["", line]);
            yield return Lines("line of blanks in front", ["  ", line]);
            yield return Lines("line cut", [line[..^1]]);
            yield return Lines("something behind the record", [line + "x"]);
            yield return Lines("two records in a line", [line + line]);
            yield return Lines("an unknown field", [line[..^1] + ",\"unknown\":0}"]);
            yield return Lines("blanks inside", [line.Replace(":", " : ", StringComparison.Ordinal)]);
            foreach ((string key, int start, int value, int end) in Properties(line).DistinctBy(static property => property.Path))
            {
                yield return Lines($"{key} left out", [Tidy(line[..start] + line[end..])]);
                yield return Lines($"{key} twice", [line[..end] + "," + line[start..]]);
                string[] others = char.IsAsciiDigit(line[value]) ? s_numbers : line[value] == '"' ? s_strings : s_others;
                foreach (string other in others.Where(other => other != line[value..end]))
                    yield return Lines($"{key} is {other}", [line[..value] + other + line[end..]]);
            }

            TestFile Lines(string what, string[] instead)
                => new($"text, {kind}: {what}", $"line {at + 1}", null, string.Join('\n', [.. lines[..at], .. instead, .. lines[(at + 1)..]]) + "\n");
        }
    }

    /// <summary>A small file with a record of every kind, also those that Lean's exporter does not write.</summary>
    private static ExportFile WithEveryRecord(Samples samples)
    {
        Declaration[] small = [.. samples.All.GroupBy(static declaration => declaration.Kind)
            .Select(same => same.MinBy(declaration => samples.FileOf(declaration).ToString().Length)!)];
        ExportFile file = samples.FileOf(small);
        Name name = file.Declarations.First(static declaration => declaration.Kind == "def").Name;
        return file.With(file.Declarations.Select((declaration, i) => declaration.Rename(n => n == name ? name.Then(3) : n)
            .MapTerms(term => i == file.Declarations.Length - 1
                ? new(TermKind.Annotated, [term], text: "{\"note\":[1,-2.5,true,null,{\"text\":\"a\\n\"}]}") : term)));
    }

    /// <summary>Every "key":value of a line, also those inside others, with the keys on the way to it.</summary>
    private static List<(string Path, int Start, int Value, int End)> Properties(string line)
    {
        var all = new List<(string, int, int, int)>();
        var open = new Stack<(string Key, int Start, int Value)>();
        byte[] bytes = Encoding.UTF8.GetBytes(line);
        var reader = new Utf8JsonReader(bytes);
        (string Key, int Start) last = ("", 0);
        while (reader.Read())
        {
            switch (reader.TokenType)
            {
                case JsonTokenType.PropertyName:
                    last = (string.Join('.', open.Select(static outer => outer.Key).Where(static key => key.Length > 0).Reverse().Append(reader.GetString())),
                        (int)reader.TokenStartIndex);
                    break;
                case JsonTokenType.StartObject or JsonTokenType.StartArray:
                    open.Push((last.Key, last.Start, (int)reader.TokenStartIndex));
                    last = ("", 0);
                    break;
                case JsonTokenType.EndObject or JsonTokenType.EndArray:
                    (string key, int start, int value) = open.Pop();
                    if (key.Length > 0) all.Add((key, start, value, (int)reader.BytesConsumed));
                    break;
                default:
                    if (last.Key.Length > 0) all.Add((last.Key, last.Start, (int)reader.TokenStartIndex, (int)reader.BytesConsumed));
                    last = ("", 0);
                    break;
            }
        }
        // The places count bytes, and only lines without other letters have the same places in the text.
        return bytes.Length == line.Length ? all : [];
    }

    private static string Tidy(string line) => line.Replace(",,", ",", StringComparison.Ordinal)
        .Replace("{,", "{", StringComparison.Ordinal).Replace(",}", "}", StringComparison.Ordinal);

    [GeneratedRegex("""\[[^\[\]{}]*\]|\d+|true|false|(?<=:)"[^"]*"|\{"regular":\d+\}""")]
    private static partial Regex Shape();

    [GeneratedRegex("\"\\w+\":")]
    private static partial Regex Key();
}

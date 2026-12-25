// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using System.Text;
using Diesis.Load;
using Xunit;

namespace Diesis.Tests.ReaderRoads;

/// <summary>
/// The reader has fast ways to read a line in the exporter's own layout. Whatever a text is, each of them
/// gives the export that the JSON reader gives, or the same error, and nothing else.
/// </summary>
/// <remarks>
/// <see cref="LineGrammar"/> has every kind of line and the changes of one byte, one number or one member.
/// There are some millions of those texts for all kinds of lines. These tests change every byte
/// and every number of each kind of line, so that no comparison of the fast ways can be missing, and take one in so many
/// of the other texts.
/// </remarks>
public sealed class ReaderRoadsTests
{
    // Enough terms that a line has one, two and three digits in its numbers.
    private const int Terms = 142;

    private static readonly ConcurrentDictionary<string, byte[]> Beginnings = new();

    private static byte[] Beginning(LineShape shape)
        => Beginnings.GetOrAdd(shape.Header, static header => Encoding.UTF8.GetBytes(LineGrammar.Beginning(Terms, header)));

    /// <summary>
    /// For a declaration, lines that a run of fast lines begins with. Two theorems among them have the level parameters
    /// of the line that comes next, because the run reads a list again only as the text that it knows already.
    /// </summary>
    private static byte[] RunBefore(LineShape shape)
    {
        string line = Encoding.UTF8.GetString(LineGrammar.Build(shape, Terms).Line);
        const string Key = "\"levelParams\":";
        int from = line.IndexOf(Key, StringComparison.Ordinal) + Key.Length;
        string parameters = line[from..(line.IndexOf(']', from) + 1)];
        string Theorem(int name) => $"{{\"thm\":{{\"all\":[{name}],\"levelParams\":{parameters},\"name\":{name},\"type\":0,\"value\":3}}}}";
        return Encoding.UTF8.GetBytes(string.Join('\n',
            LineGrammar.Application(Terms, 5, 2), Theorem(23), Theorem(24), LineGrammar.Application(Terms + 1, 3, 5)) + "\n");
    }

    public static TheoryData<string> Kinds => [.. LineGrammar.Shapes(Terms).Select(s => s.Kind)];

    private static ExportReaderOptions Options(bool fast, bool interned = false, int? piece = null, int workers = 0, int longest = ExportReaderOptions.DefaultMaxLineBytes) => new()
    {
        ReadPlainRecords = fast,
        InternLoadedNodes = interned,
        ReadChunkBytes = piece ?? ExportReaderOptions.DefaultReadChunkBytes,
        DecodeAhead = workers > 0,
        DecodeWorkers = Math.Max(1, workers),
        MaxLineBytes = longest,
    };

    /// <summary>Reads a text in every way. Terms that are the same have one index if they are interned, so those ways are compared among themselves.</summary>
    private static string ReadAlike(byte[] text, int length, bool onThreads = false, bool asLarge = false, params int[] pieces)
    {
        ReadResult slow = ReadResult.Of(text, length, Options(fast: false));
        // An error is the same either way; only what is read of a good text differs in the indices.
        ReadResult slowInterned = slow.IsAccepted ? ReadResult.Of(text, length, Options(fast: false, interned: true)) : slow;
        Same("the JSON reader with interned terms", slow.Error, slowInterned.Error);
        Compare("fast", Options(fast: true), slow);
        Compare("line by line", Options(fast: true, interned: true), slowInterned);
        foreach (int piece in pieces) Compare($"in pieces of {piece}", Options(fast: true, piece: piece), slow);
        if (asLarge) Same("as a large file", null, ReadResult.Of(text, length, Options(fast: true), asLarge: true).DifferenceFrom(slow));
        if (onThreads)
        {
            Compare("ahead", Options(fast: true, interned: true, workers: 1), slowInterned);
            Compare("on threads", Options(fast: true, piece: 211, workers: 3), slow);
        }

        return slow.Error;

        void Compare(string way, ExportReaderOptions options, ReadResult expected)
            => Same(way, null, ReadResult.Of(text, length, options).DifferenceFrom(expected));

        void Same(string way, string? expected, string? actual)
        {
            if (expected != actual)
                Assert.Fail($"{way}: {actual} (JSON reader: {expected ?? slow.Error})\n{LastLines(text, length)}");
        }
    }

    // Enough to see the line that was changed.
    private static string LastLines(byte[] text, int length)
    {
        int from = length - 1;
        for (int lines = 0; from > 0 && lines < 12; from--) if (text[from] == '\n') lines++;
        return Encoding.UTF8.GetString(text, from, length - from);
    }

    // What comes after the line: lines that refer to it and that the run of fast lines goes on with.
    private static byte[] After(LineShape shape, int own, int terms = Terms)
    {
        int next = shape.Table == 'e' ? terms + 1 : terms;
        int last = next - 1;
        var lines = new List<string>();
        if (shape.Table == 'n') lines.Add($"{{\"in\":{own + 1},\"str\":{{\"pre\":{own},\"str\":\"next\"}}}}");
        if (shape.Table == 'l') lines.Add($"{{\"ie\":{next++},\"sort\":{own}}}");
        lines.Add(LineGrammar.Application(next++, last, 2));
        lines.Add(LineGrammar.Application(next++, 3, last));
        lines.Add(LineGrammar.Function(next++, "default", last, 4, 1));
        lines.Add(LineGrammar.Constant(next++, 17, "1"));
        lines.Add($"{{\"thm\":{{\"all\":[30],\"levelParams\":[5],\"name\":30,\"type\":0,\"value\":{next - 1}}}}}");
        lines.Add(LineGrammar.Application(next++, 5, last));
        lines.Add(LineGrammar.Application(next, 5, last));
        return Encoding.UTF8.GetBytes("\n" + string.Join('\n', lines) + "\n");
    }

    private static int OwnIndex(LineShape shape) => shape.Table switch
    {
        'n' => LineGrammar.LastName + 1,
        'l' => LineGrammar.LastLevel + 1,
        _ => Terms,
    };

    [Theory]
    [MemberData(nameof(Kinds))]
    public void A_line_that_is_changed_is_read_alike(string kind)
    {
        LineShape shape = LineGrammar.Shapes(Terms).Single(s => s.Kind == kind);
        int own = OwnIndex(shape);
        (byte[] line, List<Piece> numbers) = LineGrammar.Build(shape, own);
        byte[] after = After(shape, own);
        byte[] beginning = Beginning(shape);
        byte[] whole = [.. beginning, .. line, .. after];
        Assert.Equal("none", ReadAlike(whole, whole.Length, onThreads: true, asLarge: true, 64, 97, 200));

        // A declaration is changed at the beginning of a run and in the middle of one.
        bool declares = shape.Table == 'd';
        byte[] inRun = declares ? [.. beginning, .. RunBefore(shape)] : beginning;
        byte[] afterInRun = declares ? After(shape, own, Terms + 2) : after;
        whole = [.. inRun, .. line, .. afterInRun];
        Assert.Equal("none", ReadAlike(whole, whole.Length, onThreads: true, asLarge: true, 64, 97, 200));

        int phase = kind.Length + own;
        foreach (byte[] changed in OneIn(4000, LineGrammar.OneByte(line).Concat(LineGrammar.TwoBytes(line)).Concat(LineGrammar.Structure(line)))
            .Concat(OneIn(100, LineGrammar.Numbers(line, numbers, own))))
        {
            byte[] text = [.. beginning, .. changed, .. after];
            ReadAlike(text, text.Length, onThreads: ++phase % 16 == 0, asLarge: phase % 2 == 0, 97);
            // The file can end with the line too.
            if (phase % 4 == 0) ReadAlike(text, beginning.Length + changed.Length + 1);
        }

        // Applications alone have ways of their own at the end of a file and on threads.
        bool applies = kind.StartsWith("application", StringComparison.Ordinal);
        // Texts and numbers are never read by the run that a large file has of its own.
        bool asLarge = shape.Table == 'e' && !kind.StartsWith("text", StringComparison.Ordinal) && kind != "number";
        // Only the JSON reader reads an inductive type, whose line is long, so one in eight of its changes is enough.
        int share = line.Length > 400 ? 8 : 1;
        foreach (byte[] changed in OneIn(share, LineGrammar.EveryByte(line).Concat(LineGrammar.FirstNumbers(line, numbers, own))))
        {
            byte[] text = [.. inRun, .. changed, .. afterInRun];
            ReadAlike(text, text.Length, onThreads: applies, asLarge: asLarge);
            if (applies) ReadAlike(text, inRun.Length + changed.Length + 1);
        }

        if (!declares) return;
        foreach (byte[] changed in OneIn(1000, LineGrammar.OneByte(line).Concat(LineGrammar.Structure(line)))
            .Concat(OneIn(100, LineGrammar.Numbers(line, numbers, own))))
        {
            byte[] text = [.. inRun, .. changed, .. afterInRun];
            ReadAlike(text, text.Length);
        }

        IEnumerable<byte[]> OneIn(int many, IEnumerable<byte[]> texts) => texts.Where(_ => ++phase % many == 0);
    }

    [Theory]
    [MemberData(nameof(Kinds))]
    public void A_file_that_ends_anywhere_is_read_alike(string kind)
    {
        LineShape shape = LineGrammar.Shapes(Terms).Single(s => s.Kind == kind);
        int own = OwnIndex(shape);
        byte[] line = LineGrammar.Build(shape, own).Line;
        byte[] beginning = Beginning(shape);
        byte[] whole = [.. beginning, .. line, .. After(shape, own)];
        // At every byte of the line, and then so far on that the line is no longer near the end.
        for (int more = 0; more < line.Length + 260 && beginning.Length + more <= whole.Length; more += more < line.Length + 2 ? 1 : 7)
            ReadAlike(whole, beginning.Length + more, asLarge: shape.Table == 'e');
    }

    /// <summary>
    /// Runs of lines of every kind in turn, from an index of one digit up to one of six, with references near and
    /// far. Read in pieces of many sizes, so that a piece ends at every place of a line.
    /// </summary>
    [Theory]
    [InlineData(40, 400, 1)]
    [InlineData(142, 400, 2)]
    [InlineData(142, 400, 3)]
    [InlineData(142, 12_000, 4)]
    [InlineData(9_970, 300, 5)]
    [InlineData(99_970, 300, 6)]
    public void Long_runs_of_all_kinds_of_lines_are_read_alike(int terms, int lines, int seed)
    {
        byte[] text = Encoding.UTF8.GetBytes(LineGrammar.Beginning(terms) + MixedLines(terms, lines, seed));
        Assert.Equal("none", ReadAlike(text, text.Length, onThreads: true, asLarge: true, terms == 142 ? [64, 71, 97, 200, 1000] : [97]));
    }

    /// <summary>
    /// A long name is read in another way than the names in a run. The run then goes on with the index after it, and
    /// not with the one it would have had.
    /// </summary>
    [Theory]
    [InlineData(133, "none")]
    [InlineData(132, "DuplicateIndex")]
    [InlineData(134, "NonSequentialIndex")]
    public void A_run_of_names_goes_on_where_another_way_has_left_off(int index, string expected)
    {
        static string Line(int index, string text) => $"{{\"in\":{index},\"str\":{{\"pre\":0,\"str\":\"{text}\"}}}}\n";
        string text = LineGrammar.Beginning(Terms) + Line(131, "before") + Line(132, new string('x', 200)) + Line(index, "after")
            + Line(index + 1, "one") + Line(index + 2, "two") + Line(index + 3, "three") + Line(index + 4, "four");
        byte[] bytes = Encoding.UTF8.GetBytes(text);
        Assert.StartsWith(expected, ReadAlike(bytes, bytes.Length, onThreads: true, asLarge: true, 97, 200, 311), StringComparison.Ordinal);
    }

    /// <summary>
    /// The lines that can be of any length. A way that relies on the room which a run has for the others would read
    /// past the end of these.
    /// </summary>
    [Theory]
    [InlineData("{\"in\":131,\"str\":{\"pre\":0,\"str\":\"«»\"}}", "x", 150)]
    [InlineData("{\"const\":{\"name\":7,\"us\":[«»]},\"ie\":142}", ",12", 45)]
    [InlineData("{\"thm\":{\"all\":[21],\"levelParams\":[«»],\"name\":21,\"type\":0,\"value\":41}}", ",105", 40)]
    [InlineData("{\"def\":{\"all\":[21],\"hints\":{\"regular\":17},\"levelParams\":[«»],\"name\":21,\"safety\":\"safe\",\"type\":0,\"value\":41}}", ",105", 40)]
    public void A_file_that_ends_in_a_long_line_is_read_alike(string pattern, string one, int times)
    {
        byte[] beginning = Encoding.UTF8.GetBytes(LineGrammar.Beginning(Terms));
        string filled = string.Concat(Enumerable.Repeat(one, times)).TrimStart(',');
        byte[] line = Encoding.UTF8.GetBytes(pattern.Replace("«»", filled, StringComparison.Ordinal));
        byte[] whole = [.. beginning, .. line, .. "\n"u8];
        Assert.Equal("none", ReadAlike(whole, whole.Length, onThreads: true, asLarge: true, 128, 150, 200));
        for (int length = 1; length < line.Length; length++)
        {
            // Cut off, and with an end of the line where it is cut.
            ReadAlike(whole, beginning.Length + length);
            byte[] ended = [.. beginning, .. line.AsSpan(0, length), .. "\n"u8];
            ReadAlike(ended, ended.Length);
        }
    }

    /// <summary>A line may be as long as the limit and no longer, in every way.</summary>
    [Theory]
    [InlineData("{\"in\":131,\"str\":{\"pre\":0,\"str\":\"«»\"}}", 200)]
    [InlineData("{\"const\":{\"name\":7,\"us\":[«»]},\"ie\":143}", 100)]
    [InlineData("{\"thm\":{\"all\":[21],\"levelParams\":[«»],\"name\":21,\"type\":0,\"value\":41}}", 90)]
    [InlineData("{\"def\":{\"all\":[21],\"hints\":{\"regular\":1234567890},\"levelParams\":[«»],\"name\":21,\"safety\":\"safe\",\"type\":0,\"value\":41}}", 14)]
    public void A_line_is_as_long_as_the_limit_allows_or_refused(string pattern, int more)
    {
        // The other lines have to be shorter, so the first says less than usual.
        const string Short = "{\"meta\":{\"exporter\":{\"name\":\"\",\"version\":\"\"},\"format\":{\"version\":\"3.1.0\"},\"lean\":{\"githash\":\"\",\"version\":\"\"}}}";
        string filled = pattern.Contains("\"str\"", StringComparison.Ordinal)
            ? new string('x', more)
            : string.Join(',', Enumerable.Repeat("5", 1 + more / 2));
        string line = pattern.Replace("«»", filled, StringComparison.Ordinal);
        // Two before it with the same parameters, so that the text of the list is known when it is short.
        string beginning = LineGrammar.Beginning(Terms, Short) + LineGrammar.Application(Terms, 5, 2) + "\n";
        if (pattern.Contains("levelParams", StringComparison.Ordinal))
        {
            string shorter = $"{{\"thm\":{{\"all\":[23],\"levelParams\":[{filled}],\"name\":23,\"type\":0,\"value\":3}}}}\n";
            beginning += shorter + shorter.Replace("23", "24", StringComparison.Ordinal);
        }

        byte[] text = Encoding.UTF8.GetBytes($"{beginning}{line}\n{{\"axiom\":{{\"isUnsafe\":false,\"levelParams\":[],\"name\":50,\"type\":0}}}}\n{{\"axiom\":{{\"isUnsafe\":false,\"levelParams\":[],\"name\":51,\"type\":0}}}}\n");
        foreach (int length in (int[])[text.Length, beginning.Length + line.Length + 1])
            foreach (int limit in (int[])[line.Length - 1, line.Length, line.Length + 1])
            {
                ReadResult slow = ReadResult.Of(text, length, Options(fast: false, longest: limit));
                Assert.Equal(limit >= line.Length, slow.IsAccepted);
                foreach (ExportReaderOptions way in (ExportReaderOptions[])
                    [Options(fast: true, longest: limit), Options(fast: true, piece: 211, workers: 3, longest: limit)])
                    Assert.Null(ReadResult.Of(text, length, way).DifferenceFrom(slow));
            }
    }

    private static string MixedLines(int terms, int count, int seed)
    {
        var random = new Random(seed);
        var lines = new List<string>();
        string[] binders = ["default", "implicit", "instImplicit", "strictImplicit"];
        int lastName = LineGrammar.LastName, lastLevel = LineGrammar.LastLevel, own = terms, kind = 0;
        while (lines.Count < count)
        {
            if (random.Next(6) == 0) kind = random.Next(15);
            switch (kind)
            {
                case 0 or 1 or 2: lines.Add(LineGrammar.Application(own, Term(), Term())); break;
                case 3: lines.Add(LineGrammar.Arrow(own, binders[random.Next(4)], Term(), Name(), Term())); break;
                case 4: lines.Add(LineGrammar.Function(own, binders[random.Next(4)], Term(), Name(), Term())); break;
                case 5: lines.Add(LineGrammar.Constant(own, Name(), List(random.Next(3) == 0 ? random.Next(18) : random.Next(3), Level))); break;
                case 6: lines.Add($"{{\"ie\":{own},\"letE\":{{\"body\":{Term()},\"name\":{Name()},\"nondep\":{(random.Next(2) == 0 ? "true" : "false")},\"type\":{Term()},\"value\":{Term()}}}}}"); break;
                case 7: lines.Add($"{{\"ie\":{own},\"proj\":{{\"idx\":{random.Next(2000)},\"struct\":{Term()},\"typeName\":{Name()}}}}}"); break;
                case 8: lines.Add($"{{\"ie\":{own},\"sort\":{Level()}}}"); break;
                case 9: lines.Add($"{{\"bvar\":{random.Next(random.Next(3) == 0 ? 300 : 40)},\"ie\":{own}}}"); break;
                case 10: lines.Add($"{{\"ie\":{own},\"{(random.Next(2) == 0 ? $"natVal\":\"{random.NextInt64()}" : $"strVal\":\"{new string('s', random.Next(40))}é\\n")}\"}}"); break;
                case 11: lines.Add($"{{\"in\":{lastName + 1},\"str\":{{\"pre\":{Name()},\"str\":\"{Text()}\"}}}}"); lastName++; break;
                case 12: lines.Add($"{{\"in\":{lastName + 1},\"num\":{{\"i\":{random.NextInt64(1L << random.Next(63))},\"pre\":{Name()}}}}}"); lastName++; break;
                case 13: lines.Add(LevelLine(lastLevel + 1)); lastLevel++; break;
                default: lines.Add(Declaration(Name())); break;
            }

            if (kind <= 10) own++;
        }

        return string.Join('\n', lines) + "\n";

        int Term() => random.Next(3) == 0 ? random.Next(Math.Min(own, 45)) : own - 1 - random.Next(Math.Min(own, random.Next(2) == 0 ? 8 : 3000));
        int Name() => random.Next(4) == 0 ? 0 : random.Next(lastName + 1);
        int Level() => random.Next(lastLevel + 1);
        string List(int length, Func<int> next) => string.Join(',', Enumerable.Range(0, length).Select(_ => next()));
        string Text() => random.Next(5) == 0
            ? "again"
            : new string((char)('a' + random.Next(26)), random.Next(random.Next(4) == 0 ? 60 : 14)) + lastName.ToString(CultureInfo.InvariantCulture) + (random.Next(9) == 0 ? "α" : "");

        string LevelLine(int at) => random.Next(4) switch
        {
            0 => $"{{\"il\":{at},\"succ\":{Level()}}}",
            1 => $"{{\"il\":{at},\"param\":{Name()}}}",
            2 => $"{{\"il\":{at},\"max\":[{Level()},{Level()}]}}",
            _ => $"{{\"il\":{at},\"imax\":[{Level()},{Level()}]}}",
        };

        string Declaration(int name)
        {
            string parameters = List(random.Next(3) == 0 ? random.Next(20) : random.Next(3), Name);
            string all = random.Next(4) == 0 ? $"{name},{Name()}" : $"{name}";
            if (random.Next(2) == 0)
                return $"{{\"thm\":{{\"all\":[{all}],\"levelParams\":[{parameters}],\"name\":{name},\"type\":{Term()},\"value\":{Term()}}}}}";
            string hints = random.Next(4) switch { 0 => "\"abbrev\"", 1 => "\"opaque\"", 2 => $"{{\"regular\":{random.Next(5000)}}}", _ => $"{{\"regular\":{random.Next()}}}" };
            return $"{{\"def\":{{\"all\":[{all}],\"hints\":{hints},\"levelParams\":[{parameters}],\"name\":{name},\"safety\":\"safe\",\"type\":{Term()},\"value\":{Term()}}}}}";
        }
    }
}

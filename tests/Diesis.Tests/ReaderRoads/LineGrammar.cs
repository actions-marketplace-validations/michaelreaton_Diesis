// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using System.Numerics;
using System.Text;

namespace Diesis.Tests.ReaderRoads;

/// <summary>One kind of line in the exporter's layout.</summary>
/// <param name="Kind">What it is called when a test fails.</param>
/// <param name="Table">Which index it has: a name's (n), a level's (l), a term's (e) or none (d).</param>
/// <param name="Text">The line. «own» is its own index, «7» any other number.</param>
/// <param name="Header">The first line of an export that has such lines.</param>
internal sealed record LineShape(string Kind, char Table, string Text, string Header = ReaderTests.Header);

/// <summary>Where a number or a token of a line begins and how long it is.</summary>
internal readonly record struct Piece(int At, int Length)
{
    public int End => At + Length;
}

/// <summary>
/// The lines an export has, a beginning of an export that they can stand after, and the changes that
/// turn a line into one that a fast road must read as the JSON reader does, or leave to it.
/// </summary>
internal static class LineGrammar
{
    /// <summary>The last name and the last level of the beginning.</summary>
    public const int LastName = 130, LastLevel = 14;

    private static readonly string[] Binders = ["default", "implicit", "instImplicit", "strictImplicit"];

    /// <summary>The header, then names, levels and as many terms as asked for, forty at least.</summary>
    public static string Beginning(int terms, string header = ReaderTests.Header)
    {
        var lines = new List<string> { header };
        for (int i = 1; i <= LastName; i++)
            lines.Add($"{{\"in\":{i},\"str\":{{\"pre\":{(i % 7 == 3 ? i / 2 : 0)},\"str\":\"n{i}\"}}}}");

        lines.AddRange(["{\"il\":1,\"param\":5}", "{\"il\":2,\"param\":6}", "{\"il\":3,\"succ\":0}"]);
        for (int i = 4; i <= LastLevel; i++)
        {
            lines.Add((i % 3) switch
            {
                0 => $"{{\"il\":{i},\"succ\":{i - 1}}}",
                1 => $"{{\"il\":{i},\"max\":[{i - 1},{i - 3}]}}",
                _ => $"{{\"il\":{i},\"imax\":[{i - 2},{i - 1}]}}",
            });
        }

        lines.AddRange(["{\"ie\":0,\"sort\":3}", Constant(1, 1, ""), Constant(2, 2, "1,2")]);
        for (int i = 3; i < terms; i++)
        {
            lines.Add(i < 40 ? $"{{\"bvar\":{i - 3},\"ie\":{i}}}" : (i % 9) switch
            {
                0 => Arrow(i, "default", i - 1, i % 100, i - 2),
                1 => Function(i, "implicit", i - 3, i % 100, i - 1),
                _ => Application(i, i * 7 % i, i - 1 - (i % 5)),
            });
        }

        return string.Join('\n', lines) + "\n";
    }

    public static string Application(int own, int argument, int function)
        => $"{{\"app\":{{\"arg\":{argument},\"fn\":{function}}},\"ie\":{own}}}";

    public static string Arrow(int own, string binder, int body, int name, int type)
        => $"{{\"forallE\":{{\"binderInfo\":\"{binder}\",\"body\":{body},\"name\":{name},\"type\":{type}}},\"ie\":{own}}}";

    public static string Function(int own, string binder, int body, int name, int type)
        => $"{{\"ie\":{own},\"lam\":{{\"binderInfo\":\"{binder}\",\"body\":{body},\"name\":{name},\"type\":{type}}}}}";

    public static string Constant(int own, int name, string levels)
        => $"{{\"const\":{{\"name\":{name},\"us\":[{levels}]}},\"ie\":{own}}}";

    /// <summary>Every kind of line, valid after the beginning with so many terms. The numbers of a line differ among themselves.</summary>
    public static List<LineShape> Shapes(int terms)
    {
        string near = $"«{terms - 1}»", nearer = $"«{terms - 4}»";
        var shapes = new List<LineShape>
        {
            new("application", 'e', $"{{\"app\":{{\"arg\":{near},\"fn\":«3»}},\"ie\":«own»}}"),
            new("application of a late term", 'e', $"{{\"app\":{{\"arg\":«7»,\"fn\":{near}}},\"ie\":«own»}}"),
            new("constant", 'e', "{\"const\":{\"name\":«17»,\"us\":[]},\"ie\":«own»}"),
            new("constant with a level", 'e', "{\"const\":{\"name\":«117»,\"us\":[«3»]},\"ie\":«own»}"),
            new("constant with two levels", 'e', "{\"const\":{\"name\":«2»,\"us\":[«12»,«1»]},\"ie\":«own»}"),
            new("constant with five levels", 'e', "{\"const\":{\"name\":«7»,\"us\":[«12»,«1»,«0»,«13»,«10»]},\"ie\":«own»}"),
            new("constant with seven levels", 'e', "{\"const\":{\"name\":«7»,\"us\":[«12»,«1»,«0»,«13»,«10»,«11»,«4»]},\"ie\":«own»}"),
            new("constant with thirteen levels", 'e', "{\"const\":{\"name\":«7»,\"us\":[«12»,«10»,«11»,«13»,«14»,«12»,«10»,«11»,«13»,«14»,«12»,«10»,«11»]},\"ie\":«own»}"),
            new("let", 'e', $"{{\"ie\":«own»,\"letE\":{{\"body\":{nearer},\"name\":«12»,\"nondep\":false,\"type\":«5»,\"value\":«31»}}}}"),
            new("let, not dependent", 'e', $"{{\"ie\":«own»,\"letE\":{{\"body\":«4»,\"name\":«102»,\"nondep\":true,\"type\":{near},\"value\":«6»}}}}"),
            new("projection", 'e', $"{{\"ie\":«own»,\"proj\":{{\"idx\":«2»,\"struct\":{near},\"typeName\":«119»}}}}"),
            new("sort", 'e', "{\"ie\":«own»,\"sort\":«12»}"),
            new("variable", 'e', "{\"bvar\":«2»,\"ie\":«own»}"),
            new("variable far out", 'e', "{\"bvar\":«40»,\"ie\":«own»}"),
            new("number", 'e', "{\"ie\":«own»,\"natVal\":\"1234567890123456789012\"}"),
            new("text", 'e', "{\"ie\":«own»,\"strVal\":\"ab c\"}"),
            new("text with escapes", 'e', "{\"ie\":«own»,\"strVal\":\"a\\n\\u00e9\\\"é∀\"}"),
            new("successor", 'l', "{\"il\":«own»,\"succ\":«12»}"),
            new("parameter", 'l', "{\"il\":«own»,\"param\":«105»}"),
            new("maximum", 'l', "{\"il\":«own»,\"max\":[«12»,«3»]}"),
            new("impredicative maximum", 'l', "{\"il\":«own»,\"imax\":[«3»,«14»]}"),
            new("theorem", 'd', "{\"thm\":{\"all\":[«21»],\"levelParams\":[«5»,«6»],\"name\":«21»,\"type\":«0»,\"value\":«41»}}"),
            new("theorem that lists another", 'd', "{\"thm\":{\"all\":[«22»],\"levelParams\":[],\"name\":«21»,\"type\":«0»,\"value\":«41»}}"),
            new("abbreviation", 'd', "{\"def\":{\"all\":[«21»],\"hints\":\"abbrev\",\"levelParams\":[«5»],\"name\":«21»,\"safety\":\"safe\",\"type\":«0»,\"value\":«41»}}"),
            new("definition", 'd', "{\"def\":{\"all\":[«21»],\"hints\":{\"regular\":«17»},\"levelParams\":[«5»,«6»],\"name\":«21»,\"safety\":\"safe\",\"type\":«1»,\"value\":«2»}}"),
            new("opaque definition", 'd', "{\"def\":{\"all\":[«21»,«22»],\"hints\":\"opaque\",\"levelParams\":[],\"name\":«121»,\"safety\":\"safe\",\"type\":«1»,\"value\":«2»}}"),
            new("axiom", 'd', "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[«5»],\"name\":«21»,\"type\":«0»}}"),
            new("opaque", 'd', "{\"opaque\":{\"all\":[«21»],\"isUnsafe\":false,\"levelParams\":[«5»],\"name\":«21»,\"type\":«0»,\"value\":«2»}}"),
            new("quotient", 'd', "{\"quot\":{\"kind\":\"type\",\"levelParams\":[«5»],\"name\":«21»,\"type\":«0»}}"),
            new("inductive", 'd', "{\"inductive\":{\"ctors\":[{\"cidx\":«0»,\"induct\":«21»,\"isUnsafe\":false,\"levelParams\":[«5»],\"name\":«22»,\"numFields\":«3»,\"numParams\":«4»,\"type\":«1»}],\"recs\":[{\"all\":[«21»],\"isUnsafe\":false,\"k\":true,\"levelParams\":[«6»,«5»],\"name\":«23»,\"numIndices\":«7»,\"numMinors\":«8»,\"numMotives\":«9»,\"numParams\":«10»,\"rules\":[{\"ctor\":«22»,\"nfields\":«11»,\"rhs\":«2»}],\"type\":«0»}],\"types\":[{\"all\":[«21»],\"ctors\":[«22»],\"isRec\":true,\"isReflexive\":false,\"isUnsafe\":false,\"levelParams\":[«5»],\"name\":«21»,\"numIndices\":«13»,\"numNested\":«14»,\"numParams\":«15»,\"type\":«41»}]}}"),
            new("numeric name", 'n', "{\"in\":«own»,\"num\":{\"i\":«7»,\"pre\":«12»}}"),
            new("long numeric name", 'n', "{\"in\":«own»,\"num\":{\"i\":«1234567»,\"pre\":«102»}}"),
            new("name that is there", 'n', "{\"in\":«own»,\"str\":{\"pre\":«0»,\"str\":\"n1\"}}"),
            new("name with other letters", 'n', "{\"in\":«own»,\"str\":{\"pre\":«12»,\"str\":\"α₁\\u0041\\\\\"}}"),
        };
        for (int i = 0; i < Binders.Length; i++)
        {
            shapes.Add(new($"{Binders[i]} function", 'e', $"{{\"ie\":«own»,\"lam\":{{\"binderInfo\":\"{Binders[i]}\",\"body\":{near},\"name\":«{12 + (30 * i)}»,\"type\":«{5 + (9 * i)}»}}}}"));
            shapes.Add(new($"{Binders[i]} function type", 'e', $"{{\"forallE\":{{\"binderInfo\":\"{Binders[i]}\",\"body\":«4»,\"name\":«{101 - (30 * i)}»,\"type\":{nearer}}},\"ie\":«own»}}"));
        }

        const string letters = "Alpha beta-GAMMA_delta.eps'012345 zeta!eta?theta<iota>kappa|lambda";
        foreach (int length in (int[])[0, 1, 7, 8, 15, 16, 17, 23, 24, 30, 31, 32, 33, 64])
            shapes.Add(new($"name of {length} bytes", 'n', $"{{\"in\":«own»,\"str\":{{\"pre\":«{(length % 2 == 0 ? 0 : 101)}»,\"str\":\"{letters[..length]}\"}}}}"));
        // Its header is for the readers of Lean 4.38.
        if (LeanProfile.Renovated)
            shapes.Add(new("inductive with features", 'd', "{\"inductive\":{\"ctors\":[{\"cidx\":«0»,\"induct\":«21»,\"isUnsafe\":false,\"levelParams\":[«5»],\"name\":«22»,\"numFields\":«3»,\"numParams\":«4»,\"type\":«1»}],\"recs\":[{\"all\":[«21»],\"isUnsafe\":false,\"k\":true,\"levelParams\":[«6»,«5»],\"name\":«23»,\"numIndices\":«7»,\"numMinors\":«8»,\"numMotives\":«9»,\"numParams\":«10»,\"rules\":[{\"ctor\":«22»,\"nfields\":«11»,\"rhs\":«2»}],\"type\":«0»}],\"types\":[{\"all\":[«21»],\"ctors\":[«22»],\"hasEta\":true,\"hasLargeElim\":false,\"hasProjections\":true,\"isImpredicative\":false,\"isK\":true,\"isRec\":false,\"isUnsafe\":false,\"levelParams\":[«5»],\"name\":«21»,\"numIndices\":«13»,\"numNested\":«14»,\"numParams\":«15»,\"type\":«41»}]}}", ReaderTests.Header32));
        return shapes;
    }

    /// <summary>The line with its own index, and where its numbers are.</summary>
    public static (byte[] Line, List<Piece> Numbers) Build(LineShape shape, int own)
    {
        var line = new List<byte>();
        var numbers = new List<Piece>();
        string rest = shape.Text;
        while (rest.IndexOf('«', StringComparison.Ordinal) is >= 0 and var open)
        {
            int close = rest.IndexOf('»', StringComparison.Ordinal);
            string number = rest[(open + 1)..close];
            if (number == "own") number = own.ToString(CultureInfo.InvariantCulture);
            line.AddRange(Encoding.UTF8.GetBytes(rest[..open]));
            numbers.Add(new Piece(line.Count, number.Length));
            line.AddRange(Encoding.UTF8.GetBytes(number));
            rest = rest[(close + 1)..];
        }

        line.AddRange(Encoding.UTF8.GetBytes(rest));
        return ([.. line], numbers);
    }

    // ---- changes ---------------------------------------------------------------------------

    private static byte[] Replaced(byte[] line, Piece piece, ReadOnlySpan<byte> by)
        => [.. line.AsSpan(0, piece.At), .. by, .. line.AsSpan(piece.End)];

    private static byte[] Replaced(byte[] line, Piece piece, string by) => Replaced(line, piece, Encoding.UTF8.GetBytes(by));

    /// <summary>Each byte left out, replaced by every other and preceded by every one.</summary>
    public static IEnumerable<byte[]> OneByte(byte[] line)
    {
        for (int at = 0; at <= line.Length; at++)
        {
            if (at < line.Length) yield return Replaced(line, new Piece(at, 1), []);
            for (int b = 0; b < 256; b++)
            {
                if (at < line.Length && b != line[at]) yield return Replaced(line, new Piece(at, 1), [(byte)b]);
                yield return Replaced(line, new Piece(at, 0), [(byte)b]);
            }
        }
    }

    /// <summary>Two neighbours at once, with the bytes that a comparison could take for one another.</summary>
    public static IEnumerable<byte[]> TwoBytes(byte[] line)
    {
        byte[] some = "0123456789/:,}]\""u8.ToArray();
        for (int at = 0; at + 1 < line.Length; at++)
            foreach (byte first in some)
                foreach (byte second in some)
                    if (first != line[at] && second != line[at + 1]) yield return Replaced(line, new Piece(at, 2), [first, second]);
    }

    /// <summary>Each number replaced by those at a bound and by texts that are none, and two of them by numbers of every width.</summary>
    public static IEnumerable<byte[]> Numbers(byte[] line, List<Piece> numbers, int own)
    {
        foreach (Piece number in numbers)
        {
            string text = Encoding.ASCII.GetString(line, number.At, number.Length);
            foreach (string other in NumberTexts(text, own)) yield return Replaced(line, number, other);
            foreach (Piece other in numbers)
                if (other != number) yield return Replaced(line, number, line.AsSpan(other.At, other.Length));
        }

        string[] widths = ["1", "12", "123", "1234", "12345678", "123456789", "1234567890"];
        foreach (Piece one in numbers)
            foreach (Piece later in numbers.Where(n => n.At > one.At))
                foreach (string first in widths)
                    foreach (string second in widths)
                        yield return Replaced(Replaced(line, later, second), one, first);
    }

    /// <summary>
    /// Every byte of a line changed once, one more byte behind it, the line cut off after each byte, and the line without
    /// each of its brackets, commas, colons, quotes and members. A fast way that leaves out the comparison of any of
    /// these reads one of them as the line it was made from.
    /// </summary>
    public static IEnumerable<byte[]> EveryByte(byte[] line)
    {
        for (int at = 0; at < line.Length; at++) yield return Replaced(line, new Piece(at, 1), [(byte)(line[at] ^ 1)]);
        yield return Replaced(line, new Piece(line.Length, 0), " "u8);
        yield return Replaced(line, new Piece(line.Length, 0), "}"u8);
        for (int length = 0; length < line.Length; length++) yield return line[..length];
        for (int at = 0; at < line.Length; at++)
            if ("{}[],:\""u8.Contains(line[at])) yield return Replaced(line, new Piece(at, 1), []);
        foreach (List<Piece> members in Objects(line))
            for (int i = 0; i < members.Count; i++) yield return Without(line, members, i);
    }

    /// <summary>
    /// The few changes of a number without which a check of it could be missing: no number at all, one with a zero in front,
    /// those that are the number itself in 32 bits, the first past a bound, and the first index that has no name, level or term.
    /// </summary>
    public static IEnumerable<byte[]> FirstNumbers(byte[] line, List<Piece> numbers, int own)
    {
        foreach (Piece number in numbers)
        {
            string text = Encoding.ASCII.GetString(line, number.At, number.Length);
            string alias = ((1L << 32) + long.Parse(text, CultureInfo.InvariantCulture)).ToString(CultureInfo.InvariantCulture);
            foreach (string other in (string[])["", "x", $"0{text}", alias, "123456789", "2147483648", "9223372036854775807", "9223372036854775808"])
                yield return Replaced(line, number, other);
            foreach (int past in (int[])[LastName + 1, LastLevel + 1, own, own + 1])
                yield return Replaced(line, number, past.ToString(CultureInfo.InvariantCulture));
        }

        // The name of a declaration stands in its list too, so both are changed at once.
        foreach (IGrouping<string, Piece> same in numbers.GroupBy(n => Encoding.ASCII.GetString(line, n.At, n.Length)).Where(g => g.Count() > 1))
            foreach (string past in (string[])[$"{LastName + 1}", "12345678"])
                yield return same.OrderByDescending(n => n.At).Aggregate(line, (text, number) => Replaced(text, number, past));
    }

    // With the comma that is no longer needed, except behind the first member.
    private static byte[] Without(byte[] line, List<Piece> members, int i)
        => i > 0 ? Replaced(line, new Piece(members[i].At - 1, members[i].Length + 1), [])
            : members.Count > 1 ? Replaced(line, new Piece(members[i].At, members[i].Length + 1), [])
            : Replaced(line, members[i], []);

    private static IEnumerable<string> NumberTexts(string text, int own)
    {
        int value = int.Parse(text, CultureInfo.InvariantCulture);
        var values = new SortedSet<BigInteger> { 399_999_999, 400_000_000 };
        for (int digits = 0; digits <= 17; digits++) values.UnionWith([BigInteger.Pow(10, digits) - 1, BigInteger.Pow(10, digits), BigInteger.Pow(10, digits) + 1]);
        foreach (int bound in (int[])[own, value, LastName, LastLevel, 1 << 18])
            for (int off = -2; off <= 2; off++) values.Add(bound + off);
        foreach (int bits in (int[])[8, 16, 24, 31, 32, 33, 40, 48, 56, 63, 64, 65, 128])
            foreach (int off in (int[])[-1, 0, 1, own, value]) values.Add((BigInteger.One << bits) + off);
        foreach (BigInteger one in values) yield return one.ToString(CultureInfo.InvariantCulture);

        for (int zeros = 1; zeros <= 17; zeros++) yield return new string('0', zeros) + text;
        foreach (string odd in (string[])["", "-0", "+1", $"-{text}", $"{text}.0", $"{text}e0", $"{text}E0", $"{text}e", $"{text}.", $".{text}", $"\"{text}\"",
            "null", "true", "[]", "{}", $"[{text}]", $" {text}", $"{text} ", $"\t{text}", $"0x{text}", $"{text}_", "１", "٣", "NaN", $"{text},{text}", $"0{text}0"])
            yield return odd;
    }

    /// <summary>The tokens of a line of JSON.</summary>
    private static List<Piece> Tokens(byte[] line)
    {
        var tokens = new List<Piece>();
        ReadOnlySpan<byte> marks = "{}[],:\""u8;
        for (int at = 0; at < line.Length;)
        {
            int end = at + 1;
            if (line[at] == '"')
            {
                while (line[end] != '"') end += line[end] == '\\' ? 2 : 1;
                end++;
            }
            else if (!marks.Contains(line[at]))
            {
                while (!marks.Contains(line[end])) end++;
            }

            tokens.Add(new Piece(at, end - at));
            at = end;
        }

        return tokens;
    }

    /// <summary>The members of each object of a line, each a key with its value.</summary>
    private static List<List<Piece>> Objects(byte[] line)
    {
        var objects = new List<List<Piece>>();
        var open = new Stack<(List<Piece>? Members, int From)>();
        foreach (Piece token in Tokens(line))
        {
            byte mark = line[token.At];
            if (mark is (byte)'{' or (byte)'[') open.Push((mark == '{' ? [] : null, token.End));
            if (mark is not ((byte)',' or (byte)'}' or (byte)']')) continue;
            (List<Piece>? members, int from) = open.Pop();
            if (token.At > from) members?.Add(new Piece(from, token.At - from));
            if (mark == ',') open.Push((members, token.End));
            else if (members is not null) objects.Add(members);
        }

        return objects;
    }

    /// <summary>Tokens left out, doubled, exchanged and replaced, spaces between them, letters written as escapes, and keys left out, repeated and in another order.</summary>
    public static IEnumerable<byte[]> Structure(byte[] line)
    {
        List<Piece> tokens = Tokens(line);
        for (int i = 0; i < tokens.Count; i++)
        {
            Piece token = tokens[i];
            Piece before = token with { Length = 0 }, after = new(token.End, 0);
            byte[] text = line[token.At..token.End];
            yield return Replaced(line, token, []);
            yield return Replaced(line, before, text);
            foreach (string other in (string[])["{", "}", "[", "]", ",", ":", "\"\"", "\"x\"", "0", "1", "null", "true", "false", "\"default\"", "\"ie\"", "{}", "[]"])
            {
                yield return Replaced(line, token, other);
                yield return Replaced(line, before, other);
            }

            foreach (string space in (string[])[" ", "\t", "\r", "  ", "\n", "/**/", "\u00a0", "\ufeff"])
            {
                yield return Replaced(line, before, space);
                yield return Replaced(line, after, space);
            }

            if (i + 1 < tokens.Count)
                yield return Replaced(line, new Piece(token.At, tokens[i + 1].End - token.At), [.. line.AsSpan(token.End, tokens[i + 1].Length), .. text]);
            if (text[0] != '"' || text.Length == 2) continue;

            for (int at = token.At + 1; at < token.End - 1; at++)
                if (line[at] < 128 && line[at] != '\\') yield return Replaced(line, new Piece(at, 1), $"\\u{(int)line[at]:x4}");
            foreach (string letter in (string[])["\\n", "\\\"", "\\\\", "\\/", "\\ud800", "\\udc00", "\\ud83d\\ude00", "\\u0000", "\\x", "\\", "é", "😀", "\u0001"])
            {
                yield return Replaced(line, new Piece(token.At + 1, 0), letter);
                yield return Replaced(line, new Piece(token.End - 1, 0), letter);
            }
        }

        foreach (List<Piece> members in Objects(line))
        {
            for (int i = 0; i < members.Count; i++)
            {
                Piece member = members[i];
                byte[] text = line[member.At..member.End];
                yield return Without(line, members, i);
                foreach (Piece other in members)
                {
                    yield return Replaced(line, new Piece(other.At, 0), [.. text, (byte)',']);
                    if (other.At > member.At)
                        yield return Replaced(Replaced(line, other, text), member, line.AsSpan(other.At, other.Length));
                }

                byte[] key = line[member.At..(Array.IndexOf(line, (byte)':', member.At) + 1)];
                foreach (string value in (string[])["0", "1", "\"x\"", "null", "[1]"])
                {
                    byte[] again = [.. key, .. Encoding.UTF8.GetBytes(value)];
                    yield return Replaced(line, new Piece(member.At, 0), [.. again, (byte)',']);
                    yield return Replaced(line, new Piece(member.End, 0), [(byte)',', .. again]);
                }
            }
        }
    }
}

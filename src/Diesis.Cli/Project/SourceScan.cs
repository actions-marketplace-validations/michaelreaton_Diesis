// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;

namespace Diesis.Cli.Project;

/// <summary>A place in a source file where a theorem is stated.</summary>
/// <param name="Column">Counted from zero, in characters as Lean counts them.</param>
/// <param name="Name">The name as it is written there, without any namespace around it.</param>
/// <param name="IsCertain">False for a <c>lemma</c> in the middle of a line. Without Mathlib that word is a name like any other.</param>
internal readonly record struct StatedTheorem(int Line, int Column, string Name, bool IsCertain);

/// <summary>
/// Finds the theorems a source file states, without understanding Lean: the word <c>theorem</c>
/// or <c>lemma</c> with a name after it, outside of comments and strings.
/// </summary>
/// <remarks>
/// It exists to notice a theorem that Lean reported an error for and left out while the
/// file still compiled. A new notation can state a theorem in ways it does not see.
/// </remarks>
internal static class SourceScan
{
    /// <param name="examples">How many times <c>example</c> stands there, whose proofs Lean does not store.</param>
    public static List<StatedTheorem> Theorems(string source, out int examples)
    {
        var found = new List<StatedTheorem>();
        examples = 0;
        int line = 1, column = 0, at = 0;
        // Whether the character before belongs to a word, a quoted name or a longer name.
        bool inside = false;
        while (at < source.Length)
        {
            ReadOnlySpan<char> rest = source.AsSpan(at);
            if (rest.StartsWith("--"))
            {
                int end = rest.IndexOf('\n');
                Skip(end < 0 ? rest.Length : end);
            }
            else if (rest.StartsWith("/-"))
            {
                Skip(CommentLength(rest));
            }
            else if (rest[0] == '"')
            {
                Skip(StringLength(rest));
            }
            else if (rest[0] == 'r' && !inside && RawStringLength(rest) is > 0 and int raw)
            {
                Skip(raw);
            }
            else if (rest[0] == '\'' && !inside && CharacterLength(rest) is > 0 and int character)
            {
                Skip(character);
            }
            else if (rest.StartsWith("`("))
            {
                // A piece of syntax that a macro puts together. A theorem in it is a pattern for one.
                Skip(QuotationLength(rest));
            }
            else if (rest[0] == '«')
            {
                int end = rest.IndexOf('»');
                Skip(end < 0 ? rest.Length : end + 1);
                inside = true;
            }
            else if (IsWord(rest[0]) && !inside)
            {
                int length = 1;
                while (length < rest.Length && IsWord(rest[length])) length++;
                ReadOnlySpan<char> word = rest[..length];
                if (word is "example")
                {
                    examples++;
                }
                else if (word is "theorem" or "lemma" && NameAfter(rest[length..]) is { Length: > 0 } name and not "in")
                {
                    found.Add(new StatedTheorem(line, column, name, word is "theorem" || CanBeginAfter(source.AsSpan(0, at))));
                }
                Skip(length);
                inside = true;
            }
            else
            {
                inside = IsWord(rest[0]) || rest[0] is '.' or '`' or '$' or '#';
                Skip(1);
            }
        }
        return found;

        void Skip(int length)
        {
            if (length > 1) inside = false;
            for (int end = at + length; at < end; at++)
            {
                if (source[at] == '\n')
                {
                    line++;
                    column = 0;
                }
                else if (!char.IsLowSurrogate(source[at]))
                {
                    column++;
                }
            }
        }
    }

    // Whether a declaration can begin here: at the beginning of a line, or after what can stand before one.
    private static bool CanBeginAfter(ReadOnlySpan<char> before)
    {
        ReadOnlySpan<char> line = before[(before.LastIndexOf('\n') + 1)..].TrimEnd();
        if (line.IsEmpty || line.EndsWith("]") || line.EndsWith("-/")) return true;
        return line[(line.LastIndexOfAny(' ', '\t') + 1)..] is "private" or "protected" or "public" or "noncomputable" or "nonrec" or "unsafe" or "partial" or "in";
    }

    // `( … ) to the parenthesis that closes it. The others in it come in pairs, but for those in comments and strings.
    private static int QuotationLength(ReadOnlySpan<char> text)
    {
        int depth = 0;
        for (int i = 1; i < text.Length; i++)
        {
            ReadOnlySpan<char> rest = text[i..];
            if (rest.StartsWith("--")) i += (rest.IndexOf('\n') is >= 0 and int end ? end : rest.Length) - 1;
            else if (rest.StartsWith("/-")) i += CommentLength(rest) - 1;
            else if (rest[0] == '"') i += StringLength(rest) - 1;
            else if (rest[0] == '\'' && CharacterLength(rest) is > 0 and int character) i += character - 1;
            else if (rest[0] == '(') depth++;
            else if (rest[0] == ')' && --depth == 0) return i + 1;
        }
        // It does not end, so it was not what it looked like.
        return 2;
    }

    // Comments of this kind can stand in each other.
    private static int CommentLength(ReadOnlySpan<char> text)
    {
        int depth = 0;
        for (int i = 0; i + 1 < text.Length; i++)
        {
            if (text[i] == '/' && text[i + 1] == '-')
            {
                depth++;
                i++;
            }
            else if (text[i] == '-' && text[i + 1] == '/')
            {
                i++;
                if (--depth == 0) return i + 1;
            }
        }
        return text.Length;
    }

    private static int StringLength(ReadOnlySpan<char> text)
    {
        for (int i = 1; i < text.Length; i++)
        {
            if (text[i] == '\\') i++;
            else if (text[i] == '"') return i + 1;
        }
        return text.Length;
    }

    // r"…" and r#"…"#, with as many # behind as before. Zero when it is something else.
    private static int RawStringLength(ReadOnlySpan<char> text)
    {
        int marks = 0;
        while (1 + marks < text.Length && text[1 + marks] == '#') marks++;
        if (1 + marks >= text.Length || text[1 + marks] != '"') return 0;
        int begin = marks + 2;
        for (int i = begin; i < text.Length; i++)
        {
            if (text[i] != '"') continue;
            int behind = 0;
            while (behind < marks && i + 1 + behind < text.Length && text[i + 1 + behind] == '#') behind++;
            if (behind == marks) return i + 1 + marks;
        }
        return text.Length;
    }

    // 'a', '\n', '\'' or '\u{1F600}'. Zero when the quote is something else.
    private static int CharacterLength(ReadOnlySpan<char> text)
    {
        if (text.Length < 3) return 0;
        if (text[1] == '\\')
        {
            int end = text[3..].IndexOf('\'');
            return end is >= 0 and <= 10 ? end + 4 : 0;
        }
        int length = char.IsHighSurrogate(text[1]) ? 2 : 1;
        return text.Length > length + 1 && text[length + 1] == '\'' ? length + 2 : 0;
    }

    private static string NameAfter(ReadOnlySpan<char> text)
    {
        int at = 0;
        while (at < text.Length)
        {
            if (char.IsWhiteSpace(text[at])) at++;
            else if (text[at..].StartsWith("/-")) at += CommentLength(text[at..]);
            else if (text[at..].StartsWith("--")) at += text[at..].IndexOf('\n') is >= 0 and int end ? end : text.Length - at;
            else break;
        }
        int from = at;
        while (at < text.Length)
        {
            if (text[at] == '«')
            {
                int close = text[at..].IndexOf('»');
                if (close < 0) return "";
                at += close + 1;
            }
            else if (IsWord(text[at]) || (text[at] == '.' && at > from && at + 1 < text.Length && (IsWord(text[at + 1]) || text[at + 1] == '«')))
            {
                at++;
            }
            else
            {
                break;
            }
        }
        return text[from..at].ToString();
    }

    // Letters of every script, digits, and the few signs Lean allows in a name. Indices such as ₁ are digits of another kind.
    private static bool IsWord(char c)
        => char.IsLetterOrDigit(c) || c is '_' or '\'' or '!' or '?' || c is >= '\u2080' and <= '\u209C' || char.IsSurrogate(c);
}

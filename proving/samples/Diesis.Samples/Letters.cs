// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Globalization;
using System.Text;

namespace Diesis.Samples;

/// <summary>What kind of character one is.</summary>
internal static class Letters
{
    public static bool Letter(char c) => char.IsLetter(c);
    public static bool Digit(char c) => char.IsDigit(c);
    public static bool LetterOrDigit(char c) => char.IsLetterOrDigit(c);
    public static bool Upper(char c) => char.IsUpper(c);
    public static bool Lower(char c) => char.IsLower(c);
    public static bool WhiteSpace(char c) => char.IsWhiteSpace(c);
    public static bool WhiteSpaceOfARune(char c) => !char.IsSurrogate(c) && Rune.IsWhiteSpace(new Rune(c));
    public static bool Punctuation(char c) => char.IsPunctuation(c);
    public static bool Symbol(char c) => char.IsSymbol(c);
    public static bool Number(char c) => char.IsNumber(c);
    public static bool Control(char c) => char.IsControl(c);
    public static bool Separator(char c) => char.IsSeparator(c);
    public static UnicodeCategory Kind(char c) => char.GetUnicodeCategory(c);
    public static UnicodeCategory KindByNumber(int code) => CharUnicodeInfo.GetUnicodeCategory(code);
    public static bool OfAscii(char c) => char.IsAsciiLetterOrDigit(c) || char.IsAsciiHexDigit(c) || char.IsBetween(c, '#', '%');
}

/// <summary>The same for one character of a text. .NET 10 and 11 have other code for the first question, so there is no text of a model for both.</summary>
internal static class LettersOfAText
{
    public static bool LetterAt(string s, int i) => char.IsLetter(s, i);
    public static bool WhiteSpaceAt(string s, int i) => char.IsWhiteSpace(s, i);
}

/// <summary>What programs ask with them.</summary>
internal static class Names
{
    public static bool IsName(string s) { foreach (char c in s) if (!char.IsLetterOrDigit(c) && c != '_') return false; return s.Length > 0; }
    public static string? OrDefault(string? s, string? other) => string.IsNullOrWhiteSpace(s) ? other : s;
    public static int Digits(string s) { int count = 0; foreach (char c in s) if (char.IsDigit(c)) count++; return count; }
    public static int FirstWhiteSpace(string s) { for (int i = 0; i < s.Length; i++) if (char.IsWhiteSpace(s[i])) return i; return -1; }
    public static int Words(string s) { int words = 0; bool isInside = false; foreach (char c in s) { bool isLetter = char.IsLetter(c); if (isLetter && !isInside) words++; isInside = isLetter; } return words; }
}

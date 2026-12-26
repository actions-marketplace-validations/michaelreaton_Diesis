// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.Text;
using System.Text.Json;
using Diesis.Cli.Compare;

namespace Diesis.Cli.Project;

/// <summary>What one finding is about. The names are those of the JSON answer.</summary>
internal enum FindingKind
{
    /// <summary>A source file has another text than when it was compiled.</summary>
    SourceChanged,

    /// <summary>A module was compiled against an older version of another.</summary>
    ImportChanged,

    /// <summary>A source file of the library has no compiled module.</summary>
    NotCompiled,

    /// <summary>A compiled module cannot be used: damaged, incomplete, there twice, or not what Lake wrote.</summary>
    CompiledFile,

    /// <summary>Two modules declare one name with two meanings.</summary>
    NameClash,

    /// <summary>The source states a theorem that the compiled module does not have.</summary>
    TheoremMissing,

    /// <summary>A proof is unfinished.</summary>
    Sorry,

    /// <summary>A theorem rests on an axiom that is none of Lean's three.</summary>
    Axiom,

    /// <summary>The kernel does not accept a declaration.</summary>
    Rejected,

    /// <summary>The kernel reached no verdict.</summary>
    Declined,

    /// <summary>There is nothing the answer could be about.</summary>
    Nothing,
}

/// <summary>One thing that stands against a PASS.</summary>
/// <param name="File">The source file, relative to the project folder.</param>
/// <param name="Line">Its line, counted from one, or 0 when the finding is about the whole file.</param>
/// <param name="Text">What is wrong, in one sentence and in names from the source.</param>
internal sealed record Finding(FindingKind Kind, string Text, string? Declaration = null, string? File = null, int Line = 0);

/// <summary>The answer about a project: one word, one line, and what a person has to know.</summary>
/// <remarks>
/// The text and the JSON carry the same facts. The text shows at most <see cref="ShownFindings"/>
/// findings and says how to get the rest.
/// </remarks>
internal sealed class Answer
{
    public const string Schema = "diesis-project-v1";

    /// <summary>How many findings and how many notes the text shows unless all are asked for.</summary>
    public const int ShownFindings = 8;

    /// <summary>How many names one list of the text shows unless all are asked for.</summary>
    public const int ShownNames = 5;

    /// <summary>How long a sentence of the text can be before it is cut.</summary>
    public const int ShownCharacters = 400;

    public required int ExitCode { get; init; }

    /// <summary>What was found or checked, in one sentence.</summary>
    public required string Summary { get; init; }

    public IReadOnlyList<Finding> Findings { get; init; } = [];

    /// <summary>Theorems that hold because their hypotheses never do. Not finding one means nothing.</summary>
    public IReadOnlyList<EmptyTheorem> SayNothing { get; init; } = [];

    /// <summary>What differs from the last run that passed, or null when nothing is known of one.</summary>
    public SinceLastAccepted? Since { get; init; }

    /// <summary>What a reader could take for checked and is not, though nothing is wrong with it.</summary>
    public IReadOnlyList<string> Notes { get; init; } = [];

    /// <summary>The one thing to do next, when there is one.</summary>
    public string? Next { get; init; }

    public string? LeanVersion { get; init; }

    public IReadOnlyList<string> Modules { get; init; } = [];

    /// <summary>The theorems the answer is about, with their places and the axioms each rests on.</summary>
    public IReadOnlyList<CheckedTheorem> Theorems { get; init; } = [];

    /// <summary>How many declarations the kernel checked, those the theorems rest on included.</summary>
    public int Declarations { get; init; }

    /// <summary>Whether a second kernel came to the same verdict.</summary>
    public bool CheckedTwice { get; init; }

    /// <summary>What the second kernel said, or why it said nothing. Null when it was not asked.</summary>
    public string? SecondOpinion { get; init; }

    public string Word => ExitCode switch
    {
        CheckExport.ExitAccepted => "PASS",
        CheckExport.ExitRejected => "REJECTED",
        CheckExport.ExitDeclined => "DECLINED",
        CheckExport.ExitRefused => "REFUSED",
        _ => "NO ANSWER",
    };

    public string ToText(bool all)
    {
        var text = new StringBuilder();
        text.Append(Word).Append("  ").Append(Sentence(Summary)).Append('\n');
        int shown = all ? int.MaxValue : ShownFindings;
        for (int i = 0; i < Findings.Count && i < shown; i++)
        {
            Finding finding = Findings[i];
            text.Append("  ");
            if (finding.File is { } file)
            {
                text.Append(SafeText.Of(file));
                if (finding.Line > 0) text.Append(CultureInfo.InvariantCulture, $":{finding.Line}");
                text.Append("  ");
            }
            text.Append(Sentence(finding.Text)).Append('\n');
        }
        if (Findings.Count > shown) text.Append(CultureInfo.InvariantCulture, $"  and {Findings.Count - shown} more (--all shows them)\n");
        for (int i = 0; i < SayNothing.Count && i < shown; i++)
            text.Append(CultureInfo.InvariantCulture, $"  {SafeText.Of(SayNothing[i].File)}:{SayNothing[i].Line}  ").Append(Sentence(SayNothing[i].ToText())).Append('\n');
        if (SayNothing.Count > shown) text.Append(CultureInfo.InvariantCulture, $"  and {SayNothing.Count - shown} more that say nothing (--all shows them)\n");
        if (Since is { IsNothing: false } since) text.Append("  ").Append(Sentence(since.ToText(all ? int.MaxValue : ShownNames))).Append('\n');
        for (int i = 0; i < Notes.Count && i < shown; i++) text.Append("  note: ").Append(Sentence(Notes[i])).Append('\n');
        if (Notes.Count > shown) text.Append(CultureInfo.InvariantCulture, $"  and {Notes.Count - shown} more notes (--all shows them)\n");
        if (Next is { } next) text.Append("Next: ").Append(Sentence(next)).Append('\n');
        return text.ToString();

        string Sentence(string sentence) => all ? SafeText.Of(sentence) : SafeText.Cut(SafeText.Of(sentence), ShownCharacters);
    }

    public void WriteJson(Stream output)
    {
        using var w = new Utf8JsonWriter(output, new JsonWriterOptions { Indented = true });
        w.WriteStartObject();
        w.WriteString("schema", Schema);
        w.WriteString("verdict", Gate.VerdictText(ExitCode));
        w.WriteNumber("exitCode", ExitCode);
        w.WriteString("summary", Summary);
        w.WriteString("kernel", KernelIdentity.Value);
        w.WriteString("kernelFor", LeanProfile.Version);
        w.WriteString("lean", LeanVersion);
        w.WriteBoolean("checkedTwice", CheckedTwice);
        w.WriteString("secondOpinion", SecondOpinion);
        w.WriteStartArray("findings");
        foreach (Finding finding in Findings)
        {
            w.WriteStartObject();
            w.WriteString("kind", JsonNamingPolicy.KebabCaseLower.ConvertName(finding.Kind.ToString()));
            w.WriteString("declaration", finding.Declaration);
            w.WriteString("file", finding.File);
            if (finding.Line > 0) w.WriteNumber("line", finding.Line);
            else w.WriteNull("line");
            w.WriteString("text", finding.Text);
            w.WriteEndObject();
        }
        w.WriteEndArray();
        w.WriteString("next", Next);
        w.WriteStartArray("notes");
        foreach (string note in Notes) w.WriteStringValue(note);
        w.WriteEndArray();
        w.WriteStartArray("sayNothing");
        foreach (EmptyTheorem theorem in SayNothing)
        {
            w.WriteStartObject();
            w.WriteString("name", theorem.Name);
            w.WriteString("file", theorem.File);
            w.WriteNumber("line", theorem.Line);
            Names("hypotheses", theorem.Hypotheses);
            w.WriteEndObject();
        }
        w.WriteEndArray();
        if (Since is { } since)
        {
            w.WriteStartObject("sinceLastAccepted");
            w.WriteString("when", since.When);
            Names("new", since.New);
            Names("otherMeaning", since.OtherMeaning);
            Names("because", since.Because);
            Names("gone", since.Gone);
            w.WriteEndObject();
        }
        else w.WriteNull("sinceLastAccepted");
        w.WriteStartArray("modules");
        foreach (string module in Modules) w.WriteStringValue(module);
        w.WriteEndArray();
        w.WriteNumber("declarationsChecked", Declarations);
        w.WriteStartArray("theorems");
        foreach (CheckedTheorem theorem in Theorems)
        {
            w.WriteStartObject();
            w.WriteString("name", theorem.Name);
            w.WriteString("file", theorem.File);
            w.WriteNumber("line", theorem.Line);
            w.WriteStartArray("axioms");
            foreach (string axiom in theorem.Axioms) w.WriteStringValue(axiom);
            w.WriteEndArray();
            w.WriteEndObject();
        }
        w.WriteEndArray();
        w.WriteEndObject();

        void Names(string property, IReadOnlyList<string> names)
        {
            w.WriteStartArray(property);
            foreach (string name in names) w.WriteStringValue(name);
            w.WriteEndArray();
        }
    }
}

/// <summary>A theorem from whose hypotheses alone the kernel has accepted a proof of <c>False</c>.</summary>
/// <param name="Hypotheses">The names of those that contradict each other, as far as they have one.</param>
internal sealed record EmptyTheorem(string Name, string File, int Line, IReadOnlyList<string> Hypotheses)
{
    public string ToText() => $"{Name} says nothing: " + (Hypotheses.Count switch
    {
        0 => "its hypotheses contradict each other",
        1 => $"its hypothesis {Hypotheses[0]} can never hold",
        _ => $"its hypotheses {string.Join(", ", Hypotheses)} contradict each other",
    }) + " (the kernel checked a proof of False from " + (Hypotheses.Count == 1 ? "it)" : "them)");
}

/// <summary>A theorem the kernel accepted, and the axioms it rests on.</summary>
internal sealed record CheckedTheorem(string Name, string File, int Line, IReadOnlyList<string> Axioms);

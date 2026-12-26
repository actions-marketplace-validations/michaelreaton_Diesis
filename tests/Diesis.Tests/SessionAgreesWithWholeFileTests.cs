// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Text.Json.Nodes;
using Diesis.Kernel;
using Diesis.Tests.Rulebook;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// A file cut in two, the first part the base of a session and the rest a question, is answered
/// as the whole file is: the verdict, the declaration it fails at and the reason, and
/// for what is accepted every statement and every axiom.
/// </summary>
public sealed class SessionAgreesWithWholeFileTests : SessionComparison
{
    [Theory]
    [InlineData("gate-a.ndjson")]
    [InlineData("gate-b.ndjson")]
    public void Wherever_a_file_is_cut_the_answer_is_that_of_the_whole(string fixture)
    {
        ExportModel model = ExportModel.Load(ExportText.FixturePath(fixture));
        string all = model.Write();
        string[] names = DeclaredNames(all);
        CheckResult whole = ProofChecker.Check(Write(all), new CheckOptions { Names = names });
        Assert.Equal(CheckVerdict.Accepted, whole.Verdict);
        for (int cut = 0; cut <= model.Declarations.Count; cut++)
        {
            ProofSession session = ProofSession.Open(Write(Part(model, 0, cut), "base.ndjson"), new CheckOptions { Threads = 1 + cut % 2 });
            Assert.Equal(CheckVerdict.Accepted, session.Base.Verdict);
            string rest = Part(model, cut, int.MaxValue);
            for (int time = 0; time < 2; time++)
            {
                CheckResult result = Ask(session, rest, new QuestionOptions { Names = names });
                Assert.True(result.Verdict == CheckVerdict.Accepted, $"cut {cut}: {result.FailedDeclaration} {result.Reason}");
                AssertSame(whole.Declarations, result.Declarations, $"{fixture}, cut {cut}");
            }
        }
    }

    /// <summary>Lean's built-ins, some of them admitted with the base and some with the question.</summary>
    [Theory]
    [InlineData(0)]
    [InlineData(1)]
    [InlineData(2)]
    [InlineData(3)]
    public void Built_ins_can_come_with_the_base_or_with_the_question(int part)
    {
        ExportModel model = ExportModel.Parse(LeanCorePrelude.Text());
        string all = model.Write();
        string[] names = DeclaredNames(all);
        CheckResult whole = ProofChecker.Check(Write(all), new CheckOptions { Names = names });
        Assert.Equal(CheckVerdict.Accepted, whole.Verdict);
        int count = model.Declarations.Count;
        for (int cut = count * part / 4; cut < count * (part + 1) / 4; cut += 1 + count / 13)
        {
            ProofSession session = ProofSession.Open(Write(Part(model, 0, cut), "base.ndjson"));
            Ask(session, new ExportBuilder().Text);
            Dictionary<string, UInt128> before = SessionLeavesBaseAloneTests.Everything(ProofSessionTests.Engine(session));
            // The first declaration alone and all of them.
            foreach (string question in (string[])[Part(model, cut, 1), Part(model, cut, int.MaxValue)])
            {
                CheckResult result = Ask(session, question);
                Assert.True(result.Verdict == CheckVerdict.Accepted, $"cut {cut}: {result.FailedDeclaration} {result.Reason}");
                AssertSame(whole.Declarations.Where(d => result.Declarations.ContainsKey(d.Key)).ToDictionary(), result.Declarations, $"cut {cut}");
            }
            // Above all which built-ins it has.
            SessionLeavesBaseAloneTests.AssertSame(before, SessionLeavesBaseAloneTests.Everything(ProofSessionTests.Engine(session)));
        }
    }

    /// <summary>
    /// <c>leanexport</c> writes terms that differ only in the annotation of a binder as one, the first it
    /// meets. So two exports from one Lean can give the same declaration other annotations.
    /// </summary>
    [Theory]
    [InlineData("implicit", "default")]
    [InlineData("default", "strictImplicit")]
    public void A_declaration_is_the_same_whatever_the_annotations_of_its_binders(string from, string to)
    {
        ExportModel model = ExportModel.Load(ExportText.FixturePath("gate-a.ndjson"));
        string text = model.Write(), other = text.Replace($"\"binderInfo\":\"{from}\"", $"\"binderInfo\":\"{to}\"", StringComparison.Ordinal);
        Assert.NotEqual(text, other);
        string[] names = DeclaredNames(text);
        ProofSession session = ProofSession.Open(Write(text, "base.ndjson"));
        CheckResult same = Ask(session, text, new QuestionOptions { Names = names }), result = Ask(session, other, new QuestionOptions { Names = names });
        Assert.True(result.Verdict == CheckVerdict.Accepted, $"{result.FailedDeclaration} {result.Reason}");
        AssertSame(same.Declarations, result.Declarations, to);
    }

    /// <summary>
    /// A byte array literal and the term it stands for compute the same, and Lean tells them
    /// apart where a question repeats a definition of the base.
    /// </summary>
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_byte_array_literal_is_repeated_as_a_literal_and_as_nothing_else(bool literal)
    {
        if (!LeanProfile.Renovated) return;
        string Text(bool asLiteral)
        {
            var book = new Book(LeanProfile.Version);
            BuiltinRows.DefinedBytes(asLiteral)(book);
            return book.Text;
        }
        ProofSession session = ProofSession.Open(Write(Text(literal), "base.ndjson"));
        Assert.True(session.Base.Verdict == CheckVerdict.Accepted, session.Base.Reason);
        CheckResult same = Ask(session, Text(literal)), other = Ask(session, Text(!literal));
        Assert.True(same.Verdict == CheckVerdict.Accepted, same.Reason);
        Assert.Equal((CheckVerdict.Rejected, "written"), (other.Verdict, other.FailedDeclaration));
    }

    /// <summary>How a file has to be written is one question for a whole file and for a session, whatever the answer is.</summary>
    [Fact]
    public void Records_written_in_another_way_get_the_answer_of_a_whole_file()
    {
        ExportModel model = ExportModel.Load(ExportText.FixturePath("gate-a.ndjson"));
        ProofSession session = ProofSession.Open(Write(Part(model, 0, 0), "base.ndjson"));
        Assert.Equal(CheckVerdict.Accepted, session.Base.Verdict);
        string[] lines = model.Write().TrimEnd('\n').Split('\n');

        // One record of each kind, by the names of its first two members.
        int[] kinds = [.. Enumerable.Range(0, lines.Length).GroupBy(i => string.Join(' ', JsonNode.Parse(lines[i])!.AsObject().Take(2).Select(static m => m.Key))).Select(static g => g.First())];
        int asked = 0, refused = 0;
        foreach (int at in kinds)
        {
            foreach (string written in Rewritten(lines[at]).Prepend(lines[at] + "\n"))
            {
                string text = string.Join('\n', [.. lines[..at], written, .. lines[(at + 1)..]]) + "\n";
                CheckResult whole = ProofChecker.Check(Write(text)), result = Ask(session, text);
                Assert.True(whole.Verdict == result.Verdict && whole.FailedDeclaration == result.FailedDeclaration && SaysTheSame(whole.Reason, result.Reason),
                    $"line {at + 1}: {written}\nwhole: {whole.Verdict} {whole.FailedDeclaration} {whole.Reason}\nsession: {result.Verdict} {result.FailedDeclaration} {result.Reason}");
                asked++;
                if (whole.Verdict != CheckVerdict.Accepted) refused++;
            }
        }
        Assert.True(asked > 60 && refused > 20, $"{asked} questions, {refused} not accepted");
    }

    // The record with each member left out, written twice, or with a number in another form, at every depth.
    private static IEnumerable<string> Rewritten(string line)
    {
        yield return " " + line;
        yield return line[..^1] + ",\"more\":1}";
        for (int i = 0; i < line.Length; i++)
        {
            if (line[i] is not ('{' or ',') || i + 1 >= line.Length || line[i + 1] != '"') continue;
            int colon = line.IndexOf("\":", i, StringComparison.Ordinal) + 1, end = colon + 1, depth = 0;
            for (bool text = false; end < line.Length; end++)
            {
                char c = line[end];
                if (c == '"' && line[end - 1] != '\\') text = !text;
                if (text) continue;
                if (depth == 0 && c is ',' or '}') break;
                if (c is '{' or '[') depth++;
                if (c is '}' or ']') depth--;
            }
            string member = line[(i + 1)..end];
            yield return line[..end] + "," + member + line[end..];
            yield return line[i] == '{' ? line[..(i + 1)] + line[(line[end] == ',' ? end + 1 : end)..] : line[..i] + line[end..];
            if (char.IsAsciiDigit(line[end - 1]) && line[colon + 1] != '"')
            {
                yield return line[..end] + "e0" + line[end..];
                yield return line[..end] + ".0" + line[end..];
                yield return line[..(colon + 1)] + "0" + line[(colon + 1)..];
                yield return line[..(colon + 1)] + "70000" + line[end..];
            }
        }
    }

    /// <summary>What a type states about itself and the kernel does not derive.</summary>
    [Theory]
    [InlineData("\"cidx\":1", "\"cidx\":7")]
    [InlineData("\"cidx\":0", "\"cidx\":1")]
    [InlineData("\"numFields\":0,\"numParams\":0", "\"numFields\":0,\"numParams\":1")]
    [InlineData("\"numFields\":0", "\"numFields\":2")]
    [InlineData("\"numIndices\":0,\"numNested\"", "\"numIndices\":1,\"numNested\"")]
    [InlineData("\"numMinors\":2", "\"numMinors\":3")]
    [InlineData("\"numMotives\":1", "\"numMotives\":2")]
    [InlineData("\"nfields\":0", "\"nfields\":1")]
    [InlineData("\"k\":false", "\"k\":true")]
    [InlineData("\"isRec\":false", "\"isRec\":true")]
    [InlineData("\"types\":[{\"all\":[", "\"types\":[{\"all\":[0,")]
    [InlineData("\"isUnsafe\":false,\"levelParams\":[],\"name\"", "\"isUnsafe\":true,\"levelParams\":[],\"name\"")]
    public void A_type_with_a_wrong_record_gets_the_verdict_of_the_whole_file(string stated, string wrong)
    {
        string right = new ExportBuilder().Enumeration("E", ["a", "b"]).Text;
        int at = right.IndexOf(stated, StringComparison.Ordinal);
        Assert.True(at > 0, right);
        string changed = right[..at] + wrong + right[(at + stated.Length)..];

        CheckResult whole = ProofChecker.Check(Write(changed));
        CheckResult result = Ask(ProofSession.Open(ExportText.FixturePath("gate-a.ndjson")), changed);
        Assert.Equal((whole.Verdict, whole.FailedDeclaration, whole.Reason), (result.Verdict, result.FailedDeclaration, result.Reason));
    }
}

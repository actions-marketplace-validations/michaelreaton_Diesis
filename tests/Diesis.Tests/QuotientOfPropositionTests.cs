// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0
using System;
using System.Collections.Generic;
using System.IO;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Two proofs of different statements at the same place, where the statements are equal only in
/// two steps: Lean compares them and finds no equality. Up to Lean 4.37 a quotient of a
/// proposition can say so in a file. In 4.38 such a quotient is no proposition, and its members
/// are not equal to begin with. The file starts with a real export.
/// </summary>
public sealed class QuotientOfPropositionTests : IDisposable
{
    private readonly string _directory = Directory.CreateTempSubdirectory("diesis-quotient-").FullName;

    public void Dispose() => Directory.Delete(_directory, recursive: true);

    /// <summary>Adds deduplicated records to a real export, as the exporter writes them.</summary>
    private sealed class Writer
    {
        private readonly ExportText _text = ExportText.Load("gate-a.ndjson");
        private readonly Dictionary<string, int> _known = [];
        private int _names, _levels, _exprs;

        public Writer()
        {
            _names = _text.NextIndex("in");
            _levels = _text.NextIndex("il");
            _exprs = _text.NextIndex("ie");
            foreach (string line in _text.Lines)
            {
                foreach (string key in (string[])["\"in\":", "\"il\":", "\"ie\":"])
                {
                    int at = line.IndexOf(key, StringComparison.Ordinal);
                    if (at < 0) continue;
                    int end = at + key.Length;
                    int start = end;
                    while (end < line.Length && char.IsDigit(line[end])) end++;
                    string body = line.Remove(at, end - at).Replace("{,", "{", StringComparison.Ordinal).Replace(",}", "}", StringComparison.Ordinal);
                    _known.TryAdd(key + body, int.Parse(line[start..end], System.Globalization.CultureInfo.InvariantCulture));
                }
            }
        }

        private int Add(string key, string body, ref int next)
        {
            if (_known.TryGetValue($"\"{key}\":{{{body}}}", out int known)) return known;
            _text.Lines.Add($"{{{body},\"{key}\":{next}}}");
            _known[$"\"{key}\":{{{body}}}"] = next;
            return next++;
        }

        public int Name(string name)
        {
            int pre = 0;
            foreach (string part in name.Split('.')) pre = Add("in", $"\"str\":{{\"pre\":{pre},\"str\":\"{part}\"}}", ref _names);
            return pre;
        }

        public static int Zero => 0;
        public int Succ(int level) => Add("il", $"\"succ\":{level}", ref _levels);
        public int Sort(int level) => Add("ie", $"\"sort\":{level}", ref _exprs);
        public int Var(int index) => Add("ie", $"\"bvar\":{index}", ref _exprs);
        public int Const(string name, params int[] levels) => Add("ie", $"\"const\":{{\"name\":{Name(name)},\"us\":[{string.Join(',', levels)}]}}", ref _exprs);
        public int Lam(int type, int body) => Add("ie", $"\"lam\":{{\"binderInfo\":\"default\",\"body\":{body},\"name\":{Name("x")},\"type\":{type}}}", ref _exprs);
        public int Pi(int type, int body) => Add("ie", $"\"forallE\":{{\"binderInfo\":\"default\",\"body\":{body},\"name\":{Name("x")},\"type\":{type}}}", ref _exprs);

        public int App(int function, params int[] arguments)
        {
            foreach (int argument in arguments) function = Add("ie", $"\"app\":{{\"arg\":{argument},\"fn\":{function}}}", ref _exprs);
            return function;
        }

        private string Head(string name) => $"\"levelParams\":[],\"name\":{Name(name)}";

        public void Axiom(string name, int type) => _text.Lines.Add($"{{\"axiom\":{{\"isUnsafe\":false,{Head(name)},\"type\":{type}}}}}");

        public void Theorem(string name, int type, int value)
            => _text.Lines.Add($"{{\"thm\":{{\"all\":[{Name(name)}],{Head(name)},\"type\":{type},\"value\":{value}}}}}");

        public void Define(string name, int type, int value)
            => _text.Lines.Add($"{{\"def\":{{\"all\":[{Name(name)}],\"hints\":{{\"regular\":1}},{Head(name)},\"safety\":\"safe\",\"type\":{type},\"value\":{value}}}}}");

        public string Write(string directory, string file) => _text.Write(directory, file);
    }

    /// <summary>
    /// <c>D (look q)</c>, <c>D (look (Quot.mk r a))</c> and <c>D v</c>: the first and the second are
    /// equal if <c>q</c> is a proof, the second and the third by computing.
    /// </summary>
    private static Writer Start(out int middle)
    {
        var w = new Writer();
        int zero = Writer.Zero, one = w.Succ(zero), prop = w.Sort(zero), type = w.Sort(one);
        int Look(int x) => w.App(w.Const("D"), w.App(w.Const("look"), x));
        w.Axiom("A", prop);
        int a = w.Const("A");
        w.Axiom("R", w.Pi(a, w.Pi(a, prop)));
        w.Axiom("a", a);
        int quot = w.App(w.Const("Quot", zero), a, w.Const("R"));
        w.Axiom("q", quot);
        w.Axiom("T", type);
        w.Axiom("v", w.Const("T"));
        w.Axiom("D", w.Pi(w.Const("T"), type));
        w.Axiom("Good", w.Pi(type, prop));
        w.Axiom("E", type);
        w.Axiom("f", w.Pi(type, w.Pi(w.App(w.Const("Good"), w.Var(0)), w.Const("E"))));
        w.Axiom("Q", w.Pi(w.Const("E"), prop));
        // fun x => Quot.lift (fun _ => v) (fun _ _ _ => rfl) x
        int same = w.App(w.Const("Eq.refl", one), w.Const("T"), w.Const("v"));
        w.Define("look", w.Pi(quot, w.Const("T")), w.Lam(quot, w.App(w.Const("Quot.lift", zero, one), a, w.Const("R"), w.Const("T"),
            w.Lam(a, w.Const("v")), w.Lam(a, w.Lam(a, w.Lam(w.App(w.Const("R"), w.Var(1), w.Var(0)), same))), w.Var(0))));
        middle = Look(w.App(w.Const("Quot.mk", zero), a, w.Const("R"), w.Const("a")));
        w.Axiom("p1", w.App(w.Const("Good"), Look(w.Const("q"))));
        w.Axiom("p2", w.App(w.Const("Good"), w.App(w.Const("D"), w.Const("v"))));
        return w;
    }

    private (int Exit, string Text) Check(Writer w, string file, bool useValueChecker, string jobs)
    {
        (int exit, string output, string error) = Cli.RunWithKernel(useValueChecker, "--check-export", w.Write(_directory, file), "--jobs", jobs);
        return (exit, output + error);
    }

    // For the reason given, and not because the file is no export.
    private static void Refused((int Exit, string Text) answer, string declaration, string reason)
    {
        Assert.NotEqual(0, answer.Exit);
        Assert.Contains("FIRST FAILURE: " + declaration + " ", answer.Text, StringComparison.Ordinal);
        Assert.Contains(reason, answer.Text, StringComparison.Ordinal);
    }

    [Theory]
    [InlineData(true, "1")]
    [InlineData(false, "1")]
    [InlineData(true, "2")]
    public void Two_proofs_whose_statements_are_equal_in_two_steps_only_are_not_equal(bool useValueChecker, string jobs)
    {
        Writer w = Start(out int middle);
        w.Define("two", w.Const("E"), w.App(w.Const("f"), middle, w.Const("p2")));
        (int exit, string text) = Check(w, "start.ndjson", useValueChecker, jobs);
        Assert.True(exit == 0, text);

        w.Define("one", w.Const("E"), w.App(w.Const("f"), middle, w.Const("p1")));
        if (LeanProfile.Renovated)
        {
            Refused(Check(w, "one.ndjson", useValueChecker, jobs), "one", "argument type mismatch");
            return;
        }
        w.Axiom("given", w.App(w.Const("Q"), w.Const("one")));
        w.Theorem("again", w.App(w.Const("Q"), w.Const("one")), w.Const("given"));
        (exit, text) = Check(w, "again.ndjson", useValueChecker, jobs);
        Assert.True(exit == 0, text);

        w.Theorem("stated", w.App(w.Const("Q"), w.Const("two")), w.Const("given"));
        string? before = Environment.GetEnvironmentVariable("DIESIS_PROOF_ARGUMENTS");
        Environment.SetEnvironmentVariable("DIESIS_PROOF_ARGUMENTS", "0");
        try { Refused(Check(w, "stated.ndjson", useValueChecker, jobs), "stated", "value does not match declared type"); }
        finally { Environment.SetEnvironmentVariable("DIESIS_PROOF_ARGUMENTS", before); }
    }
}

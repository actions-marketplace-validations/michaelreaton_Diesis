// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using System.Security.Cryptography;
using System.Threading;
using System.Threading.Tasks;
using Diesis.Cli.Session;
using Diesis.Kernel;
using Diesis.Load;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Everything a session holds, field by field and array by array, is after hundreds of questions
/// what it was before them, but for the fields named here, none of which holds a judgment.
/// </summary>
public sealed class SessionLeavesBaseAloneTests
{
    /// <summary>What a question may change in the base, and why that is none of its answers.</summary>
    private static readonly Dictionary<string, string> MayChange = new()
    {
        ["ExprArena._blocksOfBranches"] = "memory for the terms of the next branch, written before it is read",
        ["CheckedBase._statements"] = "fingerprints of statements of the base, made when first asked for",
    };

    // Facts about the type and value of a constant as they are written, computed when first needed. A
    // constant of the base mentions constants of the base alone, so no question has a part in them.
    private static readonly HashSet<string> FactsOfConstant =
    [
        "AppliedBelowBinders", "BindersAbove", "NotProofBelow",
        "NotProofArgument", "NotProofBinders", "ProofArguments",
        "ProofArgumentsKnown", "Projection",
    ];

    private static bool IsFactOfConstant(FieldInfo field) => field.DeclaringType == typeof(ConstantInfo) && FactsOfConstant.Contains(field.Name);

    [Fact]
    public void No_question_changes_anything_of_the_base()
    {
        string original = ExportModel.Load(ExportText.FixturePath("gate-a.ndjson")).Write();
        ProofSession session = ProofSession.Open(ExportText.FixturePath("gate-a.ndjson"));
        CheckedBase kept = ProofSessionTests.Engine(session);
        // The first question marks the base as one that has branches.
        Ask(session, new ExportBuilder().Text);
        Dictionary<string, UInt128> before = Everything(kept);
        Assert.True(before.Count > 1000, $"only {before.Count} fields and arrays were found");

        var verdicts = new int[3];
        foreach (string question in Questions(original, seed: 7, count: 330)) verdicts[(int)Ask(session, question).Verdict]++;
        Assert.True(verdicts[1] > 50 && verdicts[2] > 20, string.Join(", ", verdicts));
        AssertSame(before, Everything(kept));

        // Several at a time, some of them ended by a fault, a limit or the caller.
        kept.BeforeDeclarationForTesting = name =>
        {
            if (name.Length % 5 == 0) throw new InvalidOperationException("planted");
        };
        Parallel.ForEach(Questions(original, seed: 8, count: 200), new ParallelOptions { MaxDegreeOfParallelism = 4 }, (question, _, i) =>
        {
            using var stop = new CancellationTokenSource();
            if (i % 7 == 0) stop.CancelAfter(1);
            try { Ask(session, question, new QuestionOptions { StepLimit = i % 3 == 0 ? 1 + i % 50 : null, CancellationToken = stop.Token }); }
            catch (Exception ex) when (ex is CheckerFaultException or OperationCanceledException) { }
        });
        kept.BeforeDeclarationForTesting = null;
        AssertSame(before, Everything(kept));
    }

    [Fact]
    public void A_type_of_a_question_writes_nothing_where_the_base_has_its_own()
    {
        // The names of both lie in one page of the tables the kernel reads constructors, recursors
        // and structures from.
        string path = Path.GetTempFileName();
        try
        {
            File.WriteAllText(path, new ExportBuilder().Enumeration("A", ["a"]).Text);
            ProofSession session = ProofSession.Open(path);
            Assert.Equal(CheckVerdict.Accepted, session.Base.Verdict);
            Ask(session, new ExportBuilder().Text);
            Dictionary<string, UInt128> before = Everything(ProofSessionTests.Engine(session));
            Assert.Equal(CheckVerdict.Accepted, Ask(session, new ExportBuilder().Enumeration("B", ["a"]).Text).Verdict);
            Assert.Equal(CheckVerdict.Rejected, Ask(session, new ExportBuilder().Enumeration("C", ["a", "b"], wrongRule: true).Text).Verdict);
            AssertSame(before, Everything(ProofSessionTests.Engine(session)));
        }
        finally
        {
            File.Delete(path);
        }
    }

    private static CheckResult Ask(ProofSession session, string question, QuestionOptions? options = null)
        => session.Check(new MemoryStream(System.Text.Encoding.UTF8.GetBytes(question)), options);

    // Changed declarations of the base, most definitions and theorems under names of their own, and types.
    internal static IEnumerable<string> Questions(string original, int seed, int count)
    {
        var random = new Random(seed);
        for (int i = 0; i < count; i++)
        {
            if (i % 5 == 0)
            {
                yield return new ExportBuilder().Enumeration("E" + random.Next(3), ["a", "b", "c"], wrongRule: i % 2 == 0).Text;
                continue;
            }
            ExportModel model = ExportModel.Parse(original);
            for (int edits = random.Next(0, 3); edits > 0; edits--) RandomEdits.Edit(model, random);
            ExportModel.Node[] some = [.. model.Declarations.Where(d => ExportModel.KindOf(d) is "thm" or "def" ? random.Next(3) == 0 : random.Next(60) == 0)];
            foreach (ExportModel.Node declaration in some)
            {
                if (ExportModel.KindOf(declaration) is not ("thm" or "def") || random.Next(20) == 0) continue;
                ExportModel.Node old = declaration["name"], name = model.Name("mine" + random.Next(1000));
                for (int part = 0; part < declaration.Parts.Count; part++)
                    if (ReferenceEquals(declaration.Parts[part], old)) declaration.Parts[part] = name;
            }
            model.PartsBackwards = false;
            model.Declarations.Clear();
            model.Declarations.AddRange(some);
            yield return model.Write();
        }
    }

    internal static void AssertSame(Dictionary<string, UInt128> before, Dictionary<string, UInt128> after)
    {
        string[] changed = [.. before.Keys.Union(after.Keys).Where(k => !before.TryGetValue(k, out UInt128 b) || !after.TryGetValue(k, out UInt128 a) || a != b)];
        Assert.True(changed.Length == 0, $"{changed.Length} places changed, among them {string.Join("\n", changed.Take(12))}");
    }

    // ---- the object graph ---------------------------------------------------------------------------

    // A digest of every field and array that can be reached, by the way that leads there.
    internal static Dictionary<string, UInt128> Everything(object root)
    {
        var found = new Dictionary<string, UInt128>();
        var numbers = new Dictionary<object, int>(ReferenceEqualityComparer.Instance);
        var open = new Queue<(object At, string Way)>();
        int NumberOf(object at, string way)
        {
            if (numbers.TryGetValue(at, out int known)) return known;
            numbers.Add(at, numbers.Count);
            open.Enqueue((at, way));
            return numbers.Count - 1;
        }

        void Value(object? value, string way)
        {
            switch (value)
            {
                case null: found[way] = 0; break;
                case string text: found[way] = Digest(MemoryMarshal.AsBytes(text.AsSpan())); break;
                case Delegate or Type or MemberInfo or Thread: found[way] = 1; break;
                case not null when value.GetType() is { IsValueType: true } type:
                    if (type.IsPrimitive || type.IsEnum) found[way] = (UInt128)(uint)value.GetHashCode() + 2;
                    else foreach (FieldInfo field in Fields(type)) Value(field.GetValue(value), way + "." + field.Name);
                    break;
                default: found[way] = (UInt128)(uint)NumberOf(value!, way) + 5; break;
            }
        }

        NumberOf(root, root.GetType().Name);
        while (open.TryDequeue(out (object At, string Way) next))
        {
            if (next.At is Array array)
            {
                Type element = array.GetType().GetElementType()!;
                if (IsPlain(element)) found[next.Way + "[]"] = Digest(BytesOf(array));
                else
                {
                    int i = 0;
                    foreach (object? item in array) Value(item, $"{next.Way}[{i++}]");
                }
                continue;
            }
            foreach (FieldInfo field in Fields(next.At.GetType()))
            {
                if (MayChange.ContainsKey(field.DeclaringType!.Name + "." + field.Name) || IsFactOfConstant(field)) continue;
                Value(field.GetValue(next.At), next.Way + "." + field.Name);
            }
        }
        return found;
    }

    private static IEnumerable<FieldInfo> Fields(Type type)
    {
        for (Type? at = type; at is not null; at = at.BaseType)
            foreach (FieldInfo field in at.GetFields(BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.DeclaredOnly))
                if (!field.FieldType.IsPointer && !field.FieldType.IsByRef) yield return field;
    }

    private static bool IsPlain(Type type)
        => !(bool)typeof(RuntimeHelpers).GetMethod(nameof(RuntimeHelpers.IsReferenceOrContainsReferences))!.MakeGenericMethod(type).Invoke(null, null)!;

    private static ReadOnlySpan<byte> BytesOf(Array array)
    {
        int size = array.Length == 0 ? 0 : (int)typeof(Unsafe).GetMethod(nameof(Unsafe.SizeOf))!.MakeGenericMethod(array.GetType().GetElementType()!).Invoke(null, null)!;
        return MemoryMarshal.CreateReadOnlySpan(ref MemoryMarshal.GetArrayDataReference(array), checked(size * array.Length));
    }

    private static UInt128 Digest(ReadOnlySpan<byte> bytes) => MemoryMarshal.Read<UInt128>(SHA256.HashData(bytes));
}

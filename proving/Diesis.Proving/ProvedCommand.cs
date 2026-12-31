// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using Diesis.Cli;
using Diesis.Cli.Compare;

namespace Diesis.Proving;

/// <summary>
/// The account of a project: which claims are proved, how much time the old tests would take, and which methods have no theorem. It reads what the
/// test run has written, and the assemblies. It checks no proof itself.
/// </summary>
internal sealed class ProvedCommand(TextWriter output, TextWriter error)
{
    public const string Usage = "       diesis --proved <report folder> [<assembly.dll>...] [--all]";

    public static int Run(ReadOnlySpan<string> args, Func<string, Func<int>, int> guarded)
    {
        string[] plain = [.. args.ToArray().Where(static a => a != "--all")];
        if (plain.Length == 0 || plain.Any(static a => a.Length == 0 || a.StartsWith("--", StringComparison.Ordinal)))
        {
            Console.Error.WriteLine("usage:" + Usage[6..]);
            return CheckExport.ExitUsage;
        }
        bool all = plain.Length < args.Length;
        return guarded(plain[0], () => new ProvedCommand(Console.Out, Console.Error).Write(plain[0], plain[1..], all));
    }

    /// <param name="folder">Where the test run has written what it found.</param>
    /// <param name="assemblies">The files whose methods are counted.</param>
    /// <param name="all">Whether to write each statement and each method.</param>
    /// <returns>The exit status of the program.</returns>
    public int Write(string folder, string[] assemblies, bool all)
    {
        IReadOnlyList<ClaimRecord> claims;
        try
        {
            claims = ClaimRecord.ReadAll(folder);
        }
        catch (InvalidDataException problem)
        {
            error.WriteLine(SafeText.Of(problem.Message));
            return CheckExport.ExitNoInput;
        }
        if (claims.Count == 0)
        {
            error.WriteLine($"{SafeText.Of(folder)} has no claims. Run the tests with {ClaimRecord.Variable}={SafeText.Of(folder)}.");
            return CheckExport.ExitNoInput;
        }

        bool complete = WriteClaims(claims, all);
        foreach (string path in assemblies)
        {
            try
            {
                complete &= WriteMethods(claims, path, all);
            }
            catch (BadImageFormatException problem)
            {
                error.WriteLine(SafeText.Of(problem.Message));
                return CheckExport.ExitNoInput;
            }
            // A method that cannot even be read, so that nobody can say what has a model here.
            catch (NotModeledException problem)
            {
                error.WriteLine(SafeText.Of($"{path}: {problem.Message}"));
                return CheckExport.ExitRefused;
            }
        }
        return complete ? CheckExport.ExitAccepted : CheckExport.ExitRefused;
    }

    /// <returns>Whether each claim is proved, and no old test says otherwise.</returns>
    private bool WriteClaims(IReadOnlyList<ClaimRecord> claims, bool all)
    {
        ClaimRecord[] proved = [.. claims.Where(static c => c.IsProved && c.OldTestFailure is null)];
        Line($"{proved.Length} of {Count(claims.Count, "claim")} proved for the code that was loaded.");
        if (proved.Length > 0)
        {
            int once = proved.Count(static c => c.Kernels < 2);
            Line(once == 0 ? "  Both kernels of Diesis have checked the proofs." : $"  Only one kernel of Diesis has checked the proofs of {once} of them. The second one could not finish.");
        }
        foreach (ClaimRecord claim in claims.Except(proved))
        {
            Line(claim.IsProved
                ? $"  {claim.Theorem} is proved, and its old test in {claim.Test} fails: {FirstLine(claim.OldTestFailure!)}"
                : $"  {claim.Theorem} in {claim.Test} is not proved: {FirstLine(claim.Message)}");
        }
        if (all)
        {
            foreach (ClaimRecord claim in proved)
            {
                Line($"  {claim.Theorem} in {claim.Test}: {Milliseconds(claim.ClaimTime)}{(claim.OldTestTime is { } old ? $" in place of {Milliseconds(old)}" : ", with no old test")}");
                foreach (string line in claim.States.Split('\n')) Line("    " + line);
            }
        }

        ClaimRecord[] timed = [.. proved.Where(static c => c.OldTestTime is not null)];
        if (timed.Length > 0)
        {
            TimeSpan old = Sum(timed.Select(static c => c.OldTestTime!.Value));
            // A file is read and checked once in each test program.
            TimeSpan files = Sum(claims.GroupBy(static c => (c.Project, c.ProofFile)).Select(static g => g.Max(static c => c.FileTime)));
            TimeSpan own = Sum(claims.Select(static c => c.ClaimTime));
            DateTime last = claims.Max(static c => c.Time);
            Line($"Measured in the run of {last.ToString("yyyy-MM-dd HH:mm", CultureInfo.InvariantCulture)} UTC: {Count(timed.Length, "old test")} {Seconds(old)}, "
                + $"proofs {Seconds(files + own)} ({Seconds(files)} to check the files, {Seconds(own)} to compare the code). Saved in each run: {Seconds(old - files - own)}.");
        }
        string[] apart = [.. proved.SelectMany(static c => c.Apart).Distinct().Order(StringComparer.Ordinal)];
        if (apart.Length > 0) Line($"Used by these old tests, and not looked at any more: {string.Join(", ", apart)}.");
        return proved.Length == claims.Count;
    }

    /// <returns>Whether the assembly is the one that the tests have run with.</returns>
    private bool WriteMethods(IReadOnlyList<ClaimRecord> claims, string path, bool all)
    {
        using CodeLibrary library = CodeLibrary.Beside(path);
        CodeAssembly assembly = library.Open(path);
        string file = Path.GetFileName(path);
        ProvedMethod[] about = [.. claims.Where(static c => c.IsProved && c.OldTestFailure is null).SelectMany(static c => c.Methods).Where(m => m.Module == assembly.ModuleId)];
        ILookup<int, ProvedMethod> proved = about.ToLookup(static m => m.Token);

        var named = new List<string>();
        var called = new List<string>();
        var open = new List<CilMethod>();
        var refused = new List<(CilMethod Method, string Construct)>();
        foreach (CilMethod method in WrittenIn(assembly))
        {
            ProvedMethod[] here = [.. proved[MetadataTokens.GetToken(method.Handle)]];
            if (here.Length > 0) (here.Any(static m => m.IsNamed) ? named : called).Add(here.All(static m => m.HasArguments) ? $"{method.Display}, only as {string.Join(", ", here.Select(static m => m.Text).Distinct())}" : method.Display);
            else if (Problem(method) is { } construct) refused.Add((method, construct));
            else open.Add(method);
        }

        Line($"{file}: {Count(named.Count + called.Count + open.Count + refused.Count, "method")}.");
        if (about.Length == 0) Line("  No theorem is about this build of it. When there should be one, run the tests again after the last build.");
        Part(named, "in the statement of a theorem");
        Part(called, "only called by one of those: a theorem says what the caller does with it");
        if (open.Count > 0)
        {
            Line($"  {open.Count} with a model and no theorem, so only tests look at them:");
            foreach (IGrouping<string, CilMethod> type in open.GroupBy(static m => m.TypeName))
                Line($"    {type.Key}: {string.Join(", ", type.Select(static m => m.Display[(m.TypeName.Length + 1)..]))}");
        }
        if (refused.Count > 0)
        {
            Line($"  {refused.Count} without a model, so only tests look at them:");
            if (all) foreach ((CilMethod method, string construct) in refused) Line($"    {method.Display}: {construct}");
            else foreach (IGrouping<string, (CilMethod Method, string Construct)> reason in refused.GroupBy(static r => r.Construct).OrderByDescending(static g => g.Count()).ThenBy(static g => g.Key, StringComparer.Ordinal))
                Line($"    {reason.Count()} because of {reason.Key}");
        }
        return about.Length > 0;

        void Part(List<string> methods, string what)
        {
            if (methods.Count == 0) return;
            Line($"  {methods.Count} {what}{(all ? ":" : ".")}");
            foreach (string method in methods) if (all) Line("    " + method);
        }
    }

    /// <summary>The methods that a person has written, with those that begin an object.</summary>
    private static IEnumerable<CilMethod> WrittenIn(CodeAssembly assembly)
        => assembly.Metadata.TypeDefinitions.SelectMany(t => CilMethod.OfType(assembly, t))
            .Where(static m => m.Address != 0 && !m.FollowsFromOtherCode);

    /// <summary>Why a method has no model, or null when it has one.</summary>
    private static string? Problem(CilMethod method)
    {
        try
        {
            new CodeModels().AddWithCondition(method);
            return null;
        }
        catch (NotModeledException problem)
        {
            return problem.Construct;
        }
    }

    private void Line(string text) => output.WriteLine(SafeText.Of(text));

    private static string Count(int number, string what) => number == 1 ? $"1 {what}" : $"{number} {what}s";

    private static string FirstLine(string text) => text.Split('\n')[0].TrimEnd();

    private static TimeSpan Sum(IEnumerable<TimeSpan> times) => times.Aggregate(TimeSpan.Zero, static (a, b) => a + b);

    private static string Seconds(TimeSpan time) => time.TotalSeconds.ToString("0.00", CultureInfo.InvariantCulture) + " s";

    private static string Milliseconds(TimeSpan time) => time.TotalMilliseconds.ToString("0.0", CultureInfo.InvariantCulture) + " ms";
}

// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.ComponentModel;
using System.Diagnostics;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Security.Cryptography;
using System.Text;
using System.Text.RegularExpressions;
using Diesis.Cli;
using Diesis.Cli.Compare;

namespace Diesis.Proving;

/// <summary>
/// Runs the tests of a compiled project, without the classes of tests that have passed before and can reach nothing that has changed since then. Tests that ask for something
/// outside of the program always run.
/// </summary>
/// <param name="output">Gets what was left out, and why the rest ran.</param>
/// <param name="error">Gets why nothing could be done.</param>
/// <param name="run">Runs <c>dotnet</c> with some arguments and gives its exit status.</param>
/// <param name="runtimes">Says which versions of .NET there are.</param>
internal sealed partial class ChangedTestsCommand(TextWriter output, TextWriter error, Func<IReadOnlyList<string>, int> run, Func<string> runtimes)
{
    public const string Usage = "       diesis --changed-tests <tests.dll> --kept FOLDER [--also NAME]... [--all] [-- arguments of dotnet test]";

    /// <summary>Windows takes 32,767 characters for all arguments together.</summary>
    private const int LongestFilter = 24_000;

    /// <summary>So many reasons, files or names are written out.</summary>
    private const int Shown = 8;

    public static int Run(ReadOnlySpan<string> args, Func<string, Func<int>, int> guarded)
    {
        var also = new List<string>();
        string? tests = null, kept = null;
        string[] more = [];
        bool all = false, wrong = false;
        for (int i = 0; i < args.Length; i++)
        {
            if (args[i] == "--")
            {
                more = args[(i + 1)..].ToArray();
                break;
            }
            if (args[i] == "--all") all = true;
            else if (args[i] == "--kept" && i + 1 < args.Length && args[i + 1].Length > 0) kept = args[++i];
            else if (args[i] == "--also" && i + 1 < args.Length && args[i + 1].Length > 0) also.Add(args[++i]);
            else if (args[i].Length == 0 || args[i].StartsWith("--", StringComparison.Ordinal) || tests is not null) wrong = true;
            else tests = args[i];
        }
        if (wrong || tests is null || kept is null)
        {
            Console.Error.WriteLine("usage:" + Usage[6..]);
            return CheckExport.ExitUsage;
        }
        return guarded(tests, () => new ChangedTestsCommand(Console.Out, Console.Error, Start, Runtimes).Run(tests, kept, also, all, more));
    }

    /// <returns>The exit status of the program.</returns>
    public int Run(string tests, string folder, IReadOnlyList<string> also, bool all, IReadOnlyList<string> arguments)
    {
        if (!File.Exists(tests)) return Refuse($"{tests} does not exist. Build the tests first.");
        if (also.Contains(OutsideWorld.Reflection)) return Refuse("Reflection cannot be left aside with --also: it decides what code a test can reach.");
        int own = arguments.ToList().IndexOf("--filter");
        if ((own >= 0 && own + 1 >= arguments.Count) || arguments.Any(static a => a.StartsWith("--filter:", StringComparison.Ordinal) || a.StartsWith("--filter=", StringComparison.Ordinal) || a.StartsWith("--results-directory", StringComparison.Ordinal)))
            return Refuse("Write a filter of your own as: -- --filter \"...\". The folder for the results is chosen here.");
        if (arguments.FirstOrDefault(static a => a.StartsWith('@')) is { } listed) return Refuse($"{listed} would be a file with more arguments. Write the arguments themselves, so that they can be compared with the last run.");
        string[] others = own < 0 ? [.. arguments] : [.. arguments.Take(own), .. arguments.Skip(own + 2)];

        TestSurroundings surroundings;
        ReachedClass[] classes;
        string code;
        try
        {
            surroundings = new TestSurroundings(tests);
            code = CodeHash(tests, surroundings);
            using var reach = new TestReach(tests, surroundings.Code);
            classes = [.. reach.Classes()];
        }
        catch (Exception problem) when (problem is InvalidDataException or BadImageFormatException or NotModeledException)
        {
            return Refuse(problem.Message);
        }
        string machine = TestSurroundings.Machine(runtimes(), arguments);
        string record = Path.Combine(folder, $"{Path.GetFileNameWithoutExtension(tests)}.{Short(string.Join("\n", arguments.Prepend(surroundings.Target)))}.json");
        KeptTests? kept = KeptTests.Read(record);
        ILookup<string, ReachedClass> byName = classes.ToLookup(static c => Plain(c.Name));

        string? different = kept is null ? "Nothing is remembered from an earlier run." : kept.Machine != machine ? "The machine, .NET, Diesis or the arguments are not the same as in the last run." : Different(kept.Files, surroundings.Files);
        ReachedClass[] same = different is not null ? [] : [.. classes.Where(c => byName[Plain(c.Name)].Count() == 1 && kept!.Classes.TryGetValue(Plain(c.Name), out KeptClass? before) && before.Reach == c.Hash)];
        ReachedClass[] without = [.. same.Where(c => kept!.Classes[Plain(c.Name)].Tests == 0)];
        HashSet<string> outOf = all ? [] : [.. CanBeNamed(tests, classes, [.. same.Except(without).Where(c => !Asks(c, also).Any())], kept)];
        string? forAll = all ? "--all was asked for." : different;

        string results = Directory.CreateTempSubdirectory("diesis-tests-").FullName;
        try
        {
            int exit = 0;
            TestTimes times = new([], null);
            if (all || classes.Length > outOf.Count + without.Length || outOf.Count == 0)
            {
                List<string> command = ["test", Path.GetFullPath(tests), .. others, "--results-directory", results, "--logger", "trx;LogFileName=results.trx"];
                string filter = string.Join("&", outOf.Order(StringComparer.Ordinal).Select(static c => $"FullyQualifiedName!~{c}."));
                if (own >= 0) filter = filter.Length == 0 ? arguments[own + 1] : $"({arguments[own + 1]})&{filter}";
                if (filter.Length > 0) command.AddRange(["--filter", filter]);
                exit = run(command);
                if (Directory.EnumerateFiles(results, "*.trx", SearchOption.AllDirectories).FirstOrDefault() is { } file)
                {
                    using FileStream open = File.OpenRead(file);
                    times = TestTimes.Read(open);
                }
            }
            Dictionary<string, (int Tests, double Seconds)> ran = times.Tests.GroupBy(static t => t.Type).ToDictionary(static g => g.Key, static g => (Tests: g.Sum(static t => t.Cases), Seconds: g.Sum(static t => t.Time.TotalSeconds)));
            if (exit != 0)
            {
                Line("Some tests failed, or the run did not end. Nothing is remembered of it.");
                string[] odd = [.. times.Tests.Where(static t => t.Failed > 0).Select(static t => t.Type).Distinct().Intersect(same.Select(static c => Plain(c.Name))).Order(StringComparer.Ordinal)];
                if (odd.Length > 0) Line($"These failed, although nothing that they can reach has changed since they passed: {Some(odd)}. They depend on something else, such as another test, and without --all this could have stayed unseen.");
                LeftOut();
                return exit;
            }
            if (ran.Count == 0 && outOf.Count == 0) return Refuse("No test has run, so nothing is remembered. The tests need the adapter with which dotnet test runs them (a package such as xunit.runner.visualstudio).");
            if (CodeHash(tests, surroundings) != code) return Refuse("The tests were built again while they ran. Nothing is remembered.");
            // What did not change and was not left out has the same tests as before. If not, the filter took more than was asked for.
            string[] missing = [.. same.Except(without).Select(static c => Plain(c.Name)).Where(c => !ran.ContainsKey(c) && !outOf.Any(o => Plain(o) == c))];
            if (missing.Length > 0) return Refuse($"These did not run, although they should have: {Some(missing)}. Nothing is remembered. Use --all.");

            var next = new Dictionary<string, KeptClass>();
            foreach (ReachedClass c in classes.Where(c => byName[Plain(c.Name)].Count() == 1))
            {
                string name = Plain(c.Name);
                if (ran.TryGetValue(name, out (int Tests, double Seconds) now)) next[name] = new KeptClass(c.Hash, now.Tests, now.Seconds);
                else if (outOf.Contains(c.Name)) next[name] = kept!.Classes[name];
                else next[name] = new KeptClass(c.Hash, 0, 0);
            }
            new KeptTests(machine, surroundings.Files, next).Write(record);
            LeftOut();
            Report(ran, classes, same, also, forAll);
            return CheckExport.ExitAccepted;

            void LeftOut()
            {
                KeptClass[] these = [.. outOf.Select(Plain).Where(c => !ran.ContainsKey(c)).Select(c => kept!.Classes[c])];
                int left = these.Sum(static c => c.Tests);
                if (left > 0)
                    Line($"Left out {left} of {left + ran.Values.Sum(static r => r.Tests)} tests, in {these.Length} of {these.Length + ran.Count} classes. Their own times add up to {Seconds(these.Sum(static c => c.Seconds))} from when they passed, "
                        + "and nothing that they can reach has changed since then.");
            }
        }
        finally
        {
            Directory.Delete(results, recursive: true);
        }
    }

    private void Report(Dictionary<string, (int Tests, double Seconds)> ran, ReachedClass[] classes, ReachedClass[] same, IReadOnlyList<string> also, string? forAll)
    {
        if (forAll is not null) Line($"Every test ran. {forAll}");
        var unchanged = same.Select(static c => Plain(c.Name)).ToHashSet();
        if (forAll is null)
        {
            string[] changed = [.. ran.Keys.Where(c => !unchanged.Contains(c)).OrderByDescending(c => ran[c].Seconds).ThenBy(static c => c, StringComparer.Ordinal)];
            if (changed.Length > 0) Line($"{changed.Length} {(changed.Length == 1 ? "class" : "classes")} ran because of a change ({Seconds(changed.Sum(c => ran[c].Seconds))}): {Some(changed)}");
        }
        (string Kind, string[] Of, string Where)[] asks = [.. classes.Where(c => ran.ContainsKey(Plain(c.Name))).SelectMany(c => Asks(c, also).Select(a => (Ask: a, Name: Plain(c.Name), Where: c.Asks[a]))).GroupBy(static a => a.Ask)
            .Select(static g => (g.Key, g.Select(static a => a.Name).Distinct().ToArray(), g.First().Where)).OrderByDescending(a => a.Item2.Sum(c => ran[c].Seconds)).ThenBy(static a => a.Item1, StringComparer.Ordinal)];
        if (asks.Length == 0) return;
        Line("Some classes run every time, because the result of code that they can reach may depend on:");
        foreach ((string kind, string[] of, string where) in asks.Take(Shown)) Line($"  {kind}: {of.Length} {(of.Length == 1 ? "class" : "classes")}, {Seconds(of.Sum(c => ran[c].Seconds))}, such as {of[0]} in {where}");
        if (asks.Length > Shown) Line($"  and {asks.Length - Shown} more: {string.Join(", ", asks.Skip(Shown).Select(static a => a.Kind))}");
        Line($"If you know that the results do not depend on one of these, say so with --also, such as: --also {asks[0].Kind}");
    }

    private static IEnumerable<string> Asks(ReachedClass c, IReadOnlyList<string> also) => c.Asks.Keys.Where(a => !also.Contains(a));

    /// <summary>
    /// Which of the unchanged classes the filter can leave out. It compares texts without regard to case, and leaves out every test whose name has the text in it, so it takes only what is in no other name.
    /// </summary>
    private static List<string> CanBeNamed(string tests, ReachedClass[] all, ReachedClass[] unchanged, KeptTests? kept)
    {
        byte[] file = File.ReadAllBytes(tests);
        var chosen = new List<string>();
        int length = 0;
        // The slowest first, in case they do not all fit.
        foreach (ReachedClass c in unchanged.Where(static c => Simple().IsMatch(c.Name)).OrderByDescending(c => kept!.Classes[Plain(c.Name)].Seconds).ThenBy(static c => c.Name, StringComparer.Ordinal))
        {
            string text = c.Name + ".";
            if (all.Any(o => o.Name != c.Name && (o.Name + ".").Contains(text, StringComparison.OrdinalIgnoreCase))) continue;
            // The arguments of a test can be in its name.
            if (file.AsSpan().IndexOf(Encoding.UTF8.GetBytes(text)) >= 0 || file.AsSpan().IndexOf(Encoding.Unicode.GetBytes(text)) >= 0) continue;
            length += text.Length + "FullyQualifiedName!~&".Length;
            if (length > LongestFilter) break;
            chosen.Add(c.Name);
        }
        return chosen;
    }

    [GeneratedRegex(@"^[\w.+]+\z", RegexOptions.CultureInvariant)]
    private static partial Regex Simple();

    /// <summary>The name of a class as <see cref="TestTimes"/> gives it.</summary>
    private static string Plain(string name)
    {
        int end = name.IndexOf('`', StringComparison.Ordinal);
        return (end < 0 ? name : name[..end]).Replace('+', '.');
    }

    private static string? Different(IReadOnlyDictionary<string, string> before, IReadOnlyDictionary<string, string> now)
    {
        string[] names = [.. before.Keys.Union(now.Keys).Where(f => before.GetValueOrDefault(f) != now.GetValueOrDefault(f)).Order(StringComparer.Ordinal)];
        return names.Length == 0 ? null : $"Beside the tests, this is not the same as in the last run: {Some(names)}";
    }

    private static string CodeHash(string tests, TestSurroundings surroundings)
    {
        using var hash = IncrementalHash.CreateHash(HashAlgorithmName.SHA256);
        foreach (string file in surroundings.Code.Prepend(tests)) hash.AppendData(SHA256.HashData(File.ReadAllBytes(file)));
        return Convert.ToHexString(hash.GetHashAndReset());
    }

    private static string Short(string text) => Convert.ToHexString(SHA256.HashData(Encoding.UTF8.GetBytes(text)))[..12];

    private static string Some(string[] names) => names.Length <= Shown ? string.Join(", ", names) : $"{string.Join(", ", names.Take(Shown))} and {names.Length - Shown} more";

    private static string Seconds(double seconds) => seconds.ToString("0.0", CultureInfo.InvariantCulture) + " s";

    private void Line(string text) => output.WriteLine(SafeText.Of(text));

    private int Refuse(string text)
    {
        error.WriteLine(SafeText.Of(text));
        return CheckExport.ExitRefused;
    }

    private static int Start(IReadOnlyList<string> arguments)
    {
        using Process process = Process.Start(new ProcessStartInfo("dotnet", arguments) { UseShellExecute = false })!;
        process.WaitForExit();
        return process.ExitCode;
    }

    private static string Runtimes()
    {
        using Process process = Process.Start(new ProcessStartInfo("dotnet", ["--list-runtimes"]) { UseShellExecute = false, RedirectStandardOutput = true })!;
        string text = process.StandardOutput.ReadToEnd();
        process.WaitForExit();
        return text;
    }
}

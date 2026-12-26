// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Diagnostics;
using System.IO;
using System.Linq;
using System.Security.Cryptography;
using System.Text;
using System.Threading;

namespace Diesis.LeanAgreement;

/// <summary>
/// Looks for files on which the checker and Lean disagree: every rule on every sample, and random changes until the
/// time is up. Its last line says what is new; the exit status is 0 for nothing, 1 for something, 70 if one of the two
/// does not accept the unchanged samples.
/// </summary>
internal static class Program
{
    private const string Usage = """
        usage: Diesis.LeanAgreement --checker PROGRAM --lean VERSION|DIRECTORY [options] [FILE...]
          --checker PROGRAM  the diesis program, or its diesis.dll, that belongs to this version of Lean
          --minutes N        when to stop (10)
          --workers N        files at the same time (4)
          --finds DIRECTORY  where new differences go (lean-agreement)
          --known FILE       the differences that are no news (known-differences.tsv next to the program)
          --seed N           the random changes; without it every run makes others
          --rule TEXT        only the files with this in the line that says how they were made, and no random changes
        With files: say what both programs answer about each. A kept file is known by the text beside it.
        """;

    private sealed record Find(string Difference, TestFile File, Outcome Outcome, int Jobs, TimeSpan At);

    public static int Main(string[] args)
    {
        var options = new Dictionary<string, string>();
        List<string> files = [];
        for (int i = 0; i < args.Length; i++)
        {
            if (!args[i].StartsWith("--", StringComparison.Ordinal)) files.Add(args[i]);
            else if (i + 1 < args.Length) options[args[i][2..]] = args[++i];
        }
        if (!options.TryGetValue("checker", out string? checker) || !options.TryGetValue("lean", out string? version) || !File.Exists(checker))
        {
            Console.Error.WriteLine(Usage);
            return 64;
        }
        string scratch = Directory.CreateTempSubdirectory("lean-agreement-").FullName;
        try
        {
            LeanInstallation lean = LeanInstallation.Find(version);
            var samples = new Samples(lean.ExportSamples(scratch));
            var known = new KnownDifferences(File.ReadLines(options.GetValueOrDefault("known",
                Path.Combine(AppContext.BaseDirectory, "known-differences.tsv"))), samples);
            using (var comparison = new Comparison(checker, lean, 20))
            {
                TestFile unchanged = new("nothing", "all samples", () => samples.FileOf([.. samples.All]));
                if (comparison.Ask(unchanged, Path.Combine(scratch, "samples.ndjson")).WhyNothingIsCompared is { } why)
                {
                    Console.Error.WriteLine(why);
                    return 70;
                }
            }
            if (files.Count > 0) return AskAbout(files, known, () => new(checker, lean, 20), scratch);
            return Search(samples, known, () => new(checker, lean, 20), TimeSpan.FromMinutes(double.Parse(options.GetValueOrDefault("minutes", "10"))),
                int.Parse(options.GetValueOrDefault("workers", "4")), int.Parse(options.GetValueOrDefault("seed", $"{Random.Shared.Next()}")),
                options.GetValueOrDefault("rule"),
                options.GetValueOrDefault("finds", "lean-agreement"), scratch);
        }
        finally
        {
            Directory.Delete(scratch, recursive: true);
        }
    }

    private static int AskAbout(List<string> files, KnownDifferences known, Func<Comparison> newComparison, string scratch)
    {
        using Comparison comparison = newComparison();
        bool isNews = false;
        foreach (string path in files)
        {
            string text = File.ReadAllText(path), beside = Path.ChangeExtension(path, ".txt");
            string made = File.Exists(beside) ? File.ReadLines(beside).FirstOrDefault(static line => line.StartsWith("rule: ", StringComparison.Ordinal)) ?? "" : "";
            var file = new TestFile(made, "", null, text);
            string other = Path.Combine(scratch, "asked.ndjson");
            Outcome outcome = comparison.Ask(file, other);
            string? why = outcome.Difference.Length == 0 ? "no difference"
                : known.Why(outcome.Difference, file) ?? known.WhyOfLevels(outcome, file, again => comparison.Ask(again, other));
            isNews |= why is null;
            Console.WriteLine($"{path}\n  checker: {outcome.Checker}\n  Lean:    {outcome.Lean}\n  {(outcome.Difference.Length == 0 ? "" : outcome.Difference + "\n  ")}{why ?? "NEWS"}");
        }
        return isNews ? 1 : 0;
    }

    private static int Search(Samples samples, KnownDifferences known, Func<Comparison> newComparison, TimeSpan limit, int workers, int seed, string? rule,
        string directory, string scratch)
    {
        var clock = Stopwatch.StartNew();
        var random = new RandomChanges(samples, seed);
        using IEnumerator<TestFile> rules = Rules.All(samples).Where(file => rule is null || $"{file.Rule}, {file.On}".Contains(rule, StringComparison.Ordinal)).GetEnumerator();
        var finds = new Dictionary<string, Find>();
        var oldNews = new Dictionary<string, int>();
        int asked = 0, byRules = 0;
        bool rulesDone = false;

        InParallel(workers, worker =>
        {
            using Comparison comparison = newComparison();
            string path = Path.Combine(scratch, $"{worker}.ndjson");
            while (clock.Elapsed < limit)
            {
                TestFile next;
                int jobs;
                lock (rules)
                {
                    // One file in three is a random one, from the beginning: the last of the rules find the least.
                    bool isRandom = rule is null && (rulesDone || asked % 3 == 2);
                    if (!isRandom) rulesDone = !rules.MoveNext();
                    if (rulesDone && rule is not null) return;
                    next = isRandom || rulesDone ? random.Next() : rules.Current;
                    if (!isRandom && !rulesDone) byRules++;
                    jobs = 1 + (asked++ % 2);
                }
                Outcome outcome = comparison.Ask(next, path, jobs);
                string difference = outcome.Difference;
                if (difference.Length == 0) continue;
                string? why = known.Why(difference, next) ?? known.WhyOfLevels(outcome, next, other => comparison.Ask(other, path, jobs));
                lock (finds)
                {
                    if (why is not null) oldNews[why] = oldNews.GetValueOrDefault(why) + 1;
                    else if (finds.TryAdd(difference, new(difference, next, outcome, jobs, clock.Elapsed)))
                        Console.WriteLine($"{clock.Elapsed:mm\\:ss} {difference}  [{next.Rule}, {next.On}]");
                }
            }
        });

        // What is new is kept as it was found, and made small afterwards.
        if (finds.Count > 0) Directory.CreateDirectory(directory);
        var open = new ConcurrentQueue<Find>(finds.Values.OrderBy(static find => find.At));
        InParallel(workers, worker =>
        {
            using Comparison comparison = newComparison();
            string path = Path.Combine(scratch, $"{worker}.ndjson");
            while (open.TryDequeue(out Find? find)) Keep(find, known, comparison, path, directory);
        });

        foreach ((string why, int count) in oldNews.OrderByDescending(static x => x.Value)) Console.WriteLine($"known, {count} files: {why}");
        Console.WriteLine($"{asked} files in {clock.Elapsed.TotalMinutes:0.0} minutes, {(rulesDone ? "all" : "NOT ALL")} rules ({byRules} files), seed {seed}: "
            + (finds.Count == 0 ? "nothing new." : $"{finds.Count} NEW, in {directory}: {string.Join(" | ", finds.Keys)}"));
        return finds.Count == 0 ? 0 : 1;
    }

    private static void Keep(Find find, KnownDifferences known, Comparison comparison, string path, string directory)
    {
        string name = Path.Combine(directory, Convert.ToHexStringLower(SHA256.HashData(Encoding.UTF8.GetBytes(find.Difference)))[..10]);
        string small = "";
        File.WriteAllText(name + ".ndjson", find.File.Text);
        if (find.File.File is { } file && !find.Difference.Contains("no end after", StringComparison.Ordinal))
        {
            var reducer = new Reducer(other =>
            {
                var smaller = new TestFile(find.File.Rule, find.File.On, () => other);
                Outcome outcome = comparison.Ask(smaller, path, find.Jobs);
                return outcome.Difference == find.Difference && known.Why(find.Difference, smaller) is null
                    && known.WhyOfLevels(outcome, smaller, again => comparison.Ask(again, path, find.Jobs)) is null;
            }, TimeSpan.FromSeconds(30));
            ExportFile reduced = reducer.Reduce(file);
            small = string.Join('\n', (object[])reduced.Declarations) + "\n";
            File.WriteAllText(name + ".ndjson", reduced.ToString());
        }
        File.WriteAllText(name + ".txt", $"{find.Difference}\nrule: {find.File.Rule}, {find.File.On}\njobs: {find.Jobs}\n"
            + $"checker: {find.Outcome.Checker}\nLean: {find.Outcome.Lean}\n{small}");
    }

    private static void InParallel(int workers, Action<int> work)
    {
        // Terms are walked by recursion, so the threads get more stack than is usual.
        Thread[] threads = [.. Enumerable.Range(0, workers).Select(worker => new Thread(() => work(worker), maxStackSize: 256 << 20))];
        foreach (Thread thread in threads) thread.Start();
        foreach (Thread thread in threads) thread.Join();
    }
}

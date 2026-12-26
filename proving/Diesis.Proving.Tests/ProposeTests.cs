// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Threading;
using Diesis.Cli;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>Methods with a claim about them. They are read in their compiled form.</summary>
internal static class Proposed
{
    public static int Zigzag(int x) => (x << 1) ^ (x >> 31);

    public static int Unzigzag(int x) => (int)((uint)x >> 1) ^ -(x & 1);

    /// <summary>Wrong for negative numbers.</summary>
    public static int UnzigzagWrong(int x) => (x >> 1) ^ -(x & 1);

    public static int Up8(int x) => (x + 7) & ~7;

    /// <summary>Wrong for one number.</summary>
    public static int Up8ButOne(int x) => x == 1_234_567_891 ? 0 : (x + 7) & ~7;

    public static int Up8Simple(int x)
    {
        int up = x + 7, rest = up % 8;
        return up - (rest < 0 ? rest + 8 : rest);
    }

    /// <summary>Wrong for one number, which no constant of the code gives away.</summary>
    public static int Up8Hidden(int x) => (x ^ 0x2B5A_71C3) * 5 == 0x1234_5679 ? 0 : (x + 7) & ~7;

    public static bool Share(int part, int whole)
    {
        long percent = (long)part * 100 / whole;
        return percent is >= 0 and <= 100;
    }

    public static int Middle(int a, int b) => (a + b) / 2;

    public static int MiddleByLong(int a, int b) => (int)(((long)a + b) / 2);

    public static bool HasRoom(int used, int capacity) => capacity - used >= 0;

    public static int Sum(int[] values)
    {
        int sum = 0;
        for (int i = 0; i < values.Length; i++) sum += values[i];
        return sum;
    }

    /// <summary>Wrong once there are as many values as this.</summary>
    public static int SumOf200(int[] values)
    {
        int sum = 0;
        for (int i = 0; i < values.Length && i < 200; i++) sum += values[i];
        return sum;
    }

    public static int[] Running(int[] values)
    {
        int[] sums = new int[values.Length];
        int sum = 0;
        for (int i = 0; i < values.Length; i++) sums[i] = sum += values[i];
        return sums;
    }

    /// <summary>What it gives at the beginning depends on the end.</summary>
    public static int[] FromLast(int[] values)
    {
        int[] differences = new int[values.Length];
        for (int i = 0; i < values.Length; i++) differences[i] = values[^1] - values[i];
        return differences;
    }

    private static void ForMany(Func<int, bool> condition) => Assert.True(condition(1));

    /// <summary>An old test, as one is written for a library that tries many values.</summary>
    public static void OldRoundtrip() => ForMany(static x => Unzigzag(Zigzag(x)) == x);

    public static void OldWrongRoundtrip() => ForMany(static x => UnzigzagWrong(Zigzag(x)) == x);

    // ---- old tests with questions to a test framework ----

    public static void OldEveryNumber()
    {
        for (int x = -500; x <= 1000; x++) Assert.Equal(Up8Simple(x), Up8(x));
    }

    /// <summary>The number for which this one is wrong is not among those that the test takes.</summary>
    public static void OldFewNumbers()
    {
        for (int x = 1; x < 1000; x++) Assert.Equal(Up8Simple(x), Up8ButOne(x));
    }

    /// <summary>The second question is the one with the wrong answer, and only for numbers above 90.</summary>
    public static void OldWrongSecondQuestion()
    {
        for (int x = 0; x < 100; x++)
        {
            Assert.True(Up8(x) >= x);
            Assert.True(Up8(x) < 96 || x < 90);
        }
    }

    public static void OldEverySecond()
    {
        for (int x = 0; x < 100; x += 2) Assert.False(x < 0);
    }

    /// <summary>What it asks is true, but no method of the program is in it.</summary>
    public static void OldAsksNoMethod()
    {
        for (int x = -500; x <= 1000; x++) Assert.Equal(x + x, 2 * x);
    }

    public static void OldDraws()
    {
        var random = new Random(1);
        for (int n = 0; n < 1000; n++)
        {
            int low = random.Next(-50, 50), high = random.Next(-50, 50);
            if (low > high) continue;
            Assert.InRange(Middle(low, high), low, high);
        }
    }

    /// <summary>As before, without the line that leaves pairs out.</summary>
    public static void OldWrongDraws()
    {
        var random = new Random(1);
        for (int n = 0; n < 1000; n++)
        {
            int low = random.Next(-50, 50), high = random.Next(-50, 50);
            Assert.InRange(Middle(low, high), low, high);
        }
    }

    public static void OldAfterTheLoop()
    {
        int sum = 0;
        for (int x = 0; x < 10; x++)
        {
            sum += x;
            Assert.True(x < 10);
        }
        Assert.Equal(45, sum);
    }

    public static void OldTank()
    {
        var random = new Random(1);
        var tank = new Tank(random.Next(0, 100));
        for (int step = 0; step < 1000; step++)
        {
            if (random.Next(2) == 0) tank.Fill(random.Next()); else tank.Empty(random.Next());
            Assert.InRange(tank.Level, 0, tank.Size);
        }
    }

    public static void OldLeakyTank()
    {
        var random = new Random(1);
        var tank = new Tank(random.Next(0, 100));
        for (int step = 0; step < 1000; step++)
        {
            if (random.Next(2) == 0) tank.Fill(random.Next()); else tank.EmptyWrong(random.Next());
            Assert.InRange(tank.Level, 0, tank.Size);
        }
    }

    public static void OldReceipt()
    {
        var random = new Random(1);
        var receipt = new Receipt();
        for (int step = 0; step < 1000; step++)
        {
            receipt.Add(random.Next());
            Assert.Equal(receipt.Afresh(), receipt.Total);
        }
    }

    public static void OldForgetfulReceipt()
    {
        var random = new Random(1);
        var receipt = new Receipt();
        for (int step = 0; step < 1000; step++)
        {
            receipt.AddWrong(random.Next());
            Assert.Equal(receipt.Afresh(), receipt.Total);
        }
    }

    public static void OldThrows() => Assert.Throws<DivideByZeroException>(() => { _ = Share(1, 0); });

    public static void OldAsksNothing() => _ = Up8(3);

    public static int SumEach(int[] values)
    {
        int sum = 0;
        foreach (int value in values) sum += value;
        return sum;
    }

    public static int Down(int x) => x > 0 ? Down(x - 1) : 0;
}

internal sealed class Tank(int size)
{
    public int Size { get; } = size;

    public int Level { get; private set; }

    public void Fill(int n)
    {
        if (n <= Size - Level) Level += n;
    }

    public void Empty(int n)
    {
        if (n <= Level) Level -= n;
    }

    /// <summary>It gives away one more than there is.</summary>
    public void EmptyWrong(int n)
    {
        if (n <= Level + 1) Level -= n;
    }
}

internal sealed class Receipt
{
    private readonly List<int> _prices = [];

    public int Total { get; private set; }

    public void Add(int price)
    {
        _prices.Add(price);
        Total += price;
    }

    /// <summary>The total stays as it is after the third price.</summary>
    public void AddWrong(int price)
    {
        _prices.Add(price);
        if (_prices.Count <= 3) Total += price;
    }

    public int Afresh()
    {
        int sum = 0;
        foreach (int price in _prices) sum += price;
        return sum;
    }
}

/// <summary>From methods and old tests to a claim and to an example against it. No Lean is run here: scripts/propose.sh does that.</summary>
public sealed class ProposeTests
{
    private const string Here = "Diesis.Proving.Tests.Proposed.";

    private static string Assembly => typeof(Proposed).Assembly.Location;

    private static (int Exit, string Text) Propose(params string[] args)
    {
        var text = new StringWriter();
        int exit = ConsoleOfTest.Run(() => ProposeCommand.Run([Assembly, .. args.Select(static a => a.StartsWith('.') ? Here + a[1..] : a)], static (_, run) => run()), text, both: true);
        return (exit, text.ToString());
    }

    [Fact]
    public void What_another_test_writes_at_the_same_time_is_not_read_here()
    {
        using var stop = new CancellationTokenSource();
        using var written = new ManualResetEventSlim();
        Thread other;
        using (ExecutionContext.SuppressFlow())
        {
            other = new Thread(() =>
            {
                while (!stop.IsCancellationRequested)
                {
                    Console.Out.Write("(of another test)");
                    written.Set();
                    Thread.Yield();
                }
            });
            other.Start();
        }
        try
        {
            written.Wait();
            Assert.DoesNotContain("(of another test)", Propose(".OldRoundtrip").Text, StringComparison.Ordinal);
        }
        finally
        {
            stop.Cancel();
            other.Join();
        }
    }

    [Fact]
    public void The_condition_of_an_old_test_is_shown_as_it_was_written()
    {
        (int exit, string text) = Propose(".OldRoundtrip");
        Assert.Equal(CheckExport.ExitAccepted, exit);
        Assert.Contains("For every int x: Proposed.Unzigzag(Proposed.Zigzag(x)) == x", text, StringComparison.Ordinal);
        Assert.Contains("theorem OldRoundtrip_holds (x : BitVec 32) :", text, StringComparison.Ordinal);
        // The compiler gives a lambda another name after the next change of the file.
        Assert.DoesNotContain("b__", text, StringComparison.Ordinal);
    }

    /// <summary>The first number is a call that the found example has to be; the wrong method is asked in .NET whether it is one.</summary>
    [Fact]
    public void A_wrong_condition_gets_an_example_that_fails_in_dotnet_too()
    {
        (int exit, string text) = Propose(".OldWrongRoundtrip");
        Assert.Equal(CheckExport.ExitRejected, exit);
        string value = text.Split("NO: x = ")[1].Split(':')[0];
        int x = value == "int.MinValue" ? int.MinValue : int.Parse(value, System.Globalization.CultureInfo.InvariantCulture);
        Assert.NotEqual(x, Proposed.UnzigzagWrong(Proposed.Zigzag(x)));
        Assert.DoesNotContain("theorem", text, StringComparison.Ordinal);
    }

    public static TheoryData<string, string, string> WrongPairs => new()
    {
        { "Up8", "Up8ButOne", "same" },
        { "Middle", "MiddleByLong", "same" },
        { "Sum", "SumOf200", "same" },
        { "Zigzag", "UnzigzagWrong", "back" },
    };

    [Theory]
    [MemberData(nameof(WrongPairs))]
    public void Two_methods_that_differ_somewhere_get_values_for_which_they_do(string first, string second, string kind)
    {
        MethodClaim claim = Claim(kind == "same" ? ClaimKind.Same : ClaimKind.Back, first, second, null);
        (object[] values, string wrong) = Assert.NotNull(new ClaimSearch(claim).Run(TimeSpan.FromSeconds(20)));
        object?[] given = [.. values.Select(Value)];
        object? one = Call(first, given), two = Call(second, kind == "same" ? given : [one]);
        Assert.NotEqual(kind == "same" ? one : given[0], two);
        Assert.NotEmpty(wrong);
    }

    [Theory]
    [InlineData("Up8", "Up8", "same")]
    [InlineData("Zigzag", "Unzigzag", "back")]
    [InlineData("Sum", "Sum", "same")]
    public void There_is_no_example_against_what_is_true(string first, string second, string kind)
    {
        var search = new ClaimSearch(Claim(kind == "same" ? ClaimKind.Same : ClaimKind.Back, first, second, null));
        Assert.Null(search.Run(TimeSpan.FromMilliseconds(700)));
        Assert.True(search.Tried > 100, $"only {search.Tried} inputs");
    }

    [Fact]
    public void The_first_part_of_the_input_is_told_from_the_whole()
    {
        Assert.Null(new ClaimSearch(Claim(ClaimKind.FirstPart, "Running", null, null)).Run(TimeSpan.FromMilliseconds(700)));
        (object[] values, string wrong) = Assert.NotNull(new ClaimSearch(Claim(ClaimKind.FirstPart, "FromLast", null, null)).Run(TimeSpan.FromSeconds(20)));
        int[] all = (int[])Value(values[0])!;
        Assert.Contains(Enumerable.Range(0, all.Length), n => !Proposed.FromLast(all[..n]).SequenceEqual(Proposed.FromLast(all).Take(n)));
        Assert.Contains("when only the first", wrong, StringComparison.Ordinal);
    }

    /// <summary>Every calculation that looks ahead gets an input that shows it, however it does that.</summary>
    [Theory]
    [InlineData("Shares")]
    [InlineData("WithTheNext")]
    [InlineData("LaidFromTheEnd")]
    [InlineData("OtherForOneLength")]
    [InlineData("OneMore")]
    [InlineData("LastCorrected")]
    public void A_calculation_that_looks_ahead_is_shown_to(string name)
    {
        (int exit, string text) = Propose($"{typeof(ProposedLoopsThatLookAhead).FullName}.{name}", "--claim", "first-part");
        Assert.Equal(CheckExport.ExitRejected, exit);
        Assert.Contains($"NO: {nameof(ProposedLoopsThatLookAhead)}.{name}(", text, StringComparison.Ordinal);
        Assert.DoesNotContain("theorem", text, StringComparison.Ordinal);
        // An int is written with its sign.
        Assert.DoesNotMatch("[0-9]{11}|429496[0-9]{4}", text.Contains("double[]", StringComparison.Ordinal) ? "" : text);
    }

    [Theory]
    [InlineData("RunningTotal")]
    [InlineData("Windows")]
    [InlineData("MovingSum")]
    [InlineData("Differences")]
    [InlineData("SumsBefore")]
    [InlineData("Records")]
    [InlineData("MeansOfMeans")]
    [InlineData("Gains")]
    [InlineData("Weighted")]
    public void A_calculation_that_does_not_look_ahead_gets_a_statement_that_says_so(string name)
    {
        (int exit, string text) = Propose($"{typeof(ProposedLoops).FullName}.{name}", "--claim", "first-part");
        Assert.Equal(CheckExport.ExitAccepted, exit);
        Assert.Contains($"theorem {name}_of_first_part", text, StringComparison.Ordinal);
        Assert.Contains("r.toList <+: q.toList", text, StringComparison.Ordinal);
    }

    /// <summary>A limit that a person has given stands in the sentence and in the statement, and no example lies outside of it.</summary>
    [Fact]
    public void Limits_are_part_of_the_claim()
    {
        (int without, string example) = Propose(".HasRoom");
        Assert.Equal(CheckExport.ExitRejected, without);
        Assert.Contains("NO: Proposed.HasRoom(", example, StringComparison.Ordinal);
        (int with, string text) = Propose(".HasRoom", "--given", "0 <= used <= capacity");
        Assert.Equal(CheckExport.ExitAccepted, with);
        Assert.Contains("with 0 <= used and used <= capacity: Proposed.HasRoom(used, capacity) returns true.", text, StringComparison.Ordinal);
        Assert.Contains("(given1 : 0 ≤ used.toInt) (given2 : used.toInt ≤ capacity.toInt)", text, StringComparison.Ordinal);
        (int twice, string same) = Propose(".HasRoom", "--given", "0 <= used", "--given", "used <= capacity");
        Assert.Equal(CheckExport.ExitAccepted, twice);
        Assert.Contains("(given1 : 0 ≤ used.toInt) (given2 : used.toInt ≤ capacity.toInt)", same, StringComparison.Ordinal);
    }

    [Theory]
    [InlineData("used < ")]
    [InlineData("other < 3")]
    [InlineData("used + capacity < 3")]
    [InlineData("used")]
    public void A_limit_that_is_not_understood_is_refused(string given) => Assert.Equal(CheckExport.ExitRefused, Propose(".HasRoom", "--given", given).Exit);

    [Theory]
    [InlineData(CheckExport.ExitUsage)]
    [InlineData(CheckExport.ExitUsage, ".Up8", "--claim", "perhaps")]
    [InlineData(CheckExport.ExitUsage, ".Up8", "--seconds", "0")]
    [InlineData(CheckExport.ExitUsage, ".Up8", "--out")]
    [InlineData(CheckExport.ExitUsage, ".Up8", ".Up8", ".Up8")]
    [InlineData(CheckExport.ExitRefused, ".Nowhere")]
    [InlineData(CheckExport.ExitRefused, ".Up8")]
    [InlineData(CheckExport.ExitRefused, ".Up8", "--claim", "same")]
    [InlineData(CheckExport.ExitRefused, ".Up8", ".Sum", "--claim", "same")]
    [InlineData(CheckExport.ExitRefused, ".Up8", "--claim", "first-part")]
    [InlineData(CheckExport.ExitRefused, ".Down")]
    public void What_can_not_be_claimed_is_said(int exit, params string[] args)
    {
        (int said, string text) = Propose(args);
        Assert.Equal(exit, said);
        Assert.NotEmpty(text);
    }

    [Fact]
    public void Every_file_of_the_library_is_in_the_build()
    {
        Assert.Contains("DotnetBits.lean", CodeModels.LibraryFiles);
        foreach (string file in CodeModels.LibraryFiles) Assert.NotEmpty(CodeModels.LibraryFile(file));
    }

    // ---- old tests with questions to a test framework ---------------------------------------

    public static TheoryData<string, string> OldTests => new()
    {
        { "OldEveryNumber", "For every int x with -500 <= x and x <= 1000: Proposed.Up8Simple(x) == Proposed.Up8(x)" },
        { "OldFewNumbers", "For every int x with 1 <= x and x < 1000: Proposed.Up8Simple(x) == Proposed.Up8ButOne(x)" },
        { "OldEverySecond", "The test goes through x in steps of 2. The claim is about the numbers between them too." },
        { "OldDraws", "with -50 <= low and low < 50 and -50 <= high and high < 50 and low <= high:" },
        { "OldAfterTheLoop", "What the test asks after the last round is not in this claim." },
        { "OldTank", "OldTank never fails, however many rounds it makes and whatever they draw. After each round: tank.Level >= 0 && tank.Size >= tank.Level." },
        { "OldReceipt", "After each round: receipt.Afresh() == receipt.Total." },
    };

    [Theory]
    [MemberData(nameof(OldTests))]
    public void An_old_test_is_read_with_its_limits_and_what_it_asks_beyond(string test, string says)
    {
        (int exit, string text) = Propose("." + test);
        Assert.Contains(says, text, StringComparison.Ordinal);
        Assert.Contains($"theorem {test}_holds", text, StringComparison.Ordinal);
        Assert.Equal(CheckExport.ExitAccepted, exit);
    }

    [Theory]
    [InlineData("OldWrongSecondQuestion", "x = 9")]
    [InlineData("OldWrongDraws", "low = ")]
    [InlineData("OldLeakyTank", "tank.EmptyWrong(")]
    [InlineData("OldForgetfulReceipt", "in round 4, after these calls: new Receipt(); receipt.AddWrong(")]
    public void An_old_test_that_can_fail_gets_the_calls_that_do_it(string test, string how)
    {
        (int exit, string text) = Propose("." + test);
        Assert.Equal(CheckExport.ExitRejected, exit);
        Assert.Contains(how, text.Split("NO: ")[1], StringComparison.Ordinal);
        Assert.DoesNotContain("theorem", text, StringComparison.Ordinal);
    }

    /// <summary>A proof of arithmetic alone is none about the program, so nobody is sent on to make a test of it.</summary>
    [Fact]
    public void A_condition_that_calls_no_method_is_said_to_be_about_none()
    {
        const string Said = "No method of your program is in this condition";
        Assert.Contains(Said, Propose(".OldAsksNoMethod").Text, StringComparison.Ordinal);
        Assert.DoesNotContain(Said, Propose(".OldEveryNumber").Text, StringComparison.Ordinal);
    }

    /// <summary>What cannot be read as a whole is refused: half of a question would be a claim that nobody made.</summary>
    [Theory]
    [InlineData("OldThrows", "No model")]
    [InlineData("OldAsksNothing", "asks nothing")]
    public void An_old_test_that_is_not_understood_is_refused(string test, string says)
    {
        (int exit, string text) = Propose("." + test);
        Assert.Equal(CheckExport.ExitRefused, exit);
        Assert.Contains(says, text, StringComparison.Ordinal);
    }

    /// <summary>The rule is what the test asks where that is enough, and a wrong object has none.</summary>
    [Fact]
    public void A_rule_for_the_rounds_is_found_only_where_there_is_one()
    {
        Assert.NotNull(new RoundRule(Read("OldTank")).Find(TimeSpan.FromSeconds(5)));
        Assert.NotNull(new RoundRule(Read("OldReceipt")).Find(TimeSpan.FromSeconds(5)));
        Assert.Null(new RoundRule(Read("OldLeakyTank")).Find(TimeSpan.FromSeconds(5)));

        static MethodClaim Read(string test)
        {
            CodeAssembly assembly = CodeLibrary.Beside(Assembly, null).Open(Assembly);
            return Assert.Single(MethodClaim.InTest(Assert.Single(CodeModels.Find(assembly, Here + test)), null));
        }
    }

    [Fact]
    public void A_loop_over_an_array_is_told_as_steps_and_another_loop_is_not()
    {
        CodeAssembly assembly = CodeLibrary.Beside(Assembly, null).Open(Assembly);
        MethodModel Of(string name) => CodeModels.ModelOf(Assert.Single(CodeModels.Find(assembly, Here + name)));
        Assert.Contains("(values.toList.drop k).foldl", ArrayWalk.Theorem(Of("SumEach"), "t"), StringComparison.Ordinal);
        Assert.Null(ArrayWalk.Theorem(Of("Up8"), "t"));
        Assert.Null(ArrayWalk.Theorem(Of("Running"), "t"));
    }

    private static MethodClaim Claim(ClaimKind kind, string first, string? second, string? given)
    {
        CodeLibrary library = CodeLibrary.Beside(Assembly, null);
        CodeAssembly assembly = library.Open(Assembly);
        CilMethod Of(string name) => Assert.Single(CodeModels.Find(assembly, Here + name));
        return MethodClaim.Of(kind, Of(first), second is null ? null : Of(second), given);
    }

    private static object? Call(string name, object?[] values) => typeof(Proposed).GetMethod(name, BindingFlags.Public | BindingFlags.Static)!.Invoke(null, values);

    private static object? Value(object value) => value is object[] elements ? elements.Select(static e => (int)(uint)(UInt128)e).ToArray() : (int)(uint)(UInt128)value;
}

// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>The methods that stand in a model for what .NET's LINQ does.</summary>
public class LinqTests
{
    private const string Letters = "WS";
    private const int Inputs = 62;

    /// <summary>
    /// Every pipeline of up to three steps, with every end: the method that is translated in place of .NET's code runs beside it, on arrays and on lists. The delegates write down each call, and some of
    /// them fail for some numbers, so the order of the calls and the place where a walk stops are compared, too.
    /// </summary>
    [Theory]
    [InlineData(PrimitiveTypeCode.Int32, 152)]
    [InlineData(PrimitiveTypeCode.Int64, 151)]
    [InlineData(PrimitiveTypeCode.Double, 123)]
    [InlineData(PrimitiveTypeCode.Object, 153)]
    public void A_pipeline_is_walked_as_dotnet_walks_it(PrimitiveTypeCode number, int pipelines)
    {
        MethodInfo check = typeof(LinqTests).GetMethod(nameof(Compare), BindingFlags.NonPublic | BindingFlags.Static)!;
        (Type type, Delegate make) = number switch
        {
            PrimitiveTypeCode.Int32 => (typeof(int), (Delegate)(Func<int, int>)(static x => x)),
            PrimitiveTypeCode.Int64 => (typeof(long), (Func<int, long>)(static x => (long)x << 32 | 5)),
            PrimitiveTypeCode.Double => (typeof(double), (Func<int, double>)(static x => x % 7 == 0 ? -0.0 : x / 3.0)),
            // The scale shows which one of two equal numbers was taken.
            _ => (typeof(decimal), (Func<int, decimal>)(static x => x % 2 == 0 ? x * 1.0m : x * 1.000m)),
        };
        Assert.Equal(pipelines * 2 * Inputs, (int)check.MakeGenericMethod(type).Invoke(null, [number, make])!);
    }

    private static int Compare<T>(PrimitiveTypeCode number, Func<int, T> make) where T : IComparable<T>
    {
        var random = new Random(7);
        int runs = 0;
        int[] edges = [0, 1, -1, 2, 3, 5, 7, 10, 100, int.MaxValue, int.MinValue, int.MaxValue - 1];
        // Of double, the first two have -0.0 alone.
        T[][] inputs = [[make(0)], [make(0), make(7)], .. Enumerable.Range(0, Inputs - 2).Select(n => Enumerable.Range(0, n < 6 ? n : random.Next(n < 50 ? 9 : 90)).Select(_ => make(random.Next(3) == 0 ? edges[random.Next(edges.Length)] : random.Next(-20, 20))).ToArray())];
        foreach (string steps in (string[])["", .. Shapes(1), .. Shapes(2), .. Shapes(3)])
        {
            foreach (PipelineEnd end in Enum.GetValues<PipelineEnd>())
            {
                if ((end == PipelineEnd.All && !steps.EndsWith('W')) || (end == PipelineEnd.Any && !steps.Contains('W')) || (number == PrimitiveTypeCode.Double && end is PipelineEnd.Max or PipelineEnd.Min)) continue;
                bool isAboutNumbers = end is PipelineEnd.Sum or PipelineEnd.Max or PipelineEnd.Min or PipelineEnd.Average;
                // A sum of whole numbers without a step is refused: there .NET goes another way.
                if (steps.Length == 0 && end == PipelineEnd.Sum && number is (PrimitiveTypeCode.Int32 or PrimitiveTypeCode.Int64)) continue;
                if (steps.Length == 0 && end == PipelineEnd.Average && number == PrimitiveTypeCode.Int64) continue;
                var shape = new PipelineShape(steps, end, isAboutNumbers && number != PrimitiveTypeCode.Object ? number : null, isAboutNumbers && number == PrimitiveTypeCode.Object);
                MethodInfo walk = Assembly.Load(LinqPipelines.Write(shape)).GetType(LinqPipelines.Space + "." + LinqPipelines.Class)!.GetMethod(shape.Name)!;
                if (shape.TypeParameters > 0) walk = walk.MakeGenericMethod([.. Enumerable.Repeat(typeof(T), shape.TypeParameters)]);
                foreach (T[] input in inputs)
                {
                    foreach (IReadOnlyList<T> source in (IReadOnlyList<T>[])[input, input.ToList()])
                    {
                        int seed = random.Next(1000);
                        var first = new List<string>();
                        var second = new List<string>();
                        string expected = End(() => OfDotnet(source, steps, end, Functions(steps, first, seed)));
                        string got = End(() => walk.Invoke(null, [source, .. Functions(steps, second, seed)]));
                        Assert.True(expected == got && first.SequenceEqual(second), $"{shape.Name} of {string.Join(", ", input)}: {expected} after {string.Join(' ', first)}, and {got} after {string.Join(' ', second)}");
                        runs++;
                    }
                }
            }
        }
        return runs;

        Delegate[] Functions(string steps, List<string> calls, int seed)
        {
            return [.. steps.Select((kind, step) => kind == 'W' ? (Delegate)(Func<T, bool>)(x => (Called(step, x) & 3) != 0) : (Func<T, T>)(x => make(Called(step, x) % 50 - 20)))];

            int Called(int step, T x)
            {
                calls.Add($"{step}:{Text(x)}");
                int mixed = (int)(unchecked((uint)(Fold(Text(x)) + step * 31 + seed) * 2654435761u) >> 8);
                return mixed % 40 == 0 ? throw new FormatException() : mixed;
            }
        }
    }

    private static int Fold(string text) => text.Aggregate(17, static (sum, c) => unchecked(sum * 31 + c));

    private static IEnumerable<string> Shapes(int length) => length == 0 ? [""] : Shapes(length - 1).SelectMany(static s => Letters.Select(l => s + l));

    private static object? OfDotnet<T>(IReadOnlyList<T> source, string steps, PipelineEnd end, Delegate[] functions)
    {
        IEnumerable<T> some = source;
        for (int i = 0; i < steps.Length - (end == PipelineEnd.All ? 1 : 0); i++) some = steps[i] == 'W' ? some.Where((Func<T, bool>)functions[i]) : some.Select((Func<T, T>)functions[i]);
        return end switch
        {
            PipelineEnd.Count => some.Count(),
            PipelineEnd.Any => some.Any(),
            PipelineEnd.All => some.All((Func<T, bool>)functions[^1]),
            PipelineEnd.First => some.First(),
            PipelineEnd.FirstOrDefault => some.FirstOrDefault(),
            PipelineEnd.ToArray => some.ToArray(),
            PipelineEnd.ToList => some.ToList(),
            _ => (some, end) switch
            {
                (IEnumerable<int> all, PipelineEnd.Sum) => all.Sum(),
                (IEnumerable<int> all, PipelineEnd.Max) => all.Max(),
                (IEnumerable<int> all, PipelineEnd.Average) => all.Average(),
                (IEnumerable<int> all, _) => all.Min(),
                (IEnumerable<long> all, PipelineEnd.Sum) => all.Sum(),
                (IEnumerable<long> all, PipelineEnd.Max) => all.Max(),
                (IEnumerable<long> all, PipelineEnd.Average) => all.Average(),
                (IEnumerable<long> all, _) => all.Min(),
                (IEnumerable<double> all, PipelineEnd.Average) => all.Average(),
                (IEnumerable<double> all, _) => all.Sum(),
                (IEnumerable<decimal> all, PipelineEnd.Sum) => all.Sum(),
                (IEnumerable<decimal> all, PipelineEnd.Max) => all.Max(),
                (IEnumerable<decimal> all, PipelineEnd.Average) => all.Average(),
                (IEnumerable<decimal> all, _) => all.Min(),
                _ => throw new ArgumentException("No such numbers.", nameof(source)),
            },
        };
    }

    /// <summary>How a call ends, with every bit of a number.</summary>
    private static string End(Func<object?> call)
    {
        try
        {
            return Text(call());
        }
        catch (TargetInvocationException thrown)
        {
            return thrown.InnerException!.GetType().Name;
        }
        catch (Exception thrown) when (thrown is FormatException or OverflowException or InvalidOperationException)
        {
            return thrown.GetType().Name;
        }
    }

    private static string Text(object? value) => value switch
    {
        double number => BitConverter.DoubleToInt64Bits(number).ToString("x", CultureInfo.InvariantCulture),
        decimal number => string.Join('.', decimal.GetBits(number)),
        System.Collections.IEnumerable all => $"[{string.Join(' ', all.Cast<object>().Select(Text))}]",
        _ => string.Create(CultureInfo.InvariantCulture, $"{value}"),
    };
}

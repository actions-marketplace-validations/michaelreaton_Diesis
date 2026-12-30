// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.IO;
using System.Linq;
using System.Runtime.CompilerServices;
using System.Threading;
using System.Threading.Tasks;

// How these are written is what the tests are about, also where it could be shorter or faster.
#pragma warning disable CA1822, CA1852, CA1859, CA2255

// Each number from 0x51A70000 on, and each word with "marker", is in the compiled file once. The tests change it there and ask which classes can reach it.
namespace Diesis.Samples.OldTests.Reached;

internal static class Sums
{
    public static int Add(int x) => x + 0x51A70001;

    public static int Subtract(int x) => x - 0x51A70002;

    public static int NobodyCalls(int x) => x ^ 0x51A70003;
}

internal interface IShape
{
    int Area();
}

internal sealed class Square : IShape
{
    public int Area() => 0x51A70004;

    public int OnlyBySquare => 0x51A70005;
}

internal sealed class Circle : IShape
{
    public int Area() => 0x51A70006;
}

internal interface IUnit
{
    static abstract int One { get; }
}

internal readonly struct Metre : IUnit
{
    static int IUnit.One => 0x51A70007;
}

internal static class Tables
{
    public static readonly int[] Numbers = [0x51A70008, 2, 3, 4, 5];

    public static ReadOnlySpan<int> Constant => [0x51A70009, 2, 3, 4, 5];
}

internal static class Counted
{
    public static readonly int Start = Sums.Add(0x51A7000A);

    public static int Next => 1;
}

internal enum Weight
{
    MarkerOfPounds,
    MarkerOfGrams,
}

/// <summary>What xUnit calls the class with things that many classes share.</summary>
[AttributeUsage(AttributeTargets.Class)]
internal sealed class CollectionDefinitionAttribute : Attribute;

[AttributeUsage(AttributeTargets.Method)]
internal sealed class CaseAttribute(int number) : Attribute
{
    public int Number => number;
}

[AttributeUsage(AttributeTargets.Method)]
internal sealed class CasesInAttribute(Type type) : Attribute
{
    public Type Type => type;
}

[CollectionDefinition]
internal sealed class SharedByAll
{
    public int Value => 0x51A7000B;
}

internal static class BeforeAll
{
    public static int Value { get; private set; }

    [ModuleInitializer]
    internal static void Start() => Value = 0x51A7000C;
}

internal class DirectTests
{
    public virtual int Add() => Sums.Add(1);
}

internal sealed class InheritedTests : DirectTests;

internal sealed class NothingTests
{
    public static int Nothing() => 0x51A7000D;
}

internal sealed class InterfaceTests
{
    public static int Area() => Measure(new Square());

    private static int Measure(IShape shape) => shape.Area();
}

internal sealed class UnitTests
{
    public static int One() => OneOf<Metre>();

    private static int OneOf<T>() where T : IUnit => T.One;
}

internal sealed class TableTests
{
    public static int First() => Tables.Numbers[0];
}

internal sealed class ConstantTableTests
{
    public static int First() => Tables.Constant[0];
}

internal sealed class StaticConstructorTests
{
    public static int Next() => Counted.Next;
}

internal sealed class FunctionTests
{
    public static int InOrder(int x)
    {
        Func<int, int> first = static y => y / 0x51A7000E, second = static y => y / 0x51A7000F;
        return first(second(x));
    }

    public static int Captured(int x)
    {
        Func<int, int> first = y => x + (y / 0x51A70010), second = y => x + (y / 0x51A70011);
        return first(second(x));
    }
}

internal sealed class IteratorTests
{
    public static int Sum() => Numbers().Sum();

    private static IEnumerable<int> Numbers()
    {
        yield return 1;
        yield return 0x51A70012;
    }
}

internal sealed class AsyncTests
{
    public static async Task<int> Wait()
    {
        await Task.CompletedTask;
        return 0x51A70013;
    }
}

internal sealed class EnumTests
{
    public static string Name(Weight weight) => weight.ToString();
}

internal sealed class WordTests
{
    public static string Word() => "marker of a word";
}

internal sealed class AttributeTests
{
    [Case(0x51A70014)]
    public static int OfAttribute(int x) => x;

    [CasesIn(typeof(Circle))]
    public static int OfType(int x) => x;
}

internal sealed class ReflectionTests
{
    public static object? Find(string name) => typeof(Square).GetMethod(name);
}

internal sealed class AnyObjectTests
{
    public static void Write()
    {
        var square = new Square();
        Trace.Write(square);
    }
}

[AttributeUsage(AttributeTargets.Property)]
internal sealed class CalledAttribute(string name) : Attribute
{
    public string Name => name;
}

internal class Animal
{
    [Called("marker of legs")]
    public int Legs => 0x51A70016;

    public int MarkerOfEating() => 1;

    public int MarkerOfMoving() => 1;

    public static int Double(int markerOfParameter) => markerOfParameter * 2;
}

/// <summary>This one and the next differ in nothing but their names.</summary>
internal sealed class MarkerOfOnePlain;

internal sealed class MarkerOfTwoPlain;

/// <summary>What is written is a text, and nothing can be found in it.</summary>
internal sealed class TextToUnknownCodeTests
{
    public static void Write(string text)
    {
        _ = new Animal();
        Trace.WriteLine((object)text, "x");
    }
}

/// <summary>Here two ways lead to the call, and what comes from each is not looked at.</summary>
internal sealed class EitherToUnknownCodeTests
{
    public static void Write(string text, bool first)
    {
        _ = new Animal();
        Trace.WriteLine((object)(first ? text : "none"), "x");
    }
}

internal sealed class NumberToUnknownCodeTests
{
    public static void Write(int number)
    {
        _ = new Animal();
        Trace.WriteLine(number * 2, "x");
    }
}

internal sealed class AnimalToUnknownCodeTests
{
    public static void Write(Animal animal) => Trace.WriteLine(animal, "x");
}

internal sealed class MadeByLazy
{
    public int Value { get; } = 0x51A70015;
}

internal sealed class LazyTests
{
    public static int Made() => new Lazy<MadeByLazy>().Value.Value;
}

internal sealed class DelegateByNameTests
{
    public static Delegate Find(object of, string name) => Delegate.CreateDelegate(typeof(Action), of, name);
}

internal sealed class ClockTests
{
    public static DateTime Now() => DateTime.Now;
}

internal sealed class TimeWithoutClockTests
{
    public static int Year() => new DateTime(2026, 12, 27).AddDays(1).Year;
}

internal sealed class ChanceTests
{
    public static int Next() => new Random().Next();
}

internal sealed class RepeatedNumbersTests
{
    public static int Next() => new Random(7).Next();
}

internal sealed class ThreadTests
{
    public static void Sleep() => Thread.Sleep(0);
}

internal sealed class FileTests
{
    public static string Read(string path) => File.ReadAllText(path);
}

internal sealed class MachineTests
{
    public static string? Read() => Environment.GetEnvironmentVariable("HOME");
}

internal sealed class Outer
{
    internal sealed class InsideTests
    {
        public static int Add() => Sums.Subtract(1);
    }
}

internal sealed class GenericTests<T>
{
    public static T? Nothing() => default;
}

internal sealed class NamesInsideTests
{
    public static string Name() => "Diesis.Samples.OldTests.Reached.NothingTestsXNothing";
}

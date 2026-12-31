// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>Methods with two parameters of one type that first ask if both are the same.</summary>
internal static class AskedIfSame
{
    internal enum Side { Left, Right, Top }
    internal sealed class Box(int x) { public int X = x; }

    public static bool Opposite(int a, int b) { if (a == b) return false; return (a - b + 4) % 4 == 2; }
    public static bool OppositeTurned(int a, int b) { if (b == a) return false; return (a - b + 4) % 4 == 2; }
    public static bool NotSame(int a, int b) { if (a != b) return a > b; return false; }
    public static bool Same(int a, int b) { if (a == b) return true; return a > 3 && b > 3; }
    public static bool OrMore(int a, int b) => a == b || a >= b;
    public static bool Unsigned(uint a, uint b) { if (a == b) return false; return a < b + 7; }
    public static bool Long(long a, long b) { if (a == b) return false; return (a ^ b) > 9; }
    public static bool UnsignedLong(ulong a, ulong b) { if (a == b) return false; return (a & b) == 0; }
    public static bool Short(short a, short b) { if (a == b) return false; return a + b > 0; }
    public static bool Byte(byte a, byte b) { if (a == b) return false; return a + b < 200; }
    public static bool Letter(char a, char b) { if (a == b) return false; return (a | 32) == (b | 32); }
    public static bool Answer(bool a, bool b) { if (a == b) return false; return a; }
    public static bool OfEnum(Side a, Side b) { if (a == b) return false; return a == Side.Top || b == Side.Top; }
    public static bool Throws(int a, int b) { if (a == b) throw new ArgumentException("same"); return a > b; }

    public static bool ObjectsNo(Box a, Box b) { if (ReferenceEquals(a, b)) return false; return a.X == b.X; }
    public static bool ArraysNo(int[] a, int[] b) { if (a == b) return false; return a.Length == b.Length; }
    public static bool ObjectsYes(Box a, Box b) { if (ReferenceEquals(a, b)) return true; return a.X == b.X; }
    public static bool OneObjectTwice(int n) { var one = new Box(n); return ObjectsYes(one, one); }
    public static bool TwoEqualObjects(int n) => ObjectsYes(new Box(n), new Box(n));
}

/// <summary>Loops over an object that has an object without fields somewhere in it.</summary>
internal static class HasOneWithoutFields
{
    internal sealed class Nothing;
    internal sealed class Around { public Nothing Inner = new(); public int K; }
    internal sealed class Farther { public Around Inner = new(); public Nothing? Perhaps = new(); }
    internal sealed class Direct { public int[] C = new int[4]; public readonly Nothing E = new(); }
    internal sealed class OneFurther { public int[] C = new int[4]; public readonly Around E = new(); }
    internal sealed class TwoFurther { public int[] C = new int[4]; public readonly Farther E = new(); public int N; }
    internal sealed class Only { public readonly Nothing E = new(); public readonly Nothing F = new(); }
    internal sealed class Plain { public int X; }
    internal sealed class Owner(Plain b) { public readonly Nothing E = new(); public Plain B = b; }

    public static bool Read(Direct d, int b) { for (int i = 0; i < d.C.Length; i++) if (d.C[i] >= b) return true; return false; }
    public static bool ReadOneFurther(OneFurther d, int b) { for (int i = 0; i < d.C.Length; i++) if (d.C[i] >= b) return true; return false; }
    public static bool ReadTwoFurther(TwoFurther d, int b) { for (int i = 0; i < d.C.Length; i++) if (d.C[i] >= b) return true; return false; }
    public static int ReadBeside(Only o, int b) { int sum = o is null ? 1 : 2; for (int i = 0; i < (b & 7); i++) sum += i; return sum; }

    public static int Written(OneFurther d, int b) { int seen = 0; for (int i = 0; i < d.C.Length; i++) { seen += d.C[i]; d.E.K = b; } return seen; }
    public static int WrittenOnce(TwoFurther d, int b) { int seen = 0; for (int i = 0; i < d.C.Length; i++) seen += d.C[i]; d.N = b; return seen; }
    public static int WrittenInTheArray(Direct d, int b) { int seen = 0; for (int i = 0; i < d.C.Length; i++) { seen += d.C[i]; d.C[i] = b; } return seen; }

    private static void CopyBox(Owner o) { int x = o.B.X; o.B = new Plain { X = x }; }
    public static int ReplacedByAnEqualOne(Owner o) { Plain old = o.B; CopyBox(o); old.X = 5; return o.B.X; }
}

public sealed class NothingWrittenTests
{
    private static readonly string Here = typeof(NothingWrittenTests).Assembly.Location;

    private static CilMethod Find(CodeLibrary library, Type type, string method) => Assert.Single(CodeModels.Find(library.Open(Here), $"{type.FullName}.{method}"));

    /// <summary>Two numbers that are equal are no object with two names, so the answer is part of the model like that to any other question.</summary>
    [Theory]
    [InlineData(nameof(AskedIfSame.Opposite))]
    [InlineData(nameof(AskedIfSame.OppositeTurned))]
    [InlineData(nameof(AskedIfSame.NotSame))]
    [InlineData(nameof(AskedIfSame.Same))]
    [InlineData(nameof(AskedIfSame.OrMore))]
    [InlineData(nameof(AskedIfSame.Unsigned))]
    [InlineData(nameof(AskedIfSame.Long))]
    [InlineData(nameof(AskedIfSame.UnsignedLong))]
    [InlineData(nameof(AskedIfSame.Short))]
    [InlineData(nameof(AskedIfSame.Byte))]
    [InlineData(nameof(AskedIfSame.Letter))]
    [InlineData(nameof(AskedIfSame.Answer))]
    [InlineData(nameof(AskedIfSame.OfEnum))]
    [InlineData(nameof(AskedIfSame.Throws))]
    public void Numbers_are_compared_as_numbers(string method)
    {
        int same = 0;
        RunBoth(typeof(AskedIfSame), method, input => same += Equals(input[0], input[1]) ? 1 : 0);
        Assert.True(same > 1, $"{same} runs with the same number twice");
    }

    [Theory]
    [InlineData(nameof(AskedIfSame.ObjectsNo))]
    [InlineData(nameof(AskedIfSame.ArraysNo))]
    public void One_object_with_two_names_is_still_refused_when_the_answer_matters(string method)
    {
        using CodeLibrary library = CodeLibrary.Beside(Here);
        Assert.Equal("a comparison of objects", Assert.Throws<NotModeledException>(() => new CodeModels().AddWithCondition(Find(library, typeof(AskedIfSame), method))).Construct);
    }

    [Theory]
    [InlineData(nameof(AskedIfSame.ObjectsYes))]
    [InlineData(nameof(AskedIfSame.OneObjectTwice))]
    [InlineData(nameof(AskedIfSame.TwoEqualObjects))]
    public void One_object_with_two_names_has_a_model_when_the_answer_does_not_matter(string method) => RunBoth(typeof(AskedIfSame), method);

    /// <summary>The model gives back only the answer, and not the object as something that has changed.</summary>
    [Theory]
    [InlineData(nameof(HasOneWithoutFields.Read))]
    [InlineData(nameof(HasOneWithoutFields.ReadOneFurther))]
    [InlineData(nameof(HasOneWithoutFields.ReadTwoFurther))]
    [InlineData(nameof(HasOneWithoutFields.ReadBeside))]
    public void An_object_without_fields_is_not_changed(string method) => Assert.Empty(RunBoth(typeof(HasOneWithoutFields), method).Written);

    [Theory]
    [InlineData(nameof(HasOneWithoutFields.Written))]
    [InlineData(nameof(HasOneWithoutFields.WrittenOnce))]
    [InlineData(nameof(HasOneWithoutFields.WrittenInTheArray))]
    public void What_is_written_beside_it_is_seen(string method) => Assert.Equal([0], RunBoth(typeof(HasOneWithoutFields), method).Written);

    /// <summary>After this call nothing has another value, but there is another object.</summary>
    [Fact]
    public void Another_object_beside_it_is_seen()
    {
        using CodeLibrary library = CodeLibrary.Beside(Here);
        Assert.Equal("an array or object that a call may have replaced",
            Assert.Throws<NotModeledException>(() => new CodeModels().AddWithCondition(Find(library, typeof(HasOneWithoutFields), nameof(HasOneWithoutFields.ReplacedByAnEqualOne)))).Construct);
    }

    /// <summary>Runs the method and its model.</summary>
    private static MethodModel RunBoth(Type type, string method, Action<object?[]>? look = null)
    {
        using CodeLibrary library = CodeLibrary.Beside(Here);
        var models = new CodeModels();
        CilMethod found = Find(library, type, method);
        models.AddWithCondition(found);
        MethodModel model = CodeModels.ModelOf(found);
        var runner = new ModelRunner(models);
        MethodInfo compiled = type.GetMethod(method)!;
        int runs = 0;
        foreach (object?[] input in CompiledCodeSupport.Inputs(CompiledCodeSupport.LeavesOf(model, compiled), new Random(5), 400))
        {
            look?.Invoke(input);
            (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, input, Assert.Fail);
            Assert.True(runner.Agrees(model, given, result, exception, out string ends), $"{method}({string.Join(", ", input)}): model {ends}, .NET {exception ?? result?.ToString()}");
            runs++;
        }
        Assert.True(runs > 3, $"{runs} runs");
        return model;
    }
}

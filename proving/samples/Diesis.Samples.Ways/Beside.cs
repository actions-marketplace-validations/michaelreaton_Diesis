// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Numerics;

namespace Diesis.Samples.Ways.Beside;

internal sealed class Box
{
    public int[] Items = [1, 2];
    public int Number;
}

/// <summary>The model is made of a method here, and the method with the same name in <see cref="Done"/> runs. Each pair differs in one way that a comparison of ordinary results can miss.</summary>
internal static class Said
{
    public static int Smallest(int n) => n < 0 ? -n : n;
    public static int LongText(string? text) => text is null ? 0 : text.Length;
    public static bool NotANumber(double x, double y) => x <= y;
    public static double Zero(double x) => x;
    public static int Thrown(int n) => n > 3 ? throw new InvalidOperationException() : n;
    public static int NothingThrown(int n) => n > 3 ? throw new InvalidOperationException() : n;
    public static int Element(int[] items) => items.Length;
    public static int Field(Box box) => box.Number;
    public static int DividedByZero(Box box, int n) => box.Number / n;
    public static int OneObject(Box one, Box other) => one.Number + other.Number;
    public static void LeavesNull(Box box) { box.Items = new int[1]; }
    public static void Replaced(Box box) { }
    public static int[] GivenBack(int[] items) => [.. items];
    public static BigInteger Power(BigInteger a, int by) => by > 20 ? a : BigInteger.Pow(a, by);
    public static int WritesFirst(Box box, int n) => n > 3 ? throw new InvalidOperationException() : box.Number;
}

/// <summary>What runs in place of the methods in <see cref="Said"/>.</summary>
internal static class Done
{
    public static int Smallest(int n) => n == int.MinValue ? 0 : n < 0 ? -n : n;
    public static int LongText(string? text) => text!.Length;
    public static bool NotANumber(double x, double y) => !(x > y);
    public static double Zero(double x) => x + 0.0;
    public static int Thrown(int n) => n > 3 ? throw new ArgumentException("") : n;
    public static int NothingThrown(int n) => n;
    public static int Element(int[] items) { if (items.Length > 1) items[1]++; return items.Length; }
    public static int Field(Box box) { box.Items = [.. box.Items, 1]; return box.Number; }
    public static int DividedByZero(Box box, int n) => n == 0 ? throw new OverflowException() : box.Number / n;
    public static int OneObject(Box one, Box other) => ReferenceEquals(one, other) ? -1 : one.Number + other.Number;
    public static void LeavesNull(Box box) { box.Items = null!; }
    public static void Replaced(Box box) { box.Items = box.Items.AsSpan().ToArray(); }
    public static int[] GivenBack(int[] items) => items;
    public static BigInteger Power(BigInteger a, int by) => by > 20 ? a : by < 0 ? 0 : BigInteger.Pow(a, by);
    public static int WritesFirst(Box box, int n) { if (n <= 3) return box.Number; box.Number ^= 1; throw new InvalidOperationException(); }
}

/// <summary>Here the method is the one of the model. Each has something that a check can take for a difference.</summary>
internal static class Alike
{
    public static void Replaces(Box box) { box.Items = box.Items.AsSpan().ToArray(); }
    public static double NotANumber(double x) => x * 0;
    public static int OneObject(Box one, Box other) { one.Number = 1; return other.Number; }
    public static string? Null(string? text) => text;
    public static int Thrown(int[] items, int n) { items[0] = 5; return items[n]; }
    public static int[] New(int n) => new int[n & 7];
}

/// <summary>What these give has no value in a model, and they write something too, so it is one part of what they leave. They are refused by name.</summary>
internal static class NotSaid
{
    public static Exception GivesAnException(Box box) { box.Number = 1; return new InvalidOperationException(); }
    public static string GivesAText(Box box, double number) { box.Number++; return "it is " + number; }
}

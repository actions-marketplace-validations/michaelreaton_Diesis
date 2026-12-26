// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Reflection;

namespace Diesis.Kernel.Tests;

/// <summary>The methods that the proofs are about. They are internal or private, so the sample tests find them by their names.</summary>
internal static class KernelMethods
{
    public static readonly Func<uint, uint, ulong> ConversionKey = Find<Func<uint, uint, ulong>>("Diesis.ValueStore", "ConversionKey");
    public static readonly Func<ExprId, ExprId, ulong> EqualityKey = Find<Func<ExprId, ExprId, ulong>>("Diesis.TypeChecker", "EqualityKey");
    public static readonly Func<uint, int, ulong> PlanKey = Find<Func<uint, int, ulong>>("Diesis.ValueChecker", "PlanKey");
    public static readonly Func<uint, ExprId> Nth = Find<Func<uint, ExprId>>("Diesis.TermNodes", "Nth");
    public static readonly Func<uint, uint> Before = Find<Func<uint, uint>>("Diesis.TermNodes", "Before");
    public static readonly Func<long, int> From = Find<Func<long, int>>("Diesis.TermNodes", "From");
    public static readonly Func<ulong, ulong, uint> RanksPortable = Find<Func<ulong, ulong, uint>>("Diesis.ValueChecker", "RanksPortable");

    private static T Find<T>(string type, string method) where T : Delegate
        => typeof(ExprArena).Assembly.GetType(type, throwOnError: true)!
            .GetMethod(method, BindingFlags.Static | BindingFlags.Public | BindingFlags.NonPublic, Array.ConvertAll(typeof(T).GetMethod("Invoke")!.GetParameters(), static p => p.ParameterType))!
            .CreateDelegate<T>();
}

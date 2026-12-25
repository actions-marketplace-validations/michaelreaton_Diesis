// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_PLACES
using System;
using System.Diagnostics;
using System.IO;
using System.Linq;
using System.Runtime.CompilerServices;

namespace Diesis.Tests;

/// <summary>
/// With <c>-p:DiesisPlaces=true</c>: a check that a <see cref="TypeChecker"/> makes, for whatever
/// test, fails with an exception that is no verdict when the shipped kernel would have given it an answer
/// that does not hold any more. Tests that hand a <see cref="ValueChecker"/> a smaller view themselves
/// want to see the refusal, and get it.
/// </summary>
internal static class PlacesGuard
{
    [ModuleInitializer]
    internal static void Start() => Places.OnUnseen = (latest, visibleBelow) =>
    {
        var trace = new StackTrace(1, false);
        if (!trace.GetFrames().Any(f => f.GetMethod()?.DeclaringType == typeof(TypeChecker))) return;
        string what = $"An answer that read place {latest} was kept for a check that sees up to {visibleBelow}.\n{trace}";
        // An exception on another thread may be reported as something else.
        if (Environment.GetEnvironmentVariable("DIESIS_PLACES_LOG") is { } log) File.AppendAllText($"{log}.{Environment.ProcessId}", what);
        throw new InvalidOperationException(what);
    };
}
#endif

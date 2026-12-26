// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Collections.Generic;
using System.Threading;

namespace Diesis.Kernel;

/// <summary>What a caller may ask of one question to a <see cref="ProofSession"/>.</summary>
public sealed class QuestionOptions
{
    /// <summary>
    /// Constants of the base the caller wants to know about as well, by name. What the question
    /// itself declares is always in <see cref="CheckResult.Declarations"/>.
    /// </summary>
    public IReadOnlyCollection<string> Names { get; init; } = [];

    /// <summary>
    /// The most steps the kernel takes for one declaration, from 1, or null for no bound. Past
    /// it the answer is <see cref="CheckVerdict.Declined"/>, on every machine alike. A bounded
    /// check takes another route through some proofs and can be slower.
    /// </summary>
    public long? StepLimit { get; init; }

    /// <summary>
    /// Stops the question, for example after a time. <see cref="ProofSession.Check(string, QuestionOptions?)"/>
    /// then throws <see cref="System.OperationCanceledException"/>, and the session goes on.
    /// </summary>
    public CancellationToken CancellationToken { get; init; }
}

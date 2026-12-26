// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Threading;
using Diesis.Cli;
using Diesis.Cli.Session;
using Diesis.Load;

namespace Diesis.Kernel;

/// <summary>
/// A library that was checked once and stays, so that new declarations on top of it are checked
/// without checking it again.
/// </summary>
/// <remarks>
/// <para>
/// Each question is a file in the format of lean4export. It names constants of the base as if
/// they stood above it. The kernel checks everything new in it, by the rules of a whole file,
/// against the base this process checked. The file may repeat declarations of the base, as every
/// export of <c>leanexport</c> does. They are compared with those of the base in every part and
/// not checked again. A name of the base with any other declaration is rejected. In one file a
/// name cannot be declared twice at all, not even in the same way.
/// </para>
/// <para>
/// A question is written like a file of its own: it has the header, the names, levels and terms it
/// uses, and from Lean 4.38 on it numbers each of these from the start and without gaps. Records
/// cut out of a larger export have to be numbered again.
/// </para>
/// <para>
/// A question leaves nothing behind. Whether it was accepted, rejected, declined, cancelled
/// or failed, the next one sees the base and itself. So two questions may use the same name, and a
/// question cannot use what an earlier one declared: put both into one. Any number of threads
/// may ask at the same time.
/// </para>
/// <para>
/// The session holds the base in memory for as long as it is referred to.
/// </para>
/// </remarks>
public sealed class ProofSession
{
    private readonly CheckedBase? _base;

    private ProofSession(CheckResult result, CheckedBase? kept)
    {
        Base = result;
        _base = kept;
    }

    /// <summary>
    /// What the kernel says about the base. Questions can be asked only if it was accepted.
    /// </summary>
    public CheckResult Base { get; }

    /// <summary>How many constants the base has. Zero if it was not accepted.</summary>
    public int Count => _base?.Count ?? 0;

    /// <summary>
    /// Checks a file as <see cref="ProofChecker.Check"/> does, with the same options and
    /// exceptions, and keeps it if it is accepted. Look at <see cref="Base"/> for the verdict.
    /// </summary>
    /// <param name="exportPath">The path of the export file of the base.</param>
    /// <param name="options">What to report about the base, and limits for its check.</param>
    /// <exception cref="ArgumentException">
    /// A memory limit is set. It would hold for the base alone, so set one for the process.
    /// </exception>
    public static ProofSession Open(string exportPath, CheckOptions? options = null)
    {
        if (options?.MemoryLimitBytes is not null)
            throw new ArgumentException("A session takes no memory limit. Set one for the process.", nameof(options));
        CheckResult result = ProofChecker.CheckAndKeep(exportPath, options, keep: true, out CheckedBase? kept);
        return new ProofSession(result, result.Verdict == CheckVerdict.Accepted ? kept : null);
    }

    /// <summary>Checks what the file at the path declares on top of the base.</summary>
    /// <param name="exportPath">The path of an export with what is new. It may repeat what the base has.</param>
    /// <param name="options">What to report, and limits for this question.</param>
    /// <returns>
    /// The verdict on the question. If it was accepted, <see cref="CheckResult.Declarations"/>
    /// has everything it declares, and <see cref="DeclarationInfo.IsProved"/> says which of it is a theorem with a complete proof.
    /// </returns>
    /// <exception cref="InvalidOperationException">The base was not accepted.</exception>
    /// <exception cref="IOException">The file could not be opened or read.</exception>
    /// <exception cref="UnauthorizedAccessException">The file may not be read.</exception>
    /// <exception cref="ArgumentException">A name in <see cref="QuestionOptions.Names"/> is not a well-formed Lean name.</exception>
    /// <exception cref="ArgumentOutOfRangeException">The step limit is not positive.</exception>
    /// <exception cref="OperationCanceledException">The question was cancelled.</exception>
    /// <exception cref="CheckerFaultException">The checker itself failed. This is no verdict.</exception>
    public CheckResult Check(string exportPath, QuestionOptions? options = null)
    {
        ArgumentException.ThrowIfNullOrEmpty(exportPath);
        return Ask(() => ExportReader.ReadFile(exportPath, CheckedBase.ReaderOptions), options);
    }

    /// <summary>Checks what the export in the stream declares on top of the base.</summary>
    /// <param name="export">An export with what is new. It may repeat what the base has. It is read to its end and left open.</param>
    /// <param name="options">What to report, and limits for this question.</param>
    /// <inheritdoc cref="Check(string, QuestionOptions?)"/>
    public CheckResult Check(Stream export, QuestionOptions? options = null)
    {
        ArgumentNullException.ThrowIfNull(export);
        return Ask(() => new ExportReader(CheckedBase.ReaderOptions).Read(export), options);
    }

    /// <summary>Checks declarations that were built in C# on top of the base.</summary>
    /// <param name="question">The declarations.</param>
    /// <param name="options">What to report, and limits for this question.</param>
    /// <inheritdoc cref="Check(string, QuestionOptions?)"/>
    public CheckResult Check(Question question, QuestionOptions? options = null)
    {
        ArgumentNullException.ThrowIfNull(question);
        using Stream export = question.OpenRead();
        return Check(export, options);
    }

    /// <summary>What is known about constants of the base: their kinds, statements and axioms.</summary>
    /// <param name="names">Their names, as in <see cref="CheckOptions.Names"/>.</param>
    /// <returns>Those the base declares, under the text they were asked by.</returns>
    /// <exception cref="InvalidOperationException">The base was not accepted.</exception>
    /// <exception cref="ArgumentException">A name is not a well-formed Lean name.</exception>
    public IReadOnlyDictionary<string, DeclarationInfo> Describe(params IReadOnlyCollection<string> names)
    {
        ArgumentNullException.ThrowIfNull(names);
        CheckedBase kept = Accepted();
        var infos = new Dictionary<string, DeclarationInfo>();
        foreach ((string text, SessionConstant constant) in kept.Describe(ProofChecker.CopyNames(names), new QuestionLimits()))
            infos.Add(text, Info(constant));
        return infos.AsReadOnly();
    }

    private CheckedBase Accepted()
        => _base ?? throw new InvalidOperationException(
            $"The base of this session was not accepted, so nothing can be checked on top of it: {Base.Reason}");

    private CheckResult Ask(Func<ExportFile> question, QuestionOptions? options)
    {
        CheckedBase kept = Accepted();
        options ??= new QuestionOptions();
        if (options.StepLimit is { } limit) ArgumentOutOfRangeException.ThrowIfNegativeOrZero(limit, nameof(options));
        string[] names = ProofChecker.CopyNames(options.Names);
        options.CancellationToken.ThrowIfCancellationRequested();

        var stop = new CheckCancellation();
        SessionAnswer answer;
        using (options.CancellationToken.Register(static state => ((CheckCancellation)state!).Request(), stop))
        {
            try
            {
                answer = kept.Ask(question, names, new QuestionLimits { Steps = options.StepLimit, Stop = stop });
            }
            catch (OperationCanceledException) when (options.CancellationToken.IsCancellationRequested)
            {
                throw new OperationCanceledException(options.CancellationToken);
            }
            catch (Exception ex) when (ex is not (IOException or UnauthorizedAccessException))
            {
                throw new CheckerFaultException("The checker failed. This is a defect in the checker and no verdict on the question.", ex);
            }
        }

        var axioms = new Dictionary<string, AxiomInfo>();
        var declarations = new Dictionary<string, DeclarationInfo>();
        foreach ((string text, SessionConstant constant) in answer.Named) declarations[text] = Info(constant);
        foreach (SessionConstant constant in answer.Declared)
        {
            DeclarationInfo info = Info(constant);
            declarations[constant.Name] = info;
            foreach (AxiomInfo axiom in info.Axioms) axioms[axiom.Name] = axiom;
        }

        CheckVerdict verdict = answer.Verdict switch
        {
            QuestionVerdict.Accepted => CheckVerdict.Accepted,
            QuestionVerdict.Rejected => CheckVerdict.Rejected,
            _ => CheckVerdict.Declined,
        };
        return new CheckResult(verdict, answer.Reason, answer.FailedDeclaration, false, AskedOnce, LibraryHost.Sorted([.. axioms.Values]), declarations.AsReadOnly());
    }

    private const string AskedOnce = "The second kernel is not asked about a question to a session.";

    private static DeclarationInfo Info(SessionConstant constant)
    {
        var axioms = new List<AxiomInfo>(constant.Axioms.Count);
        foreach (SessionAxiom axiom in constant.Axioms)
            axioms.Add(new AxiomInfo(axiom.Name, axiom.Statement.ToHex(), axiom.IsStandard));
        return new DeclarationInfo(constant.Name, LibraryHost.KindOf(constant.Kind), constant.Statement.ToHex(), LibraryHost.Sorted(axioms));
    }
}

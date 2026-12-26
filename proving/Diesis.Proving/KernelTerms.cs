// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using Diesis.Cli;

namespace Diesis.Proving;

/// <summary>Makes terms of the kernel from the terms of a model.</summary>
/// <param name="terms">Where the terms are made.</param>
/// <param name="names">The names they use.</param>
/// <param name="instead">Other names for some constants. For the comparison with a proof there are none.</param>
internal sealed class KernelTerms(ExprArena terms, NameTable names, IReadOnlyDictionary<string, string>? instead = null)
{
    private readonly Dictionary<LeanBinder, uint> _depths = [];
    private readonly HashSet<string> _constants = [];
    private uint _depth;

    /// <summary>The names of all constants used so far.</summary>
    public IReadOnlyCollection<string> Constants => _constants;

    public NameId Name(string name)
        => LeanName.TryParse(names, name, out NameId id) ? id : throw new InvalidOperationException($"'{name}' is no name of Lean.");

    public ExprId Of(LeanTerm term)
    {
        switch (term)
        {
            case LeanNotation written:
                return Of(written.Term);
            case LeanChoice choice:
                return Of(choice.Term);
            case LeanRecord record:
                return Of(record.Term);
            case LeanConst constant when instead is not null && instead.TryGetValue(constant.Name, out string? other):
                return Of(LeanTerm.Const(other, [.. constant.Levels]));
            case LeanConst constant:
                _constants.Add(constant.Name);
                return terms.Const(Name(constant.Name), [.. constant.Levels.Select(terms.Levels.Literal)]);
            case LeanNumber number:
                return terms.NatLit(number.Value);
            case LeanText text:
                return terms.StrLit(text.Value);
            case LeanVariable variable:
                return terms.BVar(_depth - 1 - _depths[variable.Binder]);
            case LeanApplication application:
            {
                ExprId function = Of(application.Function);
                return terms.App(function, Of(application.Argument));
            }
            case LeanLambda lambda:
            {
                NameId name = Name(lambda.Binder.Name);
                ExprId type = Of(lambda.Binder.Type);
                ExprId body = Under(lambda.Binder, lambda.Body);
                return lambda.IsType ? terms.Forall(name, type, body) : terms.Lam(name, type, body);
            }
            case LeanLet let:
            {
                ExprId type = Of(let.Binder.Type);
                ExprId value = Of(let.Value);
                return terms.Let(Name(let.Binder.Name), type, value, Under(let.Binder, let.Body));
            }
            default:
                throw new InvalidOperationException($"No term for {term.GetType().Name}.");
        }
    }

    // One binder object can stand in two terms, one after the other: in a definition's type and in its value.
    private ExprId Under(LeanBinder binder, LeanTerm body)
    {
        _depths.Add(binder, _depth++);
        ExprId result = Of(body);
        _depth--;
        _depths.Remove(binder);
        return result;
    }
}

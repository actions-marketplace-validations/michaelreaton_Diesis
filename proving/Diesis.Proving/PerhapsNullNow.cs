// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;

namespace Diesis.Proving;

/// <summary>
/// What to tell someone whose proof is about a model in which an array or object was never null, where the model has both cases now: because of a <c>?</c> that was added in C#, or because
/// the model was written by a version of Diesis before 2.1.0, which left null out.
/// </summary>
internal static class PerhapsNullNow
{
    private const string Option = "Option ";

    /// <summary>For the parameters of a method.</summary>
    /// <param name="definition">The model as it is now.</param>
    /// <param name="had">The type that a parameter has in the proof, as Lean writes it. Null when it has no such parameter.</param>
    /// <returns>Null when there is no such parameter.</returns>
    public static string? Say(LeanDefinition definition, Func<int, string?> had)
    {
        bool[] now = [.. definition.Parameters.Select((p, i) => ContentOf(p.Type.Write()) is { } content && had(i) == content)];
        if (!now.Contains(true)) return null;
        string[] names = [.. definition.Parameters.Where((_, i) => now[i]).Select(static p => $"`{p.Name}`")];
        string call = string.Concat(definition.Parameters.Select((p, i) => now[i] ? $" (some {p.Name})" : " " + p.Name));
        return $"{string.Join(" and ", names)} may be null now: C# writes the parameter with a `?`, and the model takes `none` for null. What was proved is about calls without null, and is written "
            + $"`{definition.Name}{call}` from now on.";
    }

    /// <summary>For the fields of a structure.</summary>
    /// <param name="structure">The structure as it is now.</param>
    /// <param name="had">The type that a field has in the proof, as Lean writes it. Null when it has no such field.</param>
    /// <returns>Null when there is no such field.</returns>
    public static string? Say(LeanStructure structure, Func<string, string?> had)
    {
        string[] names = [.. structure.Fields.Where(f => ContentOf(f.Type.Write()) is { } content && had(f.Name) == content).Select(static f => f.Name)];
        if (names.Length == 0) return null;
        return $"{string.Join(" and ", names.Select(static n => $"`{n}`"))} may be null now: C# writes the field with a `?`, and the model has `none` for null. What was proved is about objects without null there, "
            + $"and is written with `{names[0]} := some x`, or with the assumption `s.{names[0]} = some x`, from now on.";
    }

    /// <summary>What to say about each model that a file had before in the other form.</summary>
    /// <param name="before">The text of the file.</param>
    /// <param name="structures">The structures that it has now.</param>
    /// <param name="definitions">The definitions that it has now.</param>
    public static IEnumerable<string> Since(string before, IEnumerable<LeanStructure> structures, IEnumerable<LeanDefinition> definitions)
    {
        foreach (LeanStructure structure in structures)
        {
            string head = $"\nstructure {structure.Name} where\n";
            int at = before.IndexOf(head, StringComparison.Ordinal);
            if (at < 0) continue;
            string[] fields = [.. before[(at + head.Length)..].Split('\n').TakeWhile(static l => l.StartsWith("  ", StringComparison.Ordinal))];
            if (Say(structure, name => fields.FirstOrDefault(f => f.StartsWith($"  {name} : ", StringComparison.Ordinal))?[(name.Length + 5)..]) is { } text) yield return $"{structure.Name}: {text}";
        }
        foreach (LeanDefinition definition in definitions)
        {
            // The names and the order of the parameters are those of the code. A definition with other ones is of other code.
            LeanDefinition without = definition with { Parameters = [.. definition.Parameters.Select(static p => ContentOf(p.Type.Write()) is { } content ? new LeanBinder(p.Name, LeanTerm.Const(content)) : p)] };
            if (!definition.Name.EndsWith(LeanNames.When, StringComparison.Ordinal) && before.Contains($"\ndef {definition.Name}{without.WriteParameters()} : ", StringComparison.Ordinal)
                && Say(definition, i => without.Parameters[i].Type.Write()) is { } text) yield return text;
        }
    }

    /// <summary>What an <c>Option</c> is of, as Lean writes it. Null for another type.</summary>
    public static string? ContentOf(string type)
        => !type.StartsWith(Option, StringComparison.Ordinal) ? null : type[Option.Length] == '(' ? type[(Option.Length + 1)..^1] : type[Option.Length..];
}

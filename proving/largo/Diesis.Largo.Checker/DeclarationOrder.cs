// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Collections.Generic;
using System.Linq;

namespace Diesis.Largo;

/// <summary>Brings the declarations of a file into the order that the check needs. Nothing is proved about this class. A wrong order can only make the check refuse something.</summary>
/// <remarks>The order is the one of con-leche's preparation (ConLeche/Frontend/Prepare.lean and NatOpGround.lean).</remarks>
public sealed class DeclarationOrder(Trees trees)
{
    private static readonly Dictionary<string, string[]> s_needs = new()
    {
        ["pred"] = ["pred"],
        ["add"] = ["add"],
        ["sub"] = ["pred", "sub"],
        ["mul"] = ["add", "mul"],
        ["pow"] = ["add", "mul", "pow"],
        ["beq"] = ["beq"],
        ["ble"] = ["ble"],
        ["div"] = ["pred", "sub", "ble", "div"],
        ["mod"] = ["pred", "sub", "ble", "mod"],
        ["gcd"] = ["ble", "mod", "gcd"],
        ["land"] = ["add", "mul", "ble", "div", "mod", "land"],
        ["lor"] = ["add", "sub", "mul", "ble", "div", "mod", "lor"],
        ["xor"] = ["add", "mul", "ble", "div", "mod", "xor"],
        ["shiftLeft"] = ["sub", "mul", "ble", "shiftLeft"],
        ["shiftRight"] = ["sub", "ble", "div", "shiftRight"],
    };

    /// <summary>First the basic declarations, each one from the file if the file has it. Then the others, with what the operations on numbers need before them.</summary>
    public List<int> Prepare(IReadOnlyList<int> basic, IReadOnlyList<int> file)
    {
        List<int> front = [];
        List<int> rest = [.. file];
        foreach (int declaration in basic)
        {
            int name = Names(declaration)[0];
            int own = rest.FindIndex(d => Names(d).Contains(name));
            front.Add(own < 0 ? declaration : rest[own]);
            if (own >= 0) rest.RemoveAt(own);
        }
        return Move([.. front, .. rest]);
    }

    private List<int> Move(List<int> declarations)
    {
        int nat = trees.Tree(1, trees.Tree(0), trees.Text("Nat"));
        Dictionary<int, int[]> needs = s_needs.ToDictionary(p => Name(nat, p.Key), p => p.Value.Select(n => Name(nat, n)).ToArray());
        Dictionary<int, int> places = [];
        for (int i = 0; i < declarations.Count; i++) foreach (int name in Names(declarations[i])) places.TryAdd(name, i);
        Dictionary<int, int> targets = [];
        for (int i = 0; i < declarations.Count; i++)
        {
            if (trees.Tag(declarations[i]) != 1 || !needs.TryGetValue(Names(declarations[i])[0], out int[]? needed)) continue;
            foreach (int name in needed)
            {
                if (!places.TryGetValue(name, out int place) || place <= i) continue;
                Stack<int> open = new([place]);
                while (open.TryPop(out int one))
                {
                    if (targets.TryGetValue(one, out int target) && target <= i) continue;
                    targets[one] = i;
                    foreach (int used in Used(declarations[one])) if (places.TryGetValue(used, out int other) && other > i && other != one) open.Push(other);
                }
            }
        }
        if (targets.Count == 0) return declarations;
        return [.. Enumerable.Range(0, declarations.Count).OrderBy(i => targets.TryGetValue(i, out int t) ? (t, 0, i) : (i, 1, i)).Select(i => declarations[i])];
    }

    private int Name(int before, string last) => trees.Tree(1, before, trees.Text(last));

    private List<int> Constants(int declaration) => trees.Tag(declaration) switch
    {
        4 => [.. trees.Items(trees.Part(declaration, 0)).Select(c => trees.Part(c, 0))],
        5 => [trees.Part(declaration, 1)],
        _ => [trees.Part(declaration, 0)],
    };

    private List<int> Names(int declaration) => [.. Constants(declaration).Select(c => trees.Part(c, 0))];

    /// <summary>The constants that a declaration speaks about.</summary>
    private HashSet<int> Used(int declaration) => Used(Terms(declaration));

    /// <summary>The types and values of a declaration.</summary>
    private Stack<int> Terms(int declaration)
    {
        int tag = trees.Tag(declaration);
        if (tag == 5) return [];
        Stack<int> open = new(Constants(declaration).Select(c => trees.Part(c, 2)));
        if (tag is 1 or 2 or 3) open.Push(trees.Part(declaration, 1));
        if (tag == 4)
        {
            foreach (int constant in trees.Items(trees.Part(declaration, 0)))
            {
                if (trees.Tag(constant) == 5) foreach (int rule in trees.Items(trees.Part(constant, 4))) open.Push(trees.Part(rule, 3));
            }
        }
        return open;
    }

    private HashSet<int> Used(Stack<int> open)
    {
        HashSet<int> used = [];
        HashSet<int> seen = [];
        while (open.TryPop(out int term))
        {
            if (!seen.Add(term)) continue;
            int tag = trees.Tag(term);
            if (tag is 3 or 9) used.Add(trees.Part(term, 0));
            if (tag == 9) open.Push(trees.Part(term, 2));
            if (tag is >= 4 and <= 7) foreach (int part in trees.Parts(term)) open.Push(part);
        }
        return used;
    }

    /// <summary>Whether a declaration that the check declines has to be rejected: it uses <c>sorryAx</c>, and no declaration before it has that name. The check itself does not know the difference, because it stores no <c>sorryAx</c>.</summary>
    public bool UsesUndeclaredSorry(IReadOnlyList<int> declarations, int place)
    {
        int sorry = Name(trees.Tree(0), "sorryAx");
        return Used(declarations[place]).Contains(sorry) && !declarations.Take(place).Any(d => trees.Tag(d) == 0 && Names(d)[0] == sorry);
    }

    /// <summary>Whether one of the declarations speaks about one of these constants. A number speaks about <c>Nat</c>, which is its type, and a text about <c>String</c>.</summary>
    public bool UsesOneOf(IReadOnlyList<int> declarations, HashSet<int> names)
    {
        if (names.Count == 0) return false;
        bool hasNat = names.Contains(Name(trees.Tree(0), "Nat"));
        bool hasString = names.Contains(Name(trees.Tree(0), "String"));
        return declarations.Any(d => Used(d).Overlaps(names) || (hasNat || hasString) && Literals(Terms(d)) is var kinds && (hasNat && kinds.Contains(0) || hasString && kinds.Contains(1)));
    }

    /// <summary>Whether the file has Lean's quotient types and also a declaration of its own with one of their names. Lean refuses the second one of the two, whichever it is.</summary>
    public bool DeclaresQuotientsTwice(IReadOnlyList<int> declarations)
    {
        if (!declarations.Any(d => trees.Tag(d) == 5)) return false;
        int type = Name(trees.Tree(0), "Quot");
        int[] names = [type, Name(type, "mk"), Name(type, "lift"), Name(type, "ind")];
        return declarations.Any(d => trees.Tag(d) != 5 && Names(d).Any(names.Contains));
    }

    /// <summary>Whether a declaration with an unknown constant is declined and not rejected. That is so for a text before the declarations for texts, and for <c>sorryAx</c>.</summary>
    /// <param name="environment">What the check had at hand when it stopped.</param>
    /// <param name="subject">The term with the unknown constant, or the constant that has this term as its type. So it is the term that con-leche speaks about, whatever else the declaration has.</param>
    public bool IsUnknownDeclined(int environment, int subject)
    {
        // A term with the tag 0 has one part.
        int term = trees.Tag(subject) == 0 && trees.Parts(subject) is [_, _, int type] ? type : subject;
        HashSet<int> used = Used(new Stack<int>([term]));
        if (Literals([term]).Contains(1) || used.Contains(Name(trees.Tree(0), "sorryAx"))) return true;
        // Only what is certainly wrong is rejected: a name that nothing has, or a number or bytes before the declarations for them.
        HashSet<int> stored = [.. trees.Items(trees.Part(environment, 0)).Select(c => trees.Part(trees.Part(c, 0), 0))];
        return used.IsSubsetOf(stored) && Literals([term]).Count == 0;
    }

    /// <summary>Whether a declaration with a projection that the check has no entry for is declined and not rejected. Lean accepts such a projection only if it is one out of a structure with indices. The rule is <c>projMissError</c> of con-leche (ConLeche/Kernel/Core.lean) and the questions before it in ConLeche/Cached/CoreC.lean.</summary>
    /// <param name="environment">The declarations before, as the check has stored them.</param>
    /// <param name="type">The type of what is projected.</param>
    /// <param name="structure">The name in the projection.</param>
    /// <param name="index">The number of the field in the projection.</param>
    public bool IsProjectionDeclined(int environment, int type, int structure, int index)
    {
        int arguments = 0;
        int head = type;
        for (; trees.Tag(head) == 4; head = trees.Part(head, 0)) arguments++;
        if (trees.Tag(head) != 3 || trees.Part(head, 0) != structure) return false;
        Dictionary<int, int> constants = [];
        foreach (int constant in trees.Items(trees.Part(environment, 0))) constants.TryAdd(trees.Part(trees.Part(constant, 0), 0), constant);
        if (!constants.TryGetValue(structure, out int stored)) return false;
        foreach (int table in trees.Items(trees.Part(environment, 1)))
        {
            if (trees.Part(table, 0) != structure) continue;
            // Every other difference from the entry is an error in the file.
            return IsBelow(index, trees.Part(table, 4)) && trees.Part(table, 2) == Trees.SmallNumber(arguments) && trees.Items(trees.Part(table, 1)).Count != trees.Items(trees.Part(head, 1)).Count;
        }
        if (trees.Tag(stored) != 3) return false;
        int abilities = trees.Part(stored, 1);
        return trees.Items(trees.Part(abilities, 4)) is [int one] && IsBelow(trees.Part(abilities, 2), Trees.SmallNumber(arguments))
            && constants.TryGetValue(one, out int constructor) && trees.Tag(constructor) == 4 && IsBelow(index, trees.Part(constructor, 2));
    }

    /// <summary>Compares two numbers, of which the second one is small.</summary>
    private static bool IsBelow(int number, int limit) => number < 0 && ~number < ~limit;

    /// <summary>Which kinds of literals a term has: 0 for numbers, 1 for texts, 2 for bytes.</summary>
    private HashSet<int> Literals(IEnumerable<int> terms)
    {
        HashSet<int> kinds = [];
        Stack<int> open = new(terms);
        HashSet<int> seen = [];
        while (open.TryPop(out int term))
        {
            if (!seen.Add(term)) continue;
            int tag = trees.Tag(term);
            if (tag == 8) kinds.Add(trees.Tag(trees.Part(term, 0)));
            if (tag == 9) open.Push(trees.Part(term, 2));
            if (tag is >= 4 and <= 7) foreach (int part in trees.Parts(term)) open.Push(part);
        }
        return kinds;
    }
}

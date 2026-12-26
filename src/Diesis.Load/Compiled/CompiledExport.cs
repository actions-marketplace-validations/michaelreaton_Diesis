// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Numerics;

namespace Diesis.Load.Compiled;

/// <summary>
/// Writes constants of compiled modules, with all they rest on, as the export that Lean's own
/// <c>leanexport</c> writes for the same names in the same order, byte for byte.
/// </summary>
/// <remarks>
/// What the kernel is given is this text, read by <see cref="ExportReader"/> as any other export. So
/// there is one way into the kernel, and this one can be compared with Lean's. The order of the
/// lines is therefore Lean's as well: a constant after the constants in its type and then those in
/// its value, each term after its parts, and everything where it is first needed.
/// </remarks>
internal sealed class CompiledExport
{
    private static readonly string[] BinderKinds = ["default", "implicit", "strictImplicit", "instImplicit"];
    private static readonly string[] QuotientKinds = ["type", "ctor", "lift", "ind"];

    private readonly CompiledLibrary _library;
    private readonly CompiledNames _names;
    private readonly UsedConstants _uses;
    private readonly ExportText _text;
    private readonly Func<int, bool>? _known;

    // Lean 4.38 writes version 3.2.0 of the format.
    private readonly bool _newer;

    // What was written, by the number of a name. The visited constants are those begun.
    private readonly List<int> _nameLines = [0];
    private int _nextName = 1;
    private readonly List<bool> _begun = [];

    // Levels, lists of levels and terms that are alike have one number here, whether or not they
    // were written yet. Lean takes two terms for the same when they differ in the names or the
    // kinds of bound variables alone, and writes those of the first.
    private readonly ObjectNumbers _levelOf = new(), _termOf = new();
    private readonly Dictionary<(int Kind, int First, int Second), int> _levels = [];
    private readonly List<(int Kind, int First, int Second)> _levelNodes = [];
    private readonly List<int> _levelLines = [];
    private int _nextLevel = 1;
    private readonly Dictionary<(int Before, int Level), int> _levelLists = [];
    private readonly Dictionary<(int Kind, int First, int Second, int Third), int> _terms = [];
    private readonly Dictionary<BigInteger, int> _naturals = [];
    private readonly Dictionary<string, int> _strings = [];
    private readonly Dictionary<string, int> _byteArrays = [];
    private readonly List<int> _termLines = [];
    private int _nextTerm;

    // The recursors of each module by the inductive types they are for.
    private readonly Dictionary<CompiledModule, Dictionary<int, List<int>>> _recursors = [];

    private CompiledExport(CompiledLibrary library, Stream output, Func<int, bool>? known)
    {
        _library = library;
        _names = library.Names;
        _uses = new UsedConstants(library.Names);
        _text = new ExportText(output);
        _known = known;
        _newer = library.Modules[0].Format >= 5;
    }

    /// <summary>How many declarations were written. An inductive family is one, and so is each quotient constant.</summary>
    public int Declarations { get; private set; }

    /// <summary>The modules from which something was taken.</summary>
    public HashSet<CompiledModule> Sources { get; } = [];

    /// <summary>Writes the constants with the given names and all they rest on.</summary>
    /// <param name="known">
    /// Constants the reader of the export has already, by the number of their names. They are not
    /// written, and neither is what they rest on. Null when it has none.
    /// </param>
    public static CompiledExport Write(CompiledLibrary library, IEnumerable<int> constants, Stream output, Func<int, bool>? known = null)
    {
        var export = new CompiledExport(library, output, known);
        export.WriteHeader();
        foreach (int constant in constants) export.WriteWithDependencies(constant);
        export._text.Flush();
        return export;
    }

    private void WriteHeader()
    {
        string format = _newer ? "3.2.0" : "3.1.0";
        _text.Add("{\"meta\":{\"exporter\":{\"name\":\"lean4export\",\"version\":"u8).AddString(format)
            .Add("},\"format\":{\"version\":"u8).AddString(format)
            .Add("},\"lean\":{\"githash\":"u8).AddString(_library.LeanGitHash)
            .Add(",\"version\":"u8).AddString(_library.LeanVersion).Add("}}}\n"u8);
    }

    // Each constant asks for others until it can be written. They are as deep as the longest
    // chain of dependencies, so they wait here and not on the thread's stack.
    private void WriteWithDependencies(int constant)
    {
        var waiting = new Stack<IEnumerator<int>>();
        Begin(constant);
        while (waiting.TryPeek(out IEnumerator<int>? top))
        {
            if (top.MoveNext()) Begin(top.Current);
            else waiting.Pop();
        }

        void Begin(int name)
        {
            if (IsBegun(name) || _known?.Invoke(name) == true) return;
            CompiledConstant found = Find(name, out CompiledModule module);
            if (found.Safety == CompiledSafety.Unsafe || (_newer && found.Safety == CompiledSafety.Partial)) return;
            _begun[name] = true;
            waiting.Push(Steps(name, found, module).GetEnumerator());
        }
    }

    private bool IsBegun(int name)
    {
        while (_begun.Count <= name) _begun.Add(false);
        return _begun[name];
    }

    private CompiledConstant Find(int name, out CompiledModule module)
    {
        if (!_library.TryFind(name, out module, out int number))
            throw new CompiledFileException(_library.Modules[0].Path, $"{_names.Joined(name, '.')} is used, and no imported module holds it");
        Sources.Add(module);
        return module.Constant(number, _names, out _);
    }

    private bool Exists(int name) => _library.TryFind(name, out _, out _);

    // Asks for the constants that have to come first and then writes the constant.
    private IEnumerable<int> Steps(int name, CompiledConstant constant, CompiledModule module)
    {
        switch (constant.Kind)
        {
            case CompiledKind.Constructor:
                yield return _names.Of(constant.Field(1));
                break;
            case CompiledKind.Recursor:
                foreach (CompiledValue type in constant.All) yield return _names.Of(type);
                break;
            case CompiledKind.Quotient:
                yield return _names.Of("Eq");
                foreach (int quotient in new[] { _names.Of("Quot"), _names.Of("Quot", "mk"), _names.Of("Quot", "lift"), _names.Of("Quot", "ind") })
                {
                    CompiledConstant found = Find(quotient, out _);
                    if (found.Kind != CompiledKind.Quotient) throw module.Damaged("its quotient constants are no longer Lean's");
                    IsBegun(quotient);
                    _begun[quotient] = true;
                    WriteQuotient(found);
                }
                break;
            case CompiledKind.Inductive:
                foreach (int first in WriteFamily(name, constant, module)) yield return first;
                break;
            default:
                foreach (int used in _uses.In(constant.Type)) yield return used;
                if (constant.Kind != CompiledKind.Axiom)
                    foreach (int used in _uses.In(constant.Value)) yield return used;
                WritePlain(constant);
                break;
        }
    }

    // Every part of the line is written, and has its number, before the line is begun.
    private void WritePlain(CompiledConstant constant)
    {
        (int name, List<int> parameters, int type) = Common(constant);
        if (constant.Kind == CompiledKind.Axiom)
        {
            _text.Add("{\"axiom\":{\"isUnsafe\":"u8).Add(constant.Flag(0));
            WriteParametersAndName(parameters, name);
            _text.Add(",\"type\":"u8).Add(type).Add("}}\n"u8);
            Declarations++;
            return;
        }
        int value = TermLine(constant.Value);
        List<int> all = NameLines(constant.All);
        switch (constant.Kind)
        {
            case CompiledKind.Definition:
                _text.Add("{\"def\":{\"all\":"u8).Add(all).Add(",\"hints\":"u8);
                WriteHint(constant);
                WriteParametersAndName(parameters, name);
                _text.Add(",\"safety\":"u8).AddString(constant.Safety switch
                {
                    CompiledSafety.Unsafe => "unsafe",
                    CompiledSafety.Partial => "partial",
                    _ => "safe",
                });
                break;
            case CompiledKind.Theorem:
                _text.Add("{\"thm\":{\"all\":"u8).Add(all);
                WriteParametersAndName(parameters, name);
                break;
            default:
                _text.Add("{\"opaque\":{\"all\":"u8).Add(all).Add(",\"isUnsafe\":"u8).Add(constant.Flag(0));
                WriteParametersAndName(parameters, name);
                break;
        }
        _text.Add(",\"type\":"u8).Add(type).Add(",\"value\":"u8).Add(value).Add("}}\n"u8);
        Declarations++;
    }

    private void WriteHint(CompiledConstant definition)
    {
        CompiledValue hint = definition.Hint;
        if (hint.IsNumber)
        {
            if (hint.Tag > 1) throw definition.Type.Place.File.Damaged($"{_names.Joined(_names.Of(definition.Name), '.')} has no known reduction hint");
            _text.Add(hint.Tag == 0 ? "\"opaque\""u8 : "\"abbrev\""u8);
            return;
        }
        hint.Expect("reduction hint", 2, 0, 4);
        _text.Add("{\"regular\":"u8).Add((uint)hint.Data()).Add("}"u8);
    }

    private void WriteQuotient(CompiledConstant constant)
    {
        (int name, List<int> parameters, int type) = Common(constant);
        int kind = constant.DataByte(0);
        if (kind >= QuotientKinds.Length) throw constant.Type.Place.File.Damaged("a quotient constant is of no known kind");
        _text.Add("{\"quot\":{\"kind\":"u8).AddString(QuotientKinds[kind]);
        WriteParametersAndName(parameters, name);
        _text.Add(",\"type\":"u8).Add(type).Add("}}\n"u8);
        Declarations++;
    }

    // An inductive family with its constructors and recursors is one line.
    private IEnumerable<int> WriteFamily(int name, CompiledConstant constant, CompiledModule module)
    {
        var types = new List<CompiledConstant>();
        var constructors = new List<CompiledConstant>();
        foreach (CompiledValue member in constant.All)
        {
            int memberName = _names.Of(member);
            CompiledConstant type = Expect(memberName, CompiledKind.Inductive);
            types.Add(type);
            foreach (CompiledValue constructor in type.Field(4).List())
                constructors.Add(Expect(_names.Of(constructor), CompiledKind.Constructor));
            IsBegun(memberName);
            _begun[memberName] = true;
            foreach (int used in _uses.In(type.Type)) yield return used;
        }
        foreach (CompiledConstant constructor in constructors)
        {
            Mark(constructor);
            foreach (int used in _uses.In(constructor.Type)) yield return used;
        }

        // Lean orders them by the hash of the name.
        var byHash = new List<(ulong Hash, int Name, CompiledConstant Recursor)>();
        foreach (int number in RecursorsFor(name, module))
        {
            CompiledConstant recursor = module.Constant(number, _names, out int own);
            if (recursor.Safety != CompiledSafety.Safe) throw module.Damaged($"a recursor of {_names.Joined(name, '.')} is unsafe");
            byHash.Add((_names.HashOf(own), own, recursor));
        }
        byHash.Sort((x, y) => (x.Hash, x.Name).CompareTo((y.Hash, y.Name)));
        List<CompiledConstant> recursors = byHash.ConvertAll(one => one.Recursor);
        foreach (CompiledConstant recursor in recursors)
        {
            Mark(recursor);
            foreach (int used in _uses.In(recursor.Type)) yield return used;
        }
        foreach (CompiledConstant recursor in recursors)
            foreach (CompiledValue rule in RulesOf(recursor))
                foreach (int used in _uses.In(rule.Pointer(2))) yield return used;

        // The terms are written first, in Lean's order, and the line about the family last.
        var line = new MemoryStream();
        var text = new ExportText(line);
        var typeLines = new List<Action>();
        foreach (CompiledConstant type in types)
        {
            (int own, List<int> parameters, int statement) = Common(type);
            List<int> all = NameLines(type.All), its = NameLines(type.Field(4).List());
            typeLines.Add(() => WriteType(text, type, own, parameters, statement, all, its));
        }
        var constructorLines = new List<Action>();
        foreach (CompiledConstant constructor in constructors)
        {
            (int own, List<int> parameters, int statement) = Common(constructor);
            int of = NameLine(_names.Of(constructor.Field(1)));
            constructorLines.Add(() =>
            {
                text.Add("{\"cidx\":"u8).Add(constructor.Count(2)).Add(",\"induct\":"u8).Add(of).Add(",\"isUnsafe\":"u8).Add(constructor.Flag(0));
                text.Add(",\"levelParams\":"u8).Add(parameters).Add(",\"name\":"u8).Add(own);
                text.Add(",\"numFields\":"u8).Add(constructor.Count(4)).Add(",\"numParams\":"u8).Add(constructor.Count(3));
                text.Add(",\"type\":"u8).Add(statement).Add("}"u8);
            });
        }
        var recursorLines = new List<Action>();
        foreach (CompiledConstant recursor in recursors)
        {
            (int own, List<int> parameters, int statement) = Common(recursor);
            List<int> all = NameLines(recursor.All);
            var rules = new List<(int Constructor, uint Fields, int Right)>();
            foreach (CompiledValue rule in RulesOf(recursor))
                rules.Add((NameLine(_names.Of(rule.Pointer(0))), rule.Pointer(1).Small("number of fields"), TermLine(rule.Pointer(2))));
            recursorLines.Add(() => WriteRecursor(text, recursor, own, parameters, statement, all, rules));
        }
        text.Add("{\"inductive\":{\"ctors\":["u8);
        Join(constructorLines);
        text.Add("],\"recs\":["u8);
        Join(recursorLines);
        text.Add("],\"types\":["u8);
        Join(typeLines);
        text.Add("]}}\n"u8);
        text.Flush();
        _text.Add(line.GetBuffer().AsSpan(0, (int)line.Length));
        Declarations++;

        CompiledConstant Expect(int member, CompiledKind kind)
        {
            CompiledConstant found = Find(member, out _);
            return found.Kind == kind && found.Safety == CompiledSafety.Safe
                ? found
                : throw module.Damaged($"{_names.Joined(member, '.')} is no part that the family of {_names.Joined(name, '.')} can have");
        }

        void Mark(CompiledConstant member)
        {
            int own = _names.Of(member.Name);
            IsBegun(own);
            _begun[own] = true;
        }

        void Join(List<Action> parts)
        {
            for (int i = 0; i < parts.Count; i++)
            {
                if (i > 0) text.Add(","u8);
                parts[i]();
            }
        }
    }

    private void WriteType(ExportText text, CompiledConstant type, int name, List<int> parameters, int statement, List<int> all, List<int> constructors)
    {
        text.Add("{\"all\":"u8).Add(all).Add(",\"ctors\":"u8).Add(constructors);
        if (_newer)
        {
            text.Add(",\"hasEta\":"u8).Add(type.Flag(5)).Add(",\"hasLargeElim\":"u8).Add(type.Flag(6));
            text.Add(",\"hasProjections\":"u8).Add(type.Flag(4)).Add(",\"isImpredicative\":"u8).Add(type.Flag(2));
            text.Add(",\"isK\":"u8).Add(type.Flag(3)).Add(",\"isRec\":"u8).Add(type.Flag(0));
        }
        else
        {
            text.Add(",\"isRec\":"u8).Add(type.Flag(0)).Add(",\"isReflexive\":"u8).Add(type.Flag(2));
        }
        text.Add(",\"isUnsafe\":"u8).Add(type.Flag(1)).Add(",\"levelParams\":"u8).Add(parameters).Add(",\"name\":"u8).Add(name);
        text.Add(",\"numIndices\":"u8).Add(type.Count(2)).Add(",\"numNested\":"u8).Add(type.Count(5));
        text.Add(",\"numParams\":"u8).Add(type.Count(1)).Add(",\"type\":"u8).Add(statement).Add("}"u8);
    }

    private static void WriteRecursor(
        ExportText text, CompiledConstant recursor, int name, List<int> parameters, int statement, List<int> all, List<(int Constructor, uint Fields, int Right)> rules)
    {
        text.Add("{\"all\":"u8).Add(all).Add(",\"isUnsafe\":"u8).Add(recursor.Flag(1)).Add(",\"k\":"u8).Add(recursor.Flag(0));
        text.Add(",\"levelParams\":"u8).Add(parameters).Add(",\"name\":"u8).Add(name);
        text.Add(",\"numIndices\":"u8).Add(recursor.Count(3)).Add(",\"numMinors\":"u8).Add(recursor.Count(5));
        text.Add(",\"numMotives\":"u8).Add(recursor.Count(4)).Add(",\"numParams\":"u8).Add(recursor.Count(2)).Add(",\"rules\":["u8);
        for (int i = 0; i < rules.Count; i++)
        {
            if (i > 0) text.Add(","u8);
            text.Add("{\"ctor\":"u8).Add(rules[i].Constructor).Add(",\"nfields\":"u8).Add(rules[i].Fields).Add(",\"rhs\":"u8).Add(rules[i].Right).Add("}"u8);
        }
        text.Add("],\"type\":"u8).Add(statement).Add("}"u8);
    }

    private static List<CompiledValue> RulesOf(CompiledConstant recursor)
    {
        List<CompiledValue> rules = recursor.Field(6).List();
        foreach (CompiledValue rule in rules) rule.Expect("rule of a recursor", 0, 3, 0);
        return rules;
    }

    // Lean makes the recursors with the family, so they are in its module.
    private List<int> RecursorsFor(int name, CompiledModule module)
    {
        if (!_recursors.TryGetValue(module, out Dictionary<int, List<int>>? byType))
        {
            _recursors[module] = byType = [];
            for (int i = 0; i < module.ConstantCount; i++)
            {
                CompiledValue value = module.Constant(i);
                if (value.Tag != (int)CompiledKind.Recursor) continue;
                foreach (CompiledValue type in new CompiledConstant(value).All)
                {
                    int of = _names.Of(type);
                    if (!byType.TryGetValue(of, out List<int>? its)) byType[of] = its = [];
                    if (!its.Contains(i)) its.Add(i);
                }
            }
        }
        return byType.GetValueOrDefault(name, []);
    }

    private (int Name, List<int> Parameters, int Type) Common(CompiledConstant constant)
    {
        int name = NameLine(_names.Of(constant.Name));
        List<CompiledValue> parameters = constant.LevelParameters;
        List<int> lines = NameLines(parameters);
        foreach (CompiledValue parameter in parameters) LevelLine(Level((CompiledLevel.Parameter, _names.Of(parameter), 0)));
        return (name, lines, TermLine(constant.Type));
    }

    private void WriteParametersAndName(List<int> parameters, int name)
        => _text.Add(",\"levelParams\":"u8).Add(parameters).Add(",\"name\":"u8).Add(name);

    // ---- names

    private List<int> NameLines(List<CompiledValue> names)
    {
        var lines = new List<int>(names.Count);
        foreach (CompiledValue name in names) lines.Add(NameLine(_names.Of(name)));
        return lines;
    }

    private int NameLine(int name)
    {
        while (_nameLines.Count < _names.Count) _nameLines.Add(-1);
        if (_nameLines[name] >= 0) return _nameLines[name];
        var waiting = new Stack<int>();
        for (int part = name; _nameLines[part] < 0; part = _names.Parts(part).Prefix) waiting.Push(part);
        while (waiting.TryPop(out int part))
        {
            (int prefix, string? text, ulong number) = _names.Parts(part);
            _text.Add("{\"in\":"u8).Add(_nextName);
            if (text is not null) _text.Add(",\"str\":{\"pre\":"u8).Add(_nameLines[prefix]).Add(",\"str\":"u8).AddString(text).Add("}}\n"u8);
            else _text.Add(",\"num\":{\"i\":"u8).Add(number).Add(",\"pre\":"u8).Add(_nameLines[prefix]).Add("}}\n"u8);
            _nameLines[part] = _nextName++;
        }
        return _nameLines[name];
    }

    // ---- universe levels

    private int Level((int Kind, int First, int Second) level)
    {
        if (_levels.TryGetValue(level, out int number)) return number;
        _levelLines.Add(level.Kind == CompiledLevel.Zero ? 0 : -1);
        _levelNodes.Add(level);
        return _levels[level] = _levelLines.Count - 1;
    }

    private int Level(CompiledValue level)
    {
        int number = KnownLevel(level);
        if (number >= 0) return number;
        var waiting = new Stack<CompiledValue>();
        waiting.Push(level);
        while (waiting.TryPeek(out CompiledValue top))
        {
            if (KnownLevel(top) >= 0)
            {
                waiting.Pop();
                continue;
            }
            int kind = CompiledLevel.KindOf(top), missing = 0;
            for (int i = CompiledLevel.Sublevels(kind) - 1; i >= 0; i--)
            {
                if (KnownLevel(top.Pointer(i)) >= 0) continue;
                waiting.Push(top.Pointer(i));
                missing++;
            }
            if (missing > 0) continue;
            waiting.Pop();
            ulong first = kind == CompiledLevel.Parameter ? _names.HashOf(_names.Of(top.Pointer(0))) : WordOf(top.Pointer(0));
            if (top.Data() != StoredHashes.OfLevel(kind, first, CompiledLevel.Sublevels(kind) == 2 ? WordOf(top.Pointer(1)) : 0)) throw NotAsWritten(top);
            _levelOf.Set(top, 1 + Level((kind,
                kind == CompiledLevel.Parameter ? _names.Of(top.Pointer(0)) : KnownLevel(top.Pointer(0)),
                kind is CompiledLevel.Max or CompiledLevel.IMax ? KnownLevel(top.Pointer(1)) : 0)));
        }
        return KnownLevel(level);
    }

    // Zero is no object. The others get their numbers from the parts up.
    private int KnownLevel(CompiledValue level)
        => level.IsNumber && CompiledLevel.KindOf(level) == CompiledLevel.Zero ? Level((CompiledLevel.Zero, 0, 0)) : _levelOf.Of(level) - 1;

    private static ulong WordOf(CompiledValue level) => level.IsNumber ? StoredHashes.OfLevel(CompiledLevel.Zero, 0, 0) : level.Data();

    private static CompiledFileException NotAsWritten(CompiledValue value)
        => value.Place.File.Damaged($"the term or level at byte {value.Place.At} has the hash of another one");

    private int LevelLine(int level)
    {
        if (_levelLines[level] >= 0) return _levelLines[level];
        var waiting = new Stack<int>();
        waiting.Push(level);
        while (waiting.TryPeek(out int top))
        {
            (int kind, int first, int second) = _levelNodes[top];
            if (_levelLines[top] < 0 && kind != CompiledLevel.Parameter)
            {
                if (_levelLines[first] < 0)
                {
                    waiting.Push(first);
                    continue;
                }
                if (kind != CompiledLevel.Successor && _levelLines[second] < 0)
                {
                    waiting.Push(second);
                    continue;
                }
            }
            waiting.Pop();
            if (_levelLines[top] >= 0) continue;
            int name = kind == CompiledLevel.Parameter ? NameLine(first) : 0;
            _text.Add("{\"il\":"u8).Add(_nextLevel);
            switch (kind)
            {
                case CompiledLevel.Successor: _text.Add(",\"succ\":"u8).Add(_levelLines[first]); break;
                case CompiledLevel.Parameter: _text.Add(",\"param\":"u8).Add(name); break;
                default:
                    _text.Add(kind == CompiledLevel.Max ? ",\"max\":["u8 : ",\"imax\":["u8).Add(_levelLines[first]).Add(","u8).Add(_levelLines[second]).Add("]"u8);
                    break;
            }
            _text.Add("}\n"u8);
            _levelLines[top] = _nextLevel++;
        }
        return _levelLines[level];
    }

    // ---- terms

    // The number that all terms like this one share.
    private int Term(CompiledValue term)
    {
        int number = _termOf.Of(term) - 1;
        if (number >= 0) return number;
        var waiting = new Stack<CompiledValue>();
        waiting.Push(term);
        while (waiting.TryPeek(out CompiledValue top))
        {
            if (_termOf.Of(top) != 0)
            {
                waiting.Pop();
                continue;
            }
            int kind = CompiledTerm.KindOf(top), missing = 0;
            (int first, int count) = CompiledTerm.Subterms(kind);
            for (int i = first; i < first + count; i++)
            {
                if (_termOf.Of(top.Pointer(i)) != 0) continue;
                waiting.Push(top.Pointer(i));
                missing++;
            }
            if (missing > 0) continue;
            waiting.Pop();
            RequireHash(top, kind);
            _termOf.Set(top, 1 + kind switch
            {
                CompiledTerm.Annotation => Sub(1),
                CompiledTerm.BoundVariable => Add((kind, unchecked((int)top.Pointer(0).Small("variable")), 0, 0)),
                CompiledTerm.Sort => Add((kind, Level(top.Pointer(0)), 0, 0)),
                CompiledTerm.Constant => Add((kind, _names.Of(top.Pointer(0)), LevelList(top.Pointer(1).List()), 0)),
                CompiledTerm.Application => Add((kind, Sub(0), Sub(1), 0)),
                CompiledTerm.Let => Add((kind, Sub(1), Sub(2), Sub(3))),
                CompiledTerm.Literal => Add(Literal(top.Pointer(0))),
                CompiledTerm.Projection => Add((kind, _names.Of(top.Pointer(0)), unchecked((int)top.Pointer(1).Small("field")), Sub(2))),
                _ => Add((kind, Sub(1), Sub(2), 0)),
            });

            int Sub(int pointer) => _termOf.Of(top.Pointer(pointer)) - 1;
        }
        return _termOf.Of(term) - 1;
    }

    // The parts were looked at before, so their own words are right.
    private void RequireHash(CompiledValue term, int kind)
    {
        int format = term.Place.File.Format;
        ulong expected;
        switch (kind)
        {
            case CompiledTerm.BoundVariable: expected = StoredHashes.OfVariable(term.Pointer(0).Small("variable")); break;
            case CompiledTerm.Sort: expected = StoredHashes.OfSort(WordOf(term.Pointer(0))); break;
            case CompiledTerm.Constant:
                ulong levels = StoredHashes.NoLevels;
                bool hasParameters = false;
                foreach (CompiledValue level in term.Pointer(1).List())
                {
                    levels = StoredHashes.WithLevel(levels, WordOf(level));
                    hasParameters |= StoredHashes.HasParameters(WordOf(level));
                }
                expected = StoredHashes.OfConstant(_names.HashOf(_names.Of(term.Pointer(0))), levels, hasParameters);
                break;
            case CompiledTerm.Application: expected = StoredHashes.OfApplication(format, Part(0), Part(1)); break;
            case CompiledTerm.Lambda or CompiledTerm.ForAll: expected = StoredHashes.OfBinder(format, kind == CompiledTerm.Lambda, Part(1), Part(2)); break;
            case CompiledTerm.Let: expected = StoredHashes.OfLet(format, term.Flag(CompiledTerm.BinderKindByte), Part(1), Part(2), Part(3)); break;
            case CompiledTerm.Annotation: expected = StoredHashes.OfAnnotation(format, Part(1)); break;
            case CompiledTerm.Projection: expected = StoredHashes.OfProjection(format, _names.HashOf(_names.Of(term.Pointer(0))), term.Pointer(1).Small("field"), Part(2)); break;
            default: expected = StoredHashes.OfLiteral(HashOfLiteral(term.Pointer(0), format)); break;
        }
        if (term.Data() != expected) throw NotAsWritten(term);

        ulong Part(int pointer) => term.Pointer(pointer).Data();
    }

    private static ulong HashOfLiteral(CompiledValue literal, int format)
    {
        literal.Expect("literal", 1, 0);
        CompiledValue value = literal.Pointer(0);
        if (literal.Tag == 1) return LeanHash.OfBytes(value.Utf8(out _));
        if (literal.Tag == 2) return LeanHash.OfBytes(value.ByteArray());
        System.Numerics.BigInteger number = value.Natural();
        // Up to Lean 4.36 a big number has the hash of its lowest word, and since then all its words count.
        ulong hash = (ulong)(number & ulong.MaxValue);
        if (format >= 4)
            while ((number >>= 64) > 0) hash = LeanHash.Mix(hash, (ulong)(number & ulong.MaxValue));
        return hash;
    }

    private int Add((int, int, int, int) term)
    {
        if (_terms.TryGetValue(term, out int number)) return number;
        _termLines.Add(-1);
        return _terms[term] = _termLines.Count - 1;
    }

    private int LevelList(List<CompiledValue> levels)
    {
        int list = 0;
        foreach (CompiledValue level in levels)
        {
            int number = Level(level);
            if (!_levelLists.TryGetValue((list, number), out int next)) _levelLists[(list, number)] = next = _levelLists.Count + 1;
            list = next;
        }
        return list;
    }

    // Terms that differ in the value of a literal alone must not share a number.
    private (int, int, int, int) Literal(CompiledValue literal)
    {
        literal.Expect("literal", 1, 0);
        CompiledValue value = literal.Pointer(0);
        switch (literal.Tag)
        {
            case 0:
                return (CompiledTerm.Literal, 0, NumberOf(_naturals, value.Natural()), 0);
            case 1:
                value.Utf8(out string text);
                return (CompiledTerm.Literal, 1, NumberOf(_strings, text), 0);
            case 2 when _newer:
                return (CompiledTerm.Literal, 2, NumberOf(_byteArrays, Convert.ToHexStringLower(value.ByteArray())), 0);
            default:
                throw literal.Place.File.Damaged($"the object at byte {literal.Place.At} is no literal");
        }

        static int NumberOf<T>(Dictionary<T, int> numbers, T value) where T : notnull
        {
            if (!numbers.TryGetValue(value, out int number)) numbers[value] = number = numbers.Count;
            return number;
        }
    }

    // The line of a term, which is written now with all its parts unless one like it was before.
    private int TermLine(CompiledValue term)
    {
        int whole = Term(term);
        if (_termLines[whole] >= 0) return _termLines[whole];
        var waiting = new Stack<(CompiledValue Term, int Step)>();
        waiting.Push((term, 0));
        while (waiting.TryPop(out (CompiledValue Term, int Step) top))
        {
            CompiledValue at = CompiledTerm.Bare(top.Term, out int kind);
            int number = Term(at);
            if (_termLines[number] >= 0) continue;
            if (top.Step == 0 && kind is CompiledTerm.Lambda or CompiledTerm.ForAll or CompiledTerm.Let or CompiledTerm.Projection)
                NameLine(_names.Of(at.Pointer(0)));
            (int first, int count) = CompiledTerm.Subterms(kind);
            if (top.Step < count)
            {
                waiting.Push((at, top.Step + 1));
                waiting.Push((at.Pointer(first + top.Step), 0));
                continue;
            }
            WriteTerm(at, kind, number);
        }
        return _termLines[whole];
    }

    private void WriteTerm(CompiledValue term, int kind, int number)
    {
        switch (kind)
        {
            case CompiledTerm.BoundVariable:
                _text.Add("{\"bvar\":"u8).Add(term.Pointer(0).Small("variable")).Add(",\"ie\":"u8).Add(_nextTerm);
                break;
            case CompiledTerm.Sort:
                int level = LevelLine(Level(term.Pointer(0)));
                _text.Add("{\"ie\":"u8).Add(_nextTerm).Add(",\"sort\":"u8).Add(level);
                break;
            case CompiledTerm.Constant:
                int name = NameLine(_names.Of(term.Pointer(0)));
                var levels = new List<int>();
                foreach (CompiledValue value in term.Pointer(1).List()) levels.Add(LevelLine(Level(value)));
                _text.Add("{\"const\":{\"name\":"u8).Add(name).Add(",\"us\":"u8).Add(levels).Add("},\"ie\":"u8).Add(_nextTerm);
                break;
            case CompiledTerm.Application:
                _text.Add("{\"app\":{\"arg\":"u8).Add(Line(1)).Add(",\"fn\":"u8).Add(Line(0)).Add("},\"ie\":"u8).Add(_nextTerm);
                break;
            case CompiledTerm.Lambda:
                _text.Add("{\"ie\":"u8).Add(_nextTerm).Add(",\"lam\":"u8);
                Binder();
                break;
            case CompiledTerm.ForAll:
                _text.Add("{\"forallE\":"u8);
                Binder();
                _text.Add(",\"ie\":"u8).Add(_nextTerm);
                break;
            case CompiledTerm.Let:
                // The flag for a let whose body does not depend on the value says nothing to the kernel; Lean writes false.
                _text.Add("{\"ie\":"u8).Add(_nextTerm).Add(",\"letE\":{\"body\":"u8).Add(Line(3)).Add(",\"name\":"u8).Add(OwnName());
                _text.Add(",\"nondep\":false,\"type\":"u8).Add(Line(1)).Add(",\"value\":"u8).Add(Line(2)).Add("}"u8);
                break;
            case CompiledTerm.Projection:
                _text.Add("{\"ie\":"u8).Add(_nextTerm).Add(",\"proj\":{\"idx\":"u8).Add(term.Pointer(1).Small("field"));
                _text.Add(",\"struct\":"u8).Add(Line(2)).Add(",\"typeName\":"u8).Add(OwnName()).Add("}"u8);
                break;
            default:
                WriteLiteral(term.Pointer(0));
                break;
        }
        _text.Add("}\n"u8);
        _termLines[number] = _nextTerm++;

        int Line(int pointer) => _termLines[Term(term.Pointer(pointer))];

        int OwnName() => NameLine(_names.Of(term.Pointer(0)));

        void Binder()
        {
            int binder = term.DataByte(CompiledTerm.BinderKindByte);
            if (binder >= BinderKinds.Length) throw term.Place.File.Damaged($"the term at byte {term.Place.At} binds its variable in no known way");
            _text.Add("{\"binderInfo\":"u8).AddString(BinderKinds[binder]).Add(",\"body\":"u8).Add(Line(2));
            _text.Add(",\"name\":"u8).Add(OwnName()).Add(",\"type\":"u8).Add(Line(1)).Add("}"u8);
        }
    }

    // A literal stands for a term made of a few constants. Lean writes these before it.
    private void WriteLiteral(CompiledValue literal)
    {
        foreach (int needed in Needed(literal.Tag))
            if (Exists(needed)) WriteWithDependencies(needed);
        CompiledValue value = literal.Pointer(0);
        _text.Add("{"u8);
        switch (literal.Tag)
        {
            case 0:
                _text.Add("\"ie\":"u8).Add(_nextTerm).Add(",\"natVal\":"u8).AddString(value.Natural().ToString(System.Globalization.CultureInfo.InvariantCulture));
                break;
            case 1:
                value.Utf8(out string text);
                _text.Add("\"ie\":"u8).Add(_nextTerm).Add(",\"strVal\":"u8).AddString(text);
                break;
            default:
                _text.Add("\"byteArrayVal\":"u8).AddString(Convert.ToHexStringLower(value.ByteArray())).Add(",\"ie\":"u8).Add(_nextTerm);
                break;
        }
    }

    private IEnumerable<int> Needed(int literal)
    {
        if (literal == 0) return [_names.Of("Nat")];
        int[] forBytes = _newer ? [_names.Of("ByteArray"), _names.Of("UInt8", "ofNat")] : [];
        if (literal == 2) return forBytes;
        int[] forText = [_names.Of("Char", "ofNat"), _names.Of("String", "ofList")];
        return _newer ? forText.Append(_names.Of("String")).Concat(forBytes) : forText;
    }
}

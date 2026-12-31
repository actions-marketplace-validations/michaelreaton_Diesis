// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <remarks>
/// <para>
/// An instruction that fails in a <c>try</c> goes on in the first block that catches its exception, with the variables, fields and arrays as they were before this instruction. Which types a
/// <c>catch</c> covers is read from the class tree of .NET.
/// </para>
/// <para>
/// A <c>finally</c> is copied: once for each place to which a way out of its block leads, and once for an exception, which goes on from the end of the copy.
/// </para>
/// </remarks>
internal sealed partial class MethodTranslator
{
    /// <summary>A part of the code, and where an exception from it goes on.</summary>
    /// <param name="First">Where the part begins.</param>
    /// <param name="End">Where the code after it begins.</param>
    /// <param name="Handler">Where the exception goes on.</param>
    /// <param name="Type">The type that is caught. Null for a <c>finally</c>, which every exception runs through.</param>
    private sealed record Handled(int First, int End, int Handler, (CodeAssembly Assembly, TypeDefinitionHandle Type)? Type);

    /// <summary>In the order of the file, in which the runtime asks them: from inside to outside.</summary>
    private readonly List<Handled> _handled = [];

    /// <summary>For each instruction of a copy, where the one is that it was made from.</summary>
    private readonly Dictionary<int, int> _copiedFrom = [];

    /// <summary>The instruction that is followed, and what everything was before it. Null in a method that catches nothing.</summary>
    private (CilInstruction Instruction, CodeState State)? _before;

    /// <summary>The exceptions that are caught, by the names of their types. Which of two with one type it is, nothing in a model can ask.</summary>
    private readonly Dictionary<string, ModelValue> _caught = [];

    /// <summary>A method with more copies than that is no calculation.</summary>
    private const int MostInstructions = 20_000;

    private int OriginOf(int offset) => _copiedFrom.GetValueOrDefault(offset, offset);

    // ---- the blocks of the code -----------------------------------------------------------

    /// <summary>
    /// Reads which parts of the code are in a <c>try</c>. A <c>finally</c> that gives an enumerator of a list back does nothing, so an exception goes on as if it were not there, and so does the
    /// way that leaves the block.
    /// </summary>
    private void ReadRegions(MethodBodyBlock body, List<CilInstruction> code)
    {
        if (body.ExceptionRegions.Length == 0) return;
        int count = code.Count, end = code[^1].Next;
        HashSet<int> starts = [.. code.Select(static i => i.Offset), end];
        var last = new List<ExceptionRegion>();
        foreach (ExceptionRegion region in body.ExceptionRegions)
        {
            CilInstruction handler = code.Find(i => i.Offset == region.HandlerOffset);
            int tryEnd = region.TryOffset + region.TryLength, handlerEnd = region.HandlerOffset + region.HandlerLength;
            int local = region.Kind == ExceptionRegionKind.Finally ? EnumeratorIn(code.Where(i => i.Offset >= region.HandlerOffset && i.Offset < handlerEnd)) : -1;
            if (local >= 0)
            {
                _regions.Add((region.TryOffset, tryEnd, local));
                continue;
            }
            if (region.TryLength <= 0 || region.HandlerLength <= 0 || !starts.IsSupersetOf([region.TryOffset, tryEnd, region.HandlerOffset, handlerEnd])) throw Refuse("a damaged try block", handler);
            switch (region.Kind)
            {
                case ExceptionRegionKind.Catch:
                    _handled.Add(new Handled(region.TryOffset, tryEnd, region.HandlerOffset, CaughtType(region.CatchType, handler)));
                    break;
                case ExceptionRegionKind.Filter:
                    throw Refuse("a catch block with a condition", handler);
                case ExceptionRegionKind.Finally:
                    if (body.ExceptionRegions.Any(r => r.TryOffset >= region.HandlerOffset && r.TryOffset < handlerEnd)) throw Refuse("a try block in a finally block", handler);
                    last.Add(region);
                    _handled.Add(new Handled(region.TryOffset, tryEnd, Copy(region, static i => i with { Operation = ILOpCode.Throw, Operand = 0 }), null));
                    break;
                default:
                    throw Refuse("a try block", handler);
            }
        }

        // A way out of a block goes through every finally between it and its aim, the inner one first.
        var made = new Dictionary<(ExceptionRegion, int), int>();
        for (int i = 0; i < count; i++)
        {
            CilInstruction leave = code[i];
            if (leave.Operation is not (ILOpCode.Leave or ILOpCode.Leave_s)) continue;
            int aim = PastNothing((int)leave.Operand);
            ExceptionRegion[] left = [.. last.Where(r => IsIn(leave.Offset, r) && !IsIn((int)leave.Operand, r))];
            if (left.Length == 0) continue;
            foreach (ExceptionRegion region in left.Reverse())
            {
                if (!made.TryGetValue((region, aim), out int copy))
                {
                    int then = aim;
                    made.Add((region, aim), copy = Copy(region, i => i with { Operation = ILOpCode.Leave, Operand = then }));
                }
                aim = copy;
            }
            code[i] = leave with { Operand = aim };
        }

        // Without optimization a way out first leads to a jump to where it goes on.
        int PastNothing(int target)
        {
            for (int most = count; most > 0 && code.FindIndex(i => i.Offset == target) is >= 0 and var at && code[at].Operation is ILOpCode.Nop or ILOpCode.Br or ILOpCode.Br_s; most--)
                target = code[at].Operation == ILOpCode.Nop ? code[at].Next : (int)code[at].Operand;
            return target;
        }

        static bool IsIn(int offset, ExceptionRegion region) => offset >= region.TryOffset && offset < region.TryOffset + region.TryLength;

        // The copy stands behind all other code.
        int Copy(ExceptionRegion region, Func<CilInstruction, CilInstruction> atEnd)
        {
            int from = region.HandlerOffset, to = from + region.HandlerLength, by = code[^1].Next - from;
            foreach (CilInstruction instruction in code.Take(count).Where(i => i.Offset >= from && i.Offset < to).ToArray())
            {
                CilInstruction copy = instruction with { Offset = instruction.Offset + by, Next = instruction.Next + by, Targets = [.. instruction.Targets.Select(Moved)] };
                if (instruction.IsBranch) copy = copy with { Operand = Moved((int)instruction.Operand) };
                if (instruction.Operation == ILOpCode.Endfinally) copy = atEnd(copy);
                _copiedFrom.Add(copy.Offset, instruction.Offset);
                code.Add(copy);
            }
            if (code.Count > MostInstructions) throw Refuse("a try block with so many ways out of it");
            return from + by;

            int Moved(int target) => target >= from && target < to ? target + by : throw Refuse("a jump out of a finally block", code.Find(i => i.Offset == from));
        }
    }

    private (CodeAssembly, TypeDefinitionHandle) CaughtType(EntityHandle type, CilInstruction handler)
    {
        if (type.Kind is not (HandleKind.TypeDefinition or HandleKind.TypeReference)) throw Refuse("a catch block for a generic type", handler);
        try
        {
            return _assembly.Resolve(type);
        }
        catch (NotModeledException problem)
        {
            throw Refuse(problem.Construct, handler);
        }
    }

    /// <summary>The first instructions of all blocks to which an exception can lead from an instruction.</summary>
    private int[] HandlersOf(int offset) => [.. HandledAt(offset).Select(static h => h.Handler)];

    private IEnumerable<Handled> HandledAt(int offset) => OriginOf(offset) is var origin ? _handled.Where(h => origin >= h.First && origin < h.End) : [];

    // ---- which block catches what ---------------------------------------------------------

    /// <summary>Where an exception of an instruction goes on, or null when it ends the method.</summary>
    private int? HandlerOf(string exception, CilInstruction instruction, (CodeAssembly Assembly, TypeDefinitionHandle Type)? knownType = null)
    {
        foreach (Handled handled in HandledAt(instruction.Offset))
            if (handled.Type is not { } caught || IsOrDerivesFrom(exception, caught, instruction, knownType)) return handled.Handler;
        return null;
    }

    private bool IsOrDerivesFrom(string exception, (CodeAssembly Assembly, TypeDefinitionHandle Type) wanted, CilInstruction instruction, (CodeAssembly Assembly, TypeDefinitionHandle Type)? knownType = null)
    {
        CodeAssembly from;
        TypeDefinitionHandle type;
        if (knownType is { } known)
        {
            (from, type) = known;
        }
        else if (_exceptionTypes.TryGetValue(exception, out (CodeAssembly Assembly, TypeDefinitionHandle Type) seen))
        {
            (from, type) = seen;
        }
        else
        {
            from = _assembly.Library.Load("System.Private.CoreLib");
            if (!from.TryFindType(exception, out type)) throw Refuse("an exception of a type that is not known in a try block", instruction);
        }
        while (true)
        {
            if ((from, type) == wanted) return true;
            EntityHandle below = from.Metadata.GetTypeDefinition(type).BaseType;
            if (below.IsNil) return false;
            (from, type) = from.Resolve(below);
        }
    }

    /// <summary>An exception at the instruction that is followed: the way goes on where it is caught, or ends the method.</summary>
    /// <param name="exception">The full name of its type.</param>
    /// <param name="place">Where this way goes on. The steps above it have to be written.</param>
    /// <param name="knownType">The resolved type of the exception when it may come from outside the core library.</param>
    private void Raise(string exception, StepPlace place, (CodeAssembly Assembly, TypeDefinitionHandle Type)? knownType = null)
    {
        if (knownType is { } type) NameException(exception, type);
        else if (_exceptionTypes.TryGetValue(exception, out (CodeAssembly Assembly, TypeDefinitionHandle Type) seen)) knownType = seen;
        if (_before is not var (instruction, before) || HandlerOf(exception, instruction, knownType) is not { } handler)
        {
            place.Step = new ThrowStep(exception, knownType);
            return;
        }
        CodeState state = before.Copy();
        state.ClearStack();
        state.ClearLocalEffects();
        LeaveRegions(instruction with { Operand = handler }, state);
        int block = _blocks.BlockAt(handler);
        // Most blocks do not look at the exception. Then all that are caught there are one.
        bool isUnused = !_copiedFrom.ContainsKey(handler) && _blocks.Instructions(block).First(static i => i.Operation != ILOpCode.Nop).Operation == ILOpCode.Pop;
        string name = isUnused ? "System.Exception" : exception;
        if (!_caught.TryGetValue(name, out ModelValue? caught))
            _caught.Add(name, caught = MakeExceptionValue(name, isUnused ? null : knownType));
        Push(state, caught);
        // In a copy of a finally block it stays there until the end.
        if (_handled.Any(h => h.Handler == handler && h.Type is null)) state.KeptBelow = 1;
        Jump(place, block, state);
    }

    /// <summary>
    /// Which exceptions, arrays, objects, places and delegates a state has, and where it has null in place of one. Two ways with different ones are followed one after the other, since what comes then
    /// depends on which it is.
    /// </summary>
    private string WhatKeepsApart(CodeState state, int target)
    {
        int variables = state.Arguments.Length + state.Locals.Length;
        return string.Join(' ', state.Arguments.Concat(state.Locals).Concat(state.Stack).Select((v, i) => v is null ? null
            : v.Type.Kind == ModelTypeKind.Exception ? $"{i} {v.Type.Name}" : v == _null && (i >= variables || _blocks.IsLive(target, i)) ? $"{i} null"
            : IsOneOfMany(v) ? $"{i} {v.Id}" : null).OfType<string>());
    }

    /// <summary>What a variable of Lean cannot be, and what is known on each way: to which place a reference leads, or which method a delegate has.</summary>
    private static bool IsOneOfMany(ModelValue value) => value.Type == ModelType.Address || IsFunction(value);

    /// <summary>With every choice that is still open, the ways to follow can be twice as many. Where each way ends at once, or knows its answer, there is nothing to follow twice.</summary>
    private void RequireFewChoices(int target, List<StepPlace> places)
    {
        const int Most = 16;
        if (places.Count <= Most || IsPlainEnd(target, places[0].Root)) return;
        ModelValue[][] chosen = [.. places.Where(p => _blocks.BeginsLoop(target) || !KnowsItsWay(target, p)).Select(static p => ((JumpStep)p.Step).State).Select(static s => s.Arguments.Concat(s.Locals).Concat(s.Stack).OfType<ModelValue>().Where(IsOneOfMany).ToArray())];
        if (chosen.DistinctBy(static c => string.Join(' ', c.Select(static v => v.Id))).Count() > Most) throw Refuse(ChoiceOf(chosen.SelectMany(static c => c).First()));
    }

    // ---- what a model does not say --------------------------------------------------------

    /// <summary>What a called method changed before it failed is not in its model, and neither is, for the block that catches it, which exception it was.</summary>
    private void RequireNothingCaught(IEnumerable<string> thrown, CilInstruction instruction)
        => RequireNothingCaught(thrown.Select(static name => (name, ((CodeAssembly, TypeDefinitionHandle)?)null)), instruction);

    private void RequireNothingCaught(IEnumerable<(string Name, (CodeAssembly Assembly, TypeDefinitionHandle Type)? Type)> thrown, CilInstruction instruction)
    {
        if (_before is null) return;
        foreach ((string exception, (CodeAssembly Assembly, TypeDefinitionHandle Type)? type) in thrown)
            if (HandlerOf(exception, instruction, type) is not null) throw Refuse("a call that can fail in a try block", instruction);
    }

    /// <summary>The exceptions with which a model can end.</summary>
    private HashSet<(string Name, (CodeAssembly Assembly, TypeDefinitionHandle Type)? Type)> ThrownBy(MethodModel model)
    {
        var thrown = new HashSet<(string Name, (CodeAssembly Assembly, TypeDefinitionHandle Type)? Type)>();
        foreach (MethodModel called in WithCallees(model))
        {
            foreach (StepPlace place in EveryPlace(called.Root))
            {
                if (place.Step is ThrowStep end) thrown.Add((end.Exception, end.Type ?? TryGetExceptionType(called, end.Exception)));
                else if (place.Step is CallStep { Function: not null })
                    foreach (string name in OfCalculations) thrown.Add((name, null));
            }
        }
        return thrown;
    }

    /// <summary>Whether calling this method may never finish, because it or a callee has a loop or calls itself.</summary>
    private bool MayNotEnd(MethodModel model)
    {
        foreach (MethodModel called in WithCallees(model))
            foreach (StepPlace place in EveryPlace(called.Root))
                if (place.Step is LoopStep || IsOfItself(place.Step, called.Method))
                    return true;
        return false;
    }

    /// <summary>Whether calling this method may throw, write to state, or fail to end.</summary>
    private bool HasEffect(MethodModel model, bool isNew = false)
        => (isNew ? model.Written.Any(static p => p != 0) || model.WrittenPlaces.Any(static p => p.Parameter != 0)
            : model.Written.Count > 0 || model.WrittenPlaces.Count > 0)
            || ThrownBy(model).Count > 0 || MayNotEnd(model);

    /// <summary>With what a calculation with <c>decimal</c>, or a rounding, can fail.</summary>
    private static readonly string[] OfCalculations = ["System.OverflowException", "System.DivideByZeroException", "System.ArgumentOutOfRangeException", "System.ArgumentException"];

    private List<MethodModel> WithCallees(MethodModel model)
    {
        var all = new List<MethodModel> { model };
        var seen = new HashSet<CilMethod> { model.Method };
        for (int i = 0; i < all.Count; i++)
            foreach (CilMethod callee in CodeModels.CalledBy(all[i].Root))
                if (seen.Add(callee)) all.Add(_models(callee));
        return all;
    }

    /// <summary>
    /// The end of the memory is not in a model. Where nobody catches it, it ends the call. But a method that catches it goes on, and an array that is too long for .NET is enough for that.
    /// </summary>
    private void RequireRoom(CilInstruction instruction, CodeState state)
    {
        if (instruction.Operation is not (ILOpCode.Newarr or ILOpCode.Newobj) || state.Stack.Count == 0 || !CatchesEndOfMemory(instruction)) return;
        if (instruction.Operation == ILOpCode.Newobj && (Resolve(instruction) is var made) && (made.Signature.ParameterTypes is not [var only] || !only.Is(PrimitiveTypeCode.Int32) || !made.TypeName.StartsWith("System.Collections.", StringComparison.Ordinal))) return;
        if (!IsShort(state.Stack[^1])) throw Refuse(AnyLength, instruction);
    }

    private void RequireRoom(MethodModel model, CilInstruction instruction)
    {
        if (!CatchesEndOfMemory(instruction)) return;
        var seen = new HashSet<ModelValue>();
        var open = new Stack<ModelValue>(WithCallees(model).SelectMany(static m => EveryPlace(m.Root)).SelectMany(static p => p.Step.Values));
        while (open.TryPop(out ModelValue? value))
        {
            if (!seen.Add(value)) continue;
            if (value.Operation == ModelOperation.NewArray && !IsShort(value.Arguments[0])) throw Refuse(AnyLength, instruction);
            foreach (ModelValue argument in value.Arguments) open.Push(argument);
        }
    }

    /// <summary>The same for a text, which a method makes of one character as often as it is told.</summary>
    private void RequireRoomForText(ModelValue length, CilInstruction instruction)
    {
        if (_handled.Count > 0 && !IsShort(length) && CatchesEndOfMemory(instruction)) throw Refuse("a new text of any length where the end of the memory is caught", instruction);
    }

    private const string AnyLength = "a new array of any length where the end of the memory is caught";

    private static bool IsShort(ModelValue length) => length is { IsLiteral: true } && length.Literal <= 1 << 20;

    private bool CatchesEndOfMemory(CilInstruction instruction)
        => HandledAt(instruction.Offset).Any(h => h.Type is { } caught && IsOrDerivesFrom("System.OutOfMemoryException", caught, instruction));
}

// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Numerics;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Runtime.CompilerServices;

namespace Diesis.Proving;

/// <summary>The part of a static constructor that gives one static field its value, read as a method without parameters that returns this value.</summary>
/// <param name="Field">The field.</param>
/// <param name="From">Where the part begins in the code.</param>
/// <param name="To">Where the instruction stands that writes the field.</param>
internal sealed record StaticInitializer(FieldDefinitionHandle Field, int From, int To);

/// <summary>
/// What the <c>static readonly</c> fields have. Such a field is written once, by the static constructor of its type, before anybody can read it. So it has a value that is known, as long as the whole
/// static constructor does nothing but calculate: it is followed here from its first instruction to its last, with every number known.
/// </summary>
/// <remarks>
/// If any part of it could fail, every use of the type would fail, too, whatever part that is. So a type is refused unless each part is followed to its end, or consists of calls that never fail.
/// </remarks>
internal sealed class StaticFields
{
    private const string Unknown = "a static field whose value takes more than a calculation";

    /// <summary>More steps than any table of numbers needs.</summary>
    private const int MostSteps = 20_000;

    /// <summary>A longer array would be a longer text than anybody wants to read or to prove something about.</summary>
    public const int MostElements = 1024;

    private readonly Dictionary<(CodeAssembly Assembly, TypeDefinitionHandle Type), TypeFields> _types = [];
    private readonly Dictionary<(CodeAssembly, FieldDefinitionHandle), bool> _onlyRead = [];
    private readonly ModelValues _values = new();

    private sealed class TypeFields
    {
        public Dictionary<FieldDefinitionHandle, (ModelValue Value, CilMethod? Initializer)> Values { get; } = [];

        /// <summary>Why a field has no value here, although the static constructor writes it.</summary>
        public Dictionary<FieldDefinitionHandle, string> Problems { get; } = [];

        public bool IsReady { get; set; }

        public string? Problem { get; set; }
    }

    /// <summary>What a field has, and the part of the static constructor that says so. Without one it has the zeros with which every field begins.</summary>
    /// <param name="home">The assembly with the field.</param>
    /// <param name="field">The field.</param>
    /// <param name="reader">The method that reads it.</param>
    /// <param name="models">Gives the model of a method.</param>
    /// <exception cref="NotModeledException">It can change, or its value is not known.</exception>
    public (ModelValue Value, CilMethod? Initializer) ValueOf(CodeAssembly home, FieldDefinitionHandle field, CilMethod reader, Func<CilMethod, MethodModel> models)
    {
        FieldDefinition definition = home.Metadata.GetFieldDefinition(field);
        if ((definition.Attributes & FieldAttributes.Static) == 0) throw new NotModeledException("a damaged token");
        if ((definition.Attributes & FieldAttributes.InitOnly) == 0) throw new NotModeledException("a static field that can change");
        TypeDefinitionHandle type = definition.GetDeclaringType();
        if (home.Metadata.GetTypeDefinition(type).GetGenericParameters().Count > 0) throw new NotModeledException("a static field of a generic type");
        // One of them begins with bytes of the file, and the other has a value of its own in every thread.
        if ((definition.Attributes & FieldAttributes.HasFieldRVA) != 0 || home.HasAttribute(definition.GetCustomAttributes(), "System.ThreadStaticAttribute")) throw new NotModeledException(Unknown);

        // A part of the static constructor finds what the parts before it have written.
        bool isOwn = reader.Initializer is not null && reader.Assembly == home && reader.DeclaringType == type;
        TypeFields fields = isOwn ? _types[(home, type)] : FieldsOf(home, type, models);
        if (fields.Values.TryGetValue(field, out (ModelValue Value, CilMethod? Initializer) known))
        {
            if (known.Value.Type.Kind == ModelTypeKind.Array && !IsOnlyRead(home, field)) throw new NotModeledException("a static field for an array that other code can change");
            return known;
        }
        throw new NotModeledException(!isOwn ? Unknown : fields.Problems.TryGetValue(field, out string? problem) ? problem : "a static field that is read before it is written");
    }

    /// <summary>Makes sure that the static constructor of a type ends, and does nothing of which a model would have to speak.</summary>
    /// <param name="home">The assembly with the type.</param>
    /// <param name="type">The type.</param>
    /// <param name="models">Gives the model of a method.</param>
    /// <exception cref="NotModeledException">It may do something else.</exception>
    public void RequireNoEffect(CodeAssembly home, TypeDefinitionHandle type, Func<CilMethod, MethodModel> models) => FieldsOf(home, type, models);

    private TypeFields FieldsOf(CodeAssembly home, TypeDefinitionHandle type, Func<CilMethod, MethodModel> models)
    {
        if (_types.TryGetValue((home, type), out TypeFields? fields))
        {
            // Who asks while the static constructor runs may find the field without its value.
            if (!fields.IsReady) throw new NotModeledException("a static constructor that needs its own type");
            return fields.Problem is { } known ? throw new NotModeledException(known) : fields;
        }
        _types.Add((home, type), fields = new TypeFields());
        try
        {
            Follow(home, type, fields, models);
        }
        catch (NotModeledException problem)
        {
            fields.Problem = problem.Construct;
            throw;
        }
        catch (BadImageFormatException)
        {
            fields.Problem = "code that cannot be read";
            throw;
        }
        finally
        {
            fields.IsReady = true;
        }
        return fields;
    }

    private void Follow(CodeAssembly home, TypeDefinitionHandle type, TypeFields fields, Func<CilMethod, MethodModel> models)
    {
        MetadataReader metadata = home.Metadata;
        TypeDefinition definition = metadata.GetTypeDefinition(type);
        MethodDefinitionHandle constructor = definition.GetMethods().FirstOrDefault(m => metadata.GetString(metadata.GetMethodDefinition(m).Name) == ".cctor");
        FieldDefinitionHandle[] fixedFields = [.. definition.GetFields().Where(f => (metadata.GetFieldDefinition(f).Attributes & (FieldAttributes.Static | FieldAttributes.InitOnly | FieldAttributes.HasFieldRVA)) == (FieldAttributes.Static | FieldAttributes.InitOnly))];
        List<CilInstruction> code = [];
        if (!constructor.IsNil)
        {
            MethodBodyBlock body = home.BodyAt(metadata.GetMethodDefinition(constructor).RelativeVirtualAddress);
            if (body.ExceptionRegions.Length > 0) throw new NotModeledException(Unknown);
            code = CilCode.Read(body.GetILReader(), home.NameOf(type));
        }
        FieldDefinitionHandle?[] written = [.. code.Select(i => i.Operation is ILOpCode.Stsfld or ILOpCode.Ldsflda ? OwnField(i) : null)];
        // What is not written has the zeros with which every field begins.
        foreach (FieldDefinitionHandle field in fixedFields)
            if (!written.Contains(field) && ZeroOf(home, field) is { } zero) fields.Values.Add(field, (zero, null));

        var before = new HashSet<int>();
        int first = 0;
        foreach (int last in EndsOf(home, code))
        {
            CilInstruction[] part = [.. code.GetRange(first, last - first + 1)];
            first = last + 1;
            // A variable that another part has used does not begin with zero. It has to be written before it is read.
            bool sharesVariables = VariablesOf(part).Any(v => before.Contains(v) && !IsWrittenFirst(part, v));
            before.UnionWith(VariablesOf(part));
            FieldDefinitionHandle field = written[last]!.Value;
            try
            {
                if (sharesVariables) throw new NotModeledException(Unknown);
                var initializer = new CilMethod(home, constructor, initializer: new StaticInitializer(field, part[0].Offset, part[^1].Offset));
                ModelValue value = part.Where(static i => i.Operation != ILOpCode.Nop).ToArray() is [{ Operation: ILOpCode.Ldstr } text, _]
                    ? _values.Characters(metadata.GetUserString(MetadataTokens.UserStringHandle((int)text.Operand & 0xffffff))) : ValueOf(initializer, models);
                // A field that is written twice is left out. The other writes are parts, too, and are looked at in their turn. A later part that is given the place of the field may only read there,
                // or it has no model, and with it the type.
                if (fixedFields.Contains(field) && code.Where((c, k) => c.Operation == ILOpCode.Stsfld && written[k] == field).Count() == 1) fields.Values.Add(field, (value, initializer));
            }
            catch (NotModeledException problem)
            {
                if (!NeverFails(home, part)) throw new NotModeledException(problem.Construct == Unknown ? Unknown : $"a static constructor with {problem.Construct}");
                fields.Problems.TryAdd(field, problem.Construct);
            }
        }
        if (code.Skip(first).Any(static i => i.Operation is not (ILOpCode.Nop or ILOpCode.Ret))) throw new NotModeledException("a type with a static constructor");

        FieldDefinitionHandle? OwnField(CilInstruction instruction)
        {
            (CodeAssembly owner, FieldDefinitionHandle field) = CodeTypes.FieldOf(home, CilStack.TokenOf(instruction));
            return owner == home && metadata.GetFieldDefinition(field).GetDeclaringType() == type ? field : null;
        }

        // Where a field of the type itself is written and nothing else is left on the stack. No branch leads from one part into another.
        IEnumerable<int> EndsOf(CodeAssembly assembly, List<CilInstruction> all)
        {
            int[] depths = CilStack.DepthsBefore(assembly, all);
            int begin = 0;
            for (int i = 0; i < all.Count; i++)
            {
                if (all[i].Operation != ILOpCode.Stsfld || depths[i] != 1 || written[i] is null) continue;
                (int from, int to) = (all[begin].Offset, all[i].Offset);
                if (all.Where((_, k) => k >= begin && k <= i).Any(k => TargetsOf(k).Any(t => t < from || t > to)) || all.Where((_, k) => k < begin || k > i).Any(k => TargetsOf(k).Any(t => t > from && t <= to))) continue;
                begin = i + 1;
                yield return i;
            }
        }

        static IEnumerable<int> TargetsOf(CilInstruction instruction) => instruction.IsBranch ? [(int)instruction.Operand] : instruction.Targets;
    }

    private ModelValue? ZeroOf(CodeAssembly home, FieldDefinitionHandle field)
    {
        try
        {
            CilType type = home.Metadata.GetFieldDefinition(field).DecodeSignature(home.Types, CilContext.None);
            ModelType of = CodeTypes.Of(type);
            return type.IsReference || of.CanBeNull || of.HasReferences || of.BeginsWithNull ? null : _values.Zero(of);
        }
        catch (NotModeledException)
        {
            return null;
        }
    }

    private static HashSet<int> VariablesOf(CilInstruction[] part)
        => [.. part.Where(static i => CilStack.LocalOf(i) is not null).Select(static i => CilStack.LocalOf(i)!.Value)];

    /// <summary>Whether every way through a part writes a variable before it does anything else with it: the first instruction that names it writes it, and nothing jumps before that.</summary>
    private static bool IsWrittenFirst(CilInstruction[] part, int variable)
    {
        for (int i = 0; i < part.Length; i++)
        {
            if (part[i].IsBranch || part[i].Targets.Length > 0 || !part[i].FallsThrough) return false;
            if (CilStack.LocalOf(part[i]) != variable) continue;
            return CilStack.IsStore(part[i].Operation) || (part[i].Operation is ILOpCode.Ldloca or ILOpCode.Ldloca_s && i + 1 < part.Length && part[i + 1].Operation == ILOpCode.Initobj);
        }
        return true;
    }

    // ---- calculating a value --------------------------------------------------------------

    /// <summary>What a method without parameters returns, whatever happens elsewhere.</summary>
    private ModelValue ValueOf(CilMethod initializer, Func<CilMethod, MethodModel> models)
    {
        int steps = 0;
        MethodModel model = models(initializer);
        // The array would have a second name.
        if (!model.GivesOwn) return ((Left)Run(model.Root, [])).Result ?? throw new NotModeledException(Unknown);
        throw new NotModeledException("an array or object that others have");

        object Run(StepPlace place, Dictionary<ModelValue, ModelValue> known)
        {
            while (true)
            {
                if (++steps > MostSteps) throw new NotModeledException(Unknown);
                switch (place.Step)
                {
                    case ReturnStep end:
                        return new Left(end.Result is null ? null : Of(end.Result, known));
                    case NextStep next:
                        return new Next(next.Loop, [.. next.Arguments.Select(a => Of(a, known))]);
                    case ChoiceStep choice:
                        place = Of(choice.Condition, known) == _values.True ? choice.First : Of(choice.Condition, known) == _values.False ? choice.Second : throw new NotModeledException(Unknown);
                        break;
                    case CallStep { Method: { } method } call:
                    {
                        if (!RuntimeHelpers.TryEnsureSufficientExecutionStack()) throw new NotModeledException(Unknown);
                        MethodModel callee = models(method);
                        var given = new Dictionary<ModelValue, ModelValue>();
                        for (int i = 0; i < call.Arguments.Count; i++) given.Add(callee.Parameters[i], Of(call.Arguments[i], known));
                        if (((Left)Run(callee.Root, given)).Result is { } result) known[call.Result] = result;
                        place = call.Rest;
                        break;
                    }
                    case CallStep { Function: { } function } call:
                        known[call.Result] = Folded(_values, function, [.. call.Arguments.Select(a => Of(a, known))]) ?? throw new NotModeledException(Unknown);
                        place = call.Rest;
                        break;
                    case JoinStep join:
                        place = join.Rest;
                        break;
                    case GoStep go:
                    {
                        ModelValue[] given = [.. go.Arguments.Select(a => Of(a, known))];
                        for (int i = 0; i < given.Length; i++) known[go.Join.Parameters[i]] = given[i];
                        place = go.Join.Joined;
                        break;
                    }
                    case LoopStep loop:
                    {
                        var round = new Dictionary<ModelValue, ModelValue>();
                        foreach (LoopVariable variable in loop.Kept) round[variable.Variable] = Of(variable.Value, known);
                        ModelValue[] state = [.. loop.State.Select(v => Of(v.Value, known))];
                        while (true)
                        {
                            var inside = new Dictionary<ModelValue, ModelValue>(round);
                            for (int i = 0; i < state.Length; i++) inside[loop.State[i].Variable] = state[i];
                            object end = Run(loop.Round, inside);
                            if (end is not Next next || next.Loop != loop) return end;
                            state = next.State;
                        }
                    }
                    default:
                        // An exception.
                        throw new NotModeledException(Unknown);
                }
            }
        }

        // What was calculated once in a round is known until the round ends.
        ModelValue Of(ModelValue value, Dictionary<ModelValue, ModelValue> known)
        {
            if (known.TryGetValue(value, out ModelValue? there)) return there;
            if (++steps > MostSteps) throw new NotModeledException(Unknown);
            there = value.Operation switch
            {
                ModelOperation.Variable => throw new NotModeledException(Unknown),
                ModelOperation.Constant => value.Content!,
                // Only the one that is asked for, since the other may be about an element that is not there.
                ModelOperation.Select => Of(value.Arguments[0], known) is var which && which == _values.True ? Of(value.Arguments[1], known) : which == _values.False ? Of(value.Arguments[2], known) : throw new NotModeledException(Unknown),
                _ => Calculated(_values, value, [.. value.Arguments.Select(a => Of(a, known))]) ?? throw new NotModeledException(Unknown),
            };
            known.Add(value, there);
            return there;
        }
    }

    private sealed record Left(ModelValue? Result);

    private sealed record Next(LoopStep Loop, ModelValue[] State);

    /// <summary>What an operation gives for arguments that are numbers, texts, and arrays and structs of them. Null when that is not known.</summary>
    /// <param name="values">Makes the result.</param>
    /// <param name="value">Has the operation.</param>
    /// <param name="a">Its arguments.</param>
    public static ModelValue? Calculated(ModelValues values, ModelValue value, ModelValue[] a)
    {
        switch (value.Operation)
        {
            case ModelOperation.Literal: return values.Literal(value.Type.Width, value.Literal);
            case ModelOperation.True: return values.True;
            case ModelOperation.False: return values.False;
            case ModelOperation.Text: return values.Text(value.Type, value.Name);
            case ModelOperation.IsNull: return a[0].Operation is ModelOperation.Text or ModelOperation.TextOf ? values.IsNull(a[0]) : null;
            case ModelOperation.Units: return a[0] is { Operation: ModelOperation.Text } known ? values.Elements(ModelType.Bits16, [.. (known.Name ?? "").Select(c => values.Literal(16, c))]) : a[0].Operation == ModelOperation.TextOf ? a[0].Arguments[0] : null;
            // A text has one form, whatever made it, so that two of them can be compared.
            case ModelOperation.TextOf: return ElementsOf(a[0]) is { } letters && letters.All(static l => l.IsLiteral) ? values.Characters(new string([.. letters.Select(static l => (char)l.Literal)])) : null;
            case ModelOperation.Real when value.Type == ModelType.BigInteger: return values.Big(ModelValues.BigOf(value));
            case ModelOperation.Real: return values.Real(value.Type, a[1].Literal << 64 | a[0].Literal);
            // Which double it is, nobody asks. That it is always the same one is enough.
            case ModelOperation.Calculate:
                return Folded(values, RealFunction.All[(int)value.Literal], a) ?? values.Calculate(RealFunction.All[(int)value.Literal], a);
            case ModelOperation.None: return values.None(value.Type);
            case ModelOperation.Some: return values.Some(a[0]);
            case ModelOperation.IsNone: return a[0].Operation is ModelOperation.None or ModelOperation.Some ? values.IsNone(a[0]) : null;
            case ModelOperation.Content: return a[0].Operation == ModelOperation.Some ? a[0].Arguments[0] : a[0].Operation == ModelOperation.None ? a[1] : null;
            case ModelOperation.Whole: return values.Whole(value.Type, a);
            case ModelOperation.Part: return a[0].Operation == ModelOperation.Whole ? a[0].Arguments[(int)value.Literal] : null;
            case ModelOperation.BoolNot: return IsKnown(a[0]) ? values.Not(a[0]) : null;
            case ModelOperation.BoolAnd: return IsKnown(a[0]) && IsKnown(a[1]) ? values.And(a[0], a[1]) : null;
            case ModelOperation.BoolOr: return IsKnown(a[0]) && IsKnown(a[1]) ? values.Or(a[0], a[1]) : null;
            case ModelOperation.EmptyArray: return values.EmptyArray(value.Type.Element!);
            case ModelOperation.Elements: return values.Elements(value.Type.Element!, a);
            case ModelOperation.NewArray: return a[0].IsLiteral && a[0].Literal <= MostElements ? values.Elements(value.Type.Element!, [.. Enumerable.Repeat(a[1], (int)a[0].Literal)]) : null;
            case ModelOperation.Length: return ElementsOf(a[0]) is { } all ? values.Literal(32, (UInt128)all.Count) : null;
            case ModelOperation.InRange: return a[0].IsLiteral && ElementsOf(a[1]) is { } some ? values.Bool(a[0].Literal < (UInt128)some.Count) : null;
            case ModelOperation.Element: return a[1].IsLiteral && ElementsOf(a[0]) is { } from ? a[1].Literal < (UInt128)from.Count ? from[(int)a[1].Literal] : a[2] : null;
            case ModelOperation.SetElement:
            {
                if (!a[1].IsLiteral || ElementsOf(a[0]) is not { } old) return null;
                ModelValue[] changed = [.. old];
                if (a[1].Literal < (UInt128)changed.Length) changed[(int)a[1].Literal] = a[2];
                return values.Elements(value.Type.Element!, changed);
            }
            case ModelOperation.Equal when a[0].Type.IsBits ? a[0].IsLiteral && a[1].IsLiteral : IsKnown(a[0]) && IsKnown(a[1]):
                return values.Bool(a[0] == a[1]);
        }
        if (a.Length is 0 or > 2 || a.Any(static x => !x.IsLiteral)) return null;

        int width = a[0].Type.Width;
        BigInteger size = BigInteger.One << width;
        BigInteger x = a[0].Literal, y = a[^1].Literal;
        BigInteger signedX = Signed(x, width), signedY = Signed(y, a[^1].Type.Width);
        return value.Operation switch
        {
            ModelOperation.Add => Bits(x + y),
            ModelOperation.Subtract => Bits(x - y),
            ModelOperation.Multiply => Bits(x * y),
            // A division has its own test for zero before it. Lean gives a number then, too, but it is not asked for here.
            ModelOperation.SignedDivide when !y.IsZero => Bits(signedX / signedY),
            ModelOperation.UnsignedDivide when !y.IsZero => Bits(x / y),
            ModelOperation.SignedRemainder when !y.IsZero => Bits(signedX % signedY),
            ModelOperation.UnsignedRemainder when !y.IsZero => Bits(x % y),
            ModelOperation.And => Bits(x & y),
            ModelOperation.Or => Bits(x | y),
            ModelOperation.Xor => Bits(x ^ y),
            ModelOperation.Complement => Bits(-x - 1),
            ModelOperation.Negate => Bits(-x),
            ModelOperation.ShiftLeft when y < width => Bits(x << (int)y),
            ModelOperation.SignedShiftRight when y < width => Bits(signedX >> (int)y),
            ModelOperation.UnsignedShiftRight when y < width => Bits(x >> (int)y),
            ModelOperation.SignExtend => Bits(signedX),
            ModelOperation.ZeroExtend or ModelOperation.Truncate => Bits(x),
            ModelOperation.SignedLess => values.Bool(signedX < signedY),
            ModelOperation.UnsignedLess => values.Bool(x < y),
            ModelOperation.SignedAddOverflows => Leaves(signedX + signedY),
            ModelOperation.SignedSubtractOverflows => Leaves(signedX - signedY),
            ModelOperation.SignedMultiplyOverflows => Leaves(signedX * signedY),
            ModelOperation.SignedDivideOverflows when !y.IsZero => Leaves(signedX / signedY),
            ModelOperation.UnsignedAddOverflows => values.Bool(x + y >= size),
            ModelOperation.UnsignedSubtractOverflows => values.Bool(x < y),
            ModelOperation.UnsignedMultiplyOverflows => values.Bool(x * y >= size),
            _ => null,
        };

        ModelValue Bits(BigInteger number)
        {
            BigInteger all = BigInteger.One << value.Type.Width;
            BigInteger rest = number % all;
            return values.Literal(value.Type.Width, (UInt128)(rest.Sign < 0 ? rest + all : rest));
        }

        ModelValue Leaves(BigInteger number) => values.Bool(number < -(size >> 1) || number >= size >> 1);

        static BigInteger Signed(BigInteger number, int bits) => number >= BigInteger.One << (bits - 1) ? number - (BigInteger.One << bits) : number;

        static bool IsKnown(ModelValue question) => question.Operation is ModelOperation.True or ModelOperation.False;

        static IReadOnlyList<ModelValue>? ElementsOf(ModelValue array) => array.Operation is ModelOperation.Elements or ModelOperation.EmptyArray ? array.Arguments : null;
    }

    /// <summary>A <c>BigInteger</c> with more bits would be a longer text than anybody wants to read.</summary>
    private const int MostBits = 8192;

    /// <summary>
    /// What a calculation with constants gives. Only of those that the Lean library writes out, so that a proof finds the same number there. Null when one of them is not known, when it ends with an
    /// exception, and when the number is too long.
    /// </summary>
    private static ModelValue? Folded(ModelValues values, RealFunction function, ModelValue[] a)
    {
        if (!IsWrittenOut(function) || !a.All(IsConstant)) return null;
        object[] given = [.. a.Select(ModelRunner.OfConstant)];
        // How long the result can be is asked before it is calculated.
        if (function.Name is "Dotnet.BigInteger.pow" or "Dotnet.BigInteger.shl" or "Dotnet.BigInteger.shr")
        {
            long by = Math.Abs((long)(int)(uint)(UInt128)given[1]);
            if (by > MostBits || (function.Name == "Dotnet.BigInteger.pow" && ((BigInteger)given[0]).GetBitLength() * by > 2 * MostBits)) return null;
        }
        return ModelRunner.ResultOf(function, given) is { } result && (result is not BigInteger number || number.GetBitLength() <= MostBits) ? Constant(values, function.Result, result) : null;
    }

    private static bool IsWrittenOut(RealFunction function)
        => function.Name.StartsWith("Dotnet.BigInteger.", StringComparison.Ordinal) || (function.Name.StartsWith("Dotnet.Decimal.", StringComparison.Ordinal) && function.Name is not ("Dotnet.Decimal.div" or "Dotnet.Decimal.rem"));

    private static bool IsConstant(ModelValue value) => value.Operation switch
    {
        ModelOperation.Literal or ModelOperation.Real or ModelOperation.True or ModelOperation.False or ModelOperation.EmptyArray => true,
        ModelOperation.Elements => value.Arguments.All(IsConstant),
        ModelOperation.Calculate => IsWrittenOut(RealFunction.All[(int)value.Literal]) && value.Arguments.All(IsConstant),
        _ => false,
    };

    private static ModelValue Constant(ModelValues values, ModelType type, object known) => known switch
    {
        BigInteger number => values.Big(number),
        decimal number when decimal.GetBits(number) is [int low, int middle, int high, int flags]
            => values.Real(type, new UInt128((ulong)(uint)flags << 32 | (uint)high, (ulong)(uint)middle << 32 | (uint)low)),
        bool answer => values.Bool(answer),
        object[] elements => values.Elements(type.Element!, [.. elements.Select(e => Constant(values, type.Element!, e))]),
        _ => values.Literal(type.Width, (UInt128)known),
    };

    // ---- parts without a value ------------------------------------------------------------

    /// <summary>What the runtime's own code does without ever failing, whatever it is given: it makes something empty, or gives something that is there.</summary>
    private static readonly HashSet<string> NeverFailing =
    [
        "System.Object.new()", "System.Threading.Lock.new()", "System.Text.StringBuilder.new()", "System.Text.UTF8Encoding.new()", "System.Text.UTF8Encoding.new(bool)", "System.Text.UTF8Encoding.new(bool, bool)",
        "System.StringComparer.get_Ordinal()", "System.StringComparer.get_OrdinalIgnoreCase()", "System.StringComparer.get_InvariantCulture()", "System.StringComparer.get_InvariantCultureIgnoreCase()",
        "System.Globalization.CultureInfo.get_InvariantCulture()", "System.Text.Encoding.get_UTF8()", "System.Text.Encoding.get_ASCII()", "System.Text.Encoding.get_Unicode()",
    ];

    private static readonly HashSet<string> Collections =
    [
        "System.Collections.Generic.List", "System.Collections.Generic.Dictionary", "System.Collections.Generic.HashSet", "System.Collections.Generic.Queue", "System.Collections.Generic.Stack",
        "System.Collections.Concurrent.ConcurrentDictionary", "System.Collections.Concurrent.ConcurrentQueue", "System.Collections.Concurrent.ConcurrentBag",
    ];

    /// <summary>
    /// Whether a part does nothing but make things of which a model does not speak: an empty collection, one with texts, a delegate, an object to lock. It goes straight through, and none of its
    /// instructions can fail.
    /// </summary>
    private static bool NeverFails(CodeAssembly home, CilInstruction[] part)
    {
        // What is on the stack: a number that is known, an array of texts by its length, a text, null, or anything else.
        var stack = new Stack<object?>();
        for (int i = 0; i < part.Length; i++)
        {
            CilInstruction instruction = part[i];
            switch (instruction.Operation)
            {
                case ILOpCode.Nop:
                    break;
                case >= ILOpCode.Ldc_i4_m1 and <= ILOpCode.Ldc_i4_8:
                    stack.Push((int)instruction.Operation - (int)ILOpCode.Ldc_i4_0);
                    break;
                case ILOpCode.Ldc_i4 or ILOpCode.Ldc_i4_s:
                    stack.Push((int)instruction.Operand);
                    break;
                case ILOpCode.Ldstr:
                    stack.Push("text");
                    break;
                case ILOpCode.Ldnull:
                    stack.Push(null);
                    break;
                case ILOpCode.Dup:
                    stack.Push(stack.Peek());
                    break;
                case ILOpCode.Pop or ILOpCode.Stsfld:
                    stack.Pop();
                    break;
                case ILOpCode.Newarr when stack.Peek() is int length and >= 0 && CilMethod.TypeAt(home, CilStack.TokenOf(instruction), CilContext.None) is { Text: "System.String" or "string" }:
                    stack.Pop();
                    stack.Push(new ArrayOfTexts(length));
                    break;
                case ILOpCode.Stelem_ref:
                    if (stack.Pop() is not (null or string) || stack.Pop() is not int at || stack.Pop() is not ArrayOfTexts array || at < 0 || at >= array.Length) return false;
                    break;
                // The object without fields of which the lambdas are methods, and the field in which the compiler keeps a delegate.
                case ILOpCode.Ldsfld when IsOfLambdas(instruction):
                    stack.Push(new object());
                    // The delegate is not there yet, since nothing has run this before.
                    if (i + 2 < part.Length && part[i + 1].Operation == ILOpCode.Dup && part[i + 2].Operation is ILOpCode.Brtrue or ILOpCode.Brtrue_s) i += 2;
                    break;
                case ILOpCode.Ldftn:
                    stack.Push(new object());
                    break;
                case ILOpCode.Ldtoken:
                {
                    EntityHandle token = CilStack.TokenOf(instruction);
                    if (token.Kind is not (HandleKind.TypeDefinition or HandleKind.TypeReference or HandleKind.TypeSpecification)) return false;
                    try
                    {
                        if (KnownType.TryFrom(home, CilMethod.TypeAt(home, token, CilContext.None)) is null) return false;
                    }
                    catch (NotModeledException)
                    {
                        return false;
                    }
                    stack.Push(new TypeToken());
                    break;
                }
                case ILOpCode.Call or ILOpCode.Callvirt or ILOpCode.Newobj:
                {
                    CilMethod called = CilMethod.Resolve(home, CilStack.TokenOf(instruction), CilContext.None);
                    var given = new object?[called.Signature.ParameterTypes.Length + (called.IsStatic || called.IsConstructor ? 0 : 1)];
                    for (int k = given.Length - 1; k >= 0; k--) given[k] = stack.Pop();
                    if (!NeverFails(called, given)) return false;
                    if (called.IsConstructor || !called.Signature.ReturnType.Is(PrimitiveTypeCode.Void)) stack.Push(new object());
                    break;
                }
                default:
                    return false;
            }
        }
        return stack.Count == 0;

        bool IsOfLambdas(CilInstruction instruction)
        {
            (CodeAssembly owner, FieldDefinitionHandle field) = CodeTypes.FieldOf(home, CilStack.TokenOf(instruction));
            TypeDefinitionHandle type = owner.Metadata.GetFieldDefinition(field).GetDeclaringType();
            return owner == home && owner.Metadata.GetString(owner.Metadata.GetTypeDefinition(type).Name).StartsWith("<>c", StringComparison.Ordinal);
        }
    }

    private sealed record ArrayOfTexts(int Length);

    private sealed record TypeToken;

    private static bool NeverFails(CilMethod called, object?[] given)
    {
        if (CodeTypes.IsDelegate(called.Assembly, called.DeclaringType)) return called.IsConstructor;
        string type = CodeTypes.WithoutNumbers(called.Assembly.NameOf(called.DeclaringType));
        string parameters = string.Join(", ", called.Signature.ParameterTypes.Select(static p => p.Text));
        // What a program of its own puts in the place of a name of the runtime is not the runtime's.
        if (called.Assembly.Name is not ("System.Private.CoreLib" or "System.Collections" or "System.Collections.Concurrent")) return false;
        if (type == "System.Type" && called.Name == "GetTypeFromHandle" && given is [TypeToken]) return true;
        if (NeverFailing.Contains($"{type}.{(called.IsConstructor ? "new" : called.Name)}({parameters})")) return true;
        if (type == "System.Array" && called.Name == "Empty") return true;
        if (!Collections.Contains(type)) return false;
        // With a comparer or without one. A capacity could be too large.
        if (called.IsConstructor) return given.Length == 0 || (given.Length == 1 && called.Signature.ParameterTypes[0].Text.StartsWith("System.Collections.Generic.IEqualityComparer", StringComparison.Ordinal));
        return type is "System.Collections.Generic.List" or "System.Collections.Generic.HashSet" && called.Name == "Add" && given[0] is not null && given[1] is string or int;
    }

    // ---- arrays that nobody changes -------------------------------------------------------

    /// <summary>The methods of the runtime that are given an array and neither write to it nor keep it for anybody who could.</summary>
    private static readonly HashSet<string> Readers =
    [
        "System.Array.get_Length", "System.Array.BinarySearch", "System.Array.IndexOf", "System.Array.LastIndexOf", "System.ReadOnlySpan.op_Implicit", "System.ReadOnlySpan..ctor",
        "System.Linq.Enumerable.Sum", "System.Linq.Enumerable.Max", "System.Linq.Enumerable.Min", "System.Linq.Enumerable.Average", "System.Linq.Enumerable.Contains", "System.Linq.Enumerable.Any",
        "System.Linq.Enumerable.All", "System.Linq.Enumerable.Count", "System.Linq.Enumerable.First", "System.Linq.Enumerable.Last", "System.Linq.Enumerable.Select", "System.Linq.Enumerable.Where",
        "System.Linq.Enumerable.ToArray", "System.Linq.Enumerable.ToList", "System.Linq.Enumerable.SequenceEqual",
    ];

    /// <summary>
    /// Whether nothing ever writes to the array in a field: only code of its own assembly can reach the field, and wherever that code reads it, it only asks for the length or for elements.
    /// </summary>
    private bool IsOnlyRead(CodeAssembly home, FieldDefinitionHandle field)
    {
        if (_onlyRead.TryGetValue((home, field), out bool known)) return known;
        bool isOnlyRead = CodeTypes.IsHidden(home, field) && (home.UsesOfStaticFields.GetValueOrDefault(field) ?? []).All(method => ReadsOnly(method));
        _onlyRead.Add((home, field), isOnlyRead);
        return isOnlyRead;

        bool ReadsOnly(MethodDefinitionHandle method)
        {
            List<CilInstruction> code = CilCode.Read(home.BodyAt(home.Metadata.GetMethodDefinition(method).RelativeVirtualAddress).GetILReader(), "");
            for (int i = 0; i < code.Count; i++)
            {
                if (code[i].Operation is not (ILOpCode.Ldsfld or ILOpCode.Ldsflda) || CodeTypes.FieldOf(home, CilStack.TokenOf(code[i])) != (home, field)) continue;
                if (code[i].Operation == ILOpCode.Ldsflda || !new ArrayUses(home).IsOnlyRead(method, code, i)) return false;
            }
            return true;
        }
    }

    /// <summary>Follows an array, or the place of one of its elements, from the instruction that puts it on the stack to the one that takes it.</summary>
    private sealed class ArrayUses(CodeAssembly home)
    {
        private readonly HashSet<(MethodDefinitionHandle Method, bool IsArgument, int Number)> _seen = [];

        /// <param name="method">The method with the code.</param>
        /// <param name="code">The instructions.</param>
        /// <param name="from">The one after which it is on the stack.</param>
        /// <param name="over">How many values lie above it then.</param>
        /// <param name="isPlace">Whether it is the place of an element, or of a field in one.</param>
        public bool IsOnlyRead(MethodDefinitionHandle method, List<CilInstruction> code, int from, int over = 0, bool isPlace = false)
        {
            if (TakerOf(code, from, over) is not var (at, above)) return false;
            CilInstruction taker = code[at];
            switch (taker.Operation)
            {
                // Now it is there twice.
                case ILOpCode.Dup:
                    return IsOnlyRead(method, code, at, 0, isPlace) && IsOnlyRead(method, code, at, 1, isPlace);
                case ILOpCode.Pop:
                    return true;
                case ILOpCode.Ldlen:
                case ILOpCode.Ldelem or (>= ILOpCode.Ldelem_i1 and <= ILOpCode.Ldelem_ref):
                    return !isPlace;
                case ILOpCode.Ldelema:
                    return !isPlace && above == 1 && IsOnlyRead(method, code, at, 0, isPlace: true);
                case ILOpCode.Ldfld or ILOpCode.Ldobj or (>= ILOpCode.Ldind_i1 and <= ILOpCode.Ldind_ref):
                    return isPlace;
                case ILOpCode.Ldflda:
                    return isPlace && IsOnlyRead(method, code, at, 0, isPlace: true);
                case var stores when CilStack.IsStore(stores):
                    return CilStack.LocalOf(taker) is { } local ? IsVariableOnlyRead(method, code, false, local, isPlace) : IsVariableOnlyRead(method, code, true, CilStack.ArgumentOf(taker)!.Value, isPlace);
                case ILOpCode.Call or ILOpCode.Callvirt or ILOpCode.Newobj:
                    return IsArgumentOnlyRead(taker, above, isPlace);
                default:
                    return false;
            }
        }

        private bool IsVariableOnlyRead(MethodDefinitionHandle method, List<CilInstruction> code, bool isArgument, int number, bool isPlace)
        {
            // Whoever asks about it already has the answer in its hands.
            if (!_seen.Add((method, isArgument, number))) return true;
            for (int i = 0; i < code.Count; i++)
            {
                if ((isArgument ? CilStack.ArgumentOf(code[i]) : CilStack.LocalOf(code[i])) != number || CilStack.IsStore(code[i].Operation)) continue;
                if (code[i].Operation is ILOpCode.Ldloca or ILOpCode.Ldloca_s or ILOpCode.Ldarga or ILOpCode.Ldarga_s || !IsOnlyRead(method, code, i, 0, isPlace)) return false;
            }
            return true;
        }

        private bool IsArgumentOnlyRead(CilInstruction call, int above, bool isPlace)
        {
            CilMethod called;
            try
            {
                called = CilMethod.Resolve(home, CilStack.TokenOf(call), CilContext.None);
            }
            catch (NotModeledException)
            {
                return false;
            }
            int number = called.Signature.ParameterTypes.Length + (called.IsStatic ? 0 : 1) - 1 - above;
            string name = $"{CodeTypes.WithoutNumbers(called.Assembly.NameOf(called.DeclaringType))}.{called.Name}";
            if (called.Assembly.Name is "System.Private.CoreLib" or "System.Linq")
            {
                // A method of a struct that cannot change is given the place of the struct.
                if (isPlace) return number == 0 && !called.IsStatic && called.Assembly.HasAttribute(called.Assembly.Metadata.GetTypeDefinition(called.DeclaringType).GetCustomAttributes(), "System.Runtime.CompilerServices.IsReadOnlyAttribute");
                return Readers.Contains(name) || (name == "System.Array.Copy" && number == 0);
            }
            if (called.Assembly != home || called.Address == 0 || called.IsVirtual || (call.Operation == ILOpCode.Newobj && number == 0)) return false;
            return IsVariableOnlyRead(called.Handle, CilCode.Read(home.BodyAt(called.Address).GetILReader(), ""), true, number, isPlace);
        }

        /// <summary>The instruction that takes what another one has put on the stack, and how many values lie above it then. Null when the code branches on the way.</summary>
        private (int At, int Above)? TakerOf(List<CilInstruction> code, int from, int above)
        {
            for (int i = from + 1; i < code.Count; i++)
            {
                (int takes, int puts) = CilStack.Of(home, code[i]);
                if (takes > above) return (i, above);
                if (code[i].IsBranch || code[i].Operation == ILOpCode.Switch || !code[i].FallsThrough || code.Any(c => c.IsBranch ? c.Operand == code[i].Next : c.Targets.Contains(code[i].Next))) return null;
                above += puts - takes;
            }
            return null;
        }
    }
}

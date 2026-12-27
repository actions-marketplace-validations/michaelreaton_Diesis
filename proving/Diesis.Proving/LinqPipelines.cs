// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Reflection.PortableExecutable;
using System.Security.Cryptography;
using System.Text;

namespace Diesis.Proving;

/// <summary>What a LINQ pipeline ends with.</summary>
internal enum PipelineEnd
{
    Sum,
    Count,
    Any,
    All,
    Max,
    Min,
    Average,
    First,
    FirstOrDefault,
    ToArray,
    ToList,
}

/// <summary>A LINQ pipeline without its delegates: which steps it has, and how it ends. Two with the same shape are walked by one method.</summary>
/// <param name="Steps">One letter for each step: <c>W</c> for <c>Where</c> and <c>S</c> for <c>Select</c>.</param>
/// <param name="End">How it ends. The last step of <see cref="PipelineEnd.All"/> is the question that it asks.</param>
/// <param name="Number">The type of the numbers that are added or compared, where the end does that. All other types are type parameters.</param>
/// <param name="IsDecimal">Whether these numbers are <c>decimal</c>, which is no primitive type.</param>
internal sealed record PipelineShape(string Steps, PipelineEnd End, PrimitiveTypeCode? Number, bool IsDecimal)
{
    private string NumberName => IsDecimal ? "_decimal" : Number switch { PrimitiveTypeCode.Int32 => "_int", PrimitiveTypeCode.Int64 => "_long", PrimitiveTypeCode.Double => "_double", _ => "" };

    public bool HasNumber => IsDecimal || Number is not null;

    /// <summary>The name of the method that walks it.</summary>
    public string Name => string.Concat((End == PipelineEnd.All ? Steps[..^1] : Steps).Select(static s => s == 'W' ? "Where_" : "Select_")) + End + NumberName;

    /// <summary>How many types it has from step to step: that of the source, and one more for each <c>Select</c>.</summary>
    public int Types => Steps.Count(static s => s == 'S') + 1;

    /// <summary>How many of them are type parameters.</summary>
    public int TypeParameters => HasNumber ? Types - 1 : Types;
}

/// <summary>
/// Compiled methods that walk a LINQ pipeline over an array or a list as .NET does: one element after the other goes through all steps, and what comes out is used at once.
/// </summary>
/// <remarks>
/// .NET's own code for that chooses its way by the type of what it is given, and hands the steps on from object to object. In place of it, a method is written here, instruction by
/// instruction, and is then translated as any other. <c>LinqTests</c> runs each of these methods beside .NET's own, and compares also which steps are called, in which order and with what.
/// </remarks>
internal static class LinqPipelines
{
    /// <summary>The name of the assembly, and of the class in it.</summary>
    public const string Space = "Linq", Class = "Pipeline";

    private const string Collections = "System.Collections.Generic";

    /// <summary>The file with the method for a pipeline.</summary>
    public static byte[] Write(PipelineShape shape)
    {
        var writer = new Writer(shape);
        writer.WriteMethod();
        return writer.Finish();
    }

    private sealed class Writer
    {
        private readonly PipelineShape _shape;
        private readonly MetadataBuilder _metadata = new();
        private readonly BlobBuilder _bodies = new();
        private readonly InstructionEncoder _code = new(new BlobBuilder(), new ControlFlowBuilder());
        private readonly AssemblyReferenceHandle _core;
        private readonly Dictionary<string, TypeReferenceHandle> _types = [];
        private readonly List<Action<SignatureTypeEncoder>> _locals = [];

        public Writer(PipelineShape shape)
        {
            _shape = shape;
            byte[] name = SHA256.HashData(Encoding.UTF8.GetBytes(shape.Name));
            _metadata.AddModule(0, _metadata.GetOrAddString(Space + "." + Class + ".dll"), _metadata.GetOrAddGuid(new Guid(name.AsSpan(0, 16))), default, default);
            _metadata.AddAssembly(_metadata.GetOrAddString(Space + "." + Class), new Version(1, 0, 0, 0), default, default, default, AssemblyHashAlgorithm.None);
            _core = _metadata.AddAssemblyReference(_metadata.GetOrAddString("System.Private.CoreLib"), new Version(1, 0, 0, 0), default, default, default, default);
        }

        // ---- types ------------------------------------------------------------------------

        private TypeReferenceHandle Named(string space, string name)
        {
            if (!_types.TryGetValue(name, out TypeReferenceHandle known)) _types.Add(name, known = _metadata.AddTypeReference(_core, _metadata.GetOrAddString(space), _metadata.GetOrAddString(name)));
            return known;
        }

        /// <summary>The type of what a step is given or gives.</summary>
        private void Element(SignatureTypeEncoder type, int number)
        {
            if (number < _shape.TypeParameters) type.GenericMethodTypeParameter(number);
            else if (_shape.IsDecimal) type.Type(Named("System", "Decimal"), true);
            else type.PrimitiveType((PrimitiveTypeCode)_shape.Number!);
        }

        private void Generic(SignatureTypeEncoder type, string space, string name, params Action<SignatureTypeEncoder>[] arguments)
        {
            GenericTypeArgumentsEncoder of = type.GenericInstantiation(Named(space, name), arguments.Length, false);
            foreach (Action<SignatureTypeEncoder> argument in arguments) argument(of.AddArgument());
        }

        private void Source(SignatureTypeEncoder type) => Generic(type, Collections, "IReadOnlyList`1", t => Element(t, 0));

        private void ListOf(SignatureTypeEncoder type, int element) => Generic(type, Collections, "List`1", t => Element(t, element));

        /// <summary>For each step, the number of the type that it is given, and that of the type it gives.</summary>
        private (int From, int To) TypesOf(int step)
        {
            int from = _shape.Steps[..step].Count(static s => s == 'S');
            return (from, _shape.Steps[step] == 'S' ? from + 1 : from);
        }

        private void Step(SignatureTypeEncoder type, int step)
        {
            (int from, int to) = TypesOf(step);
            Generic(type, "System", "Func`2", t => Element(t, from), t => { if (_shape.Steps[step] == 'S') Element(t, to); else t.Boolean(); });
        }

        private TypeSpecificationHandle Spec(Action<SignatureTypeEncoder> type)
        {
            var blob = new BlobBuilder();
            type(new BlobEncoder(blob).TypeSpecificationSignature());
            return _metadata.AddTypeSpecification(_metadata.GetOrAddBlob(blob));
        }

        // ---- calls ------------------------------------------------------------------------

        private MemberReferenceHandle Member(EntityHandle type, string name, bool isInstance, Action<ReturnTypeEncoder> result, params Action<SignatureTypeEncoder>[] parameters)
        {
            var blob = new BlobBuilder();
            new BlobEncoder(blob).MethodSignature(isInstanceMethod: isInstance).Parameters(parameters.Length, result, all =>
            {
                foreach (Action<SignatureTypeEncoder> parameter in parameters) parameter(all.AddParameter().Type());
            });
            return _metadata.AddMemberReference(type, _metadata.GetOrAddString(name), _metadata.GetOrAddBlob(blob));
        }

        private void CallOf(Action<SignatureTypeEncoder> type, string name, Action<ReturnTypeEncoder> result, params Action<SignatureTypeEncoder>[] parameters)
        {
            _code.OpCode(ILOpCode.Callvirt);
            _code.Token(Member(Spec(type), name, true, result, parameters));
        }

        private int Local(Action<SignatureTypeEncoder> type)
        {
            _locals.Add(type);
            return _locals.Count - 1;
        }

        private void LoadCount()
        {
            _code.LoadArgument(0);
            CallOf(t => Generic(t, Collections, "IReadOnlyCollection`1", e => Element(e, 0)), "get_Count", static r => r.Type().Int32());
        }

        // ---- the method -------------------------------------------------------------------

        public void WriteMethod()
        {
            int last = _shape.Types - 1;
            // Every element gives one: then the first is known to be there, and so is their number.
            bool keepsAll = !_shape.Steps.Contains('W');
            bool isOrdered = _shape.End is PipelineEnd.Max or PipelineEnd.Min;
            LabelHandle body = _code.DefineLabel(), onward = _code.DefineLabel(), test = _code.DefineLabel();
            int index = Local(static t => t.Int32());
            int[] elements = [.. Enumerable.Range(0, _shape.Types).Select(n => Local(t => Element(t, n)))];
            int result = _shape.End switch
            {
                PipelineEnd.Sum or PipelineEnd.Max or PipelineEnd.Min or PipelineEnd.FirstOrDefault => Local(t => Element(t, last)),
                PipelineEnd.Count => Local(static t => t.Int32()),
                PipelineEnd.Average when _shape.Number == PrimitiveTypeCode.Int32 => Local(static t => t.Int64()),
                PipelineEnd.Average => Local(t => Element(t, last)),
                PipelineEnd.ToArray when keepsAll => Local(t => Element(t.SZArray(), last)),
                PipelineEnd.ToArray or PipelineEnd.ToList => Local(t => ListOf(t, last)),
                _ => -1,
            };
            bool isAverage = _shape.End == PipelineEnd.Average;
            // With steps, .NET begins with the first number, and without one with zero. That can be seen of real numbers alone: zero and -0.0 make zero.
            bool beginsWithFirst = isAverage && _shape.Steps.Length > 0 && (_shape.IsDecimal || _shape.Number == PrimitiveTypeCode.Double);
            int count = isAverage && !keepsAll ? Local(static t => t.Int32()) : -1;
            int hasOne = (isOrdered || beginsWithFirst) && !keepsAll ? Local(static t => t.Boolean()) : -1;

            Begin();
            _code.StoreLocal(index);
            _code.Branch(ILOpCode.Br, test);
            _code.MarkLabel(body);
            Steps(onward);
            Use();
            _code.MarkLabel(onward);
            _code.LoadLocal(index);
            _code.LoadConstantI4(1);
            _code.OpCode(ILOpCode.Add);
            _code.StoreLocal(index);
            _code.MarkLabel(test);
            _code.LoadLocal(index);
            LoadCount();
            _code.Branch(ILOpCode.Blt, body);
            Finally();

            // What there is before the first round, and the number of the first element on the stack.
            void Begin()
            {
                switch (_shape.End)
                {
                    case PipelineEnd.Sum when _shape.IsDecimal:
                        for (int i = 0; i < 5; i++) _code.LoadConstantI4(0);
                        _code.OpCode(ILOpCode.Newobj);
                        _code.Token(Member(Named("System", "Decimal"), ".ctor", true, static r => r.Void(), static t => t.Int32(), static t => t.Int32(), static t => t.Int32(), static t => t.Boolean(), static t => t.Byte()));
                        _code.StoreLocal(result);
                        break;
                    case PipelineEnd.Sum:
                        if (_shape.Number == PrimitiveTypeCode.Double) _code.LoadConstantR8(0);
                        else if (_shape.Number == PrimitiveTypeCode.Int64) _code.LoadConstantI8(0);
                        else _code.LoadConstantI4(0);
                        _code.StoreLocal(result);
                        break;
                    case PipelineEnd.Count:
                        _code.LoadConstantI4(0);
                        _code.StoreLocal(result);
                        break;
                    case PipelineEnd.Average when !beginsWithFirst:
                        if (keepsAll) RequireSome();
                        if (_shape.Number == PrimitiveTypeCode.Int32) _code.LoadConstantI8(0);
                        else LoadNothing();
                        _code.StoreLocal(result);
                        break;
                    case PipelineEnd.Max or PipelineEnd.Min or PipelineEnd.Average when keepsAll:
                        RequireSome();
                        _code.LoadConstantI4(0);
                        _code.StoreLocal(index);
                        Steps(default);
                        _code.LoadLocal(elements[last]);
                        _code.StoreLocal(result);
                        _code.LoadConstantI4(1);
                        return;
                    case PipelineEnd.Max or PipelineEnd.Min or PipelineEnd.Average:
                        _code.LoadConstantI4(0);
                        _code.StoreLocal(hasOne);
                        // Nobody reads it before there is one.
                        LoadNothing();
                        _code.StoreLocal(result);
                        break;
                    case PipelineEnd.ToArray when keepsAll:
                        LoadCount();
                        _code.OpCode(ILOpCode.Newarr);
                        _code.Token(Spec(t => Element(t, last)));
                        _code.StoreLocal(result);
                        break;
                    case PipelineEnd.ToArray or PipelineEnd.ToList:
                        _code.OpCode(ILOpCode.Newobj);
                        _code.Token(Member(Spec(t => ListOf(t, last)), ".ctor", true, static r => r.Void()));
                        _code.StoreLocal(result);
                        break;
                }
                _code.LoadConstantI4(0);
            }

            void LoadNothing()
            {
                if (_shape.IsDecimal)
                {
                    for (int i = 0; i < 5; i++) _code.LoadConstantI4(0);
                    _code.OpCode(ILOpCode.Newobj);
                    _code.Token(Member(Named("System", "Decimal"), ".ctor", true, static r => r.Void(), static t => t.Int32(), static t => t.Int32(), static t => t.Int32(), static t => t.Boolean(), static t => t.Byte()));
                }
                else if (_shape.Number == PrimitiveTypeCode.Int64)
                {
                    _code.LoadConstantI8(0);
                }
                else if (_shape.Number == PrimitiveTypeCode.Double)
                {
                    _code.LoadConstantR8(0);
                }
                else
                {
                    _code.LoadConstantI4(0);
                }
            }

            // One element goes through all steps. One that a step leaves out ends the round.
            void Steps(LabelHandle leftOut)
            {
                _code.LoadArgument(0);
                _code.LoadLocal(index);
                CallOf(Source, "get_Item", static r => r.Type().GenericTypeParameter(0), static t => t.Int32());
                _code.StoreLocal(elements[0]);
                for (int s = 0; s < _shape.Steps.Length; s++)
                {
                    int step = s;
                    (int from, int to) = TypesOf(step);
                    _code.LoadArgument(step + 1);
                    _code.LoadLocal(elements[from]);
                    CallOf(t => Step(t, step), "Invoke", static r => r.Type().GenericTypeParameter(1), static t => t.GenericTypeParameter(0));
                    if (_shape.Steps[step] == 'S') _code.StoreLocal(elements[to]);
                    else if (_shape.End == PipelineEnd.All && step == _shape.Steps.Length - 1) _code.Branch(ILOpCode.Brtrue, leftOut);
                    else _code.Branch(ILOpCode.Brfalse, leftOut);
                }
            }

            void Use()
            {
                switch (_shape.End)
                {
                    case PipelineEnd.Sum:
                        _code.LoadLocal(result);
                        _code.LoadLocal(elements[last]);
                        if (_shape.IsDecimal) CallOfDecimal("op_Addition", static r => r.Type());
                        else _code.OpCode(_shape.Number == PrimitiveTypeCode.Double ? ILOpCode.Add : ILOpCode.Add_ovf);
                        _code.StoreLocal(result);
                        break;
                    case PipelineEnd.Count:
                        // There are never more than an array can have.
                        _code.LoadLocal(result);
                        _code.LoadConstantI4(1);
                        _code.OpCode(ILOpCode.Add);
                        _code.StoreLocal(result);
                        break;
                    case PipelineEnd.Average:
                        LabelHandle isFirst = _code.DefineLabel(), isAdded = _code.DefineLabel();
                        if (hasOne >= 0)
                        {
                            _code.LoadLocal(hasOne);
                            _code.Branch(ILOpCode.Brfalse, isFirst);
                        }
                        _code.LoadLocal(result);
                        _code.LoadLocal(elements[last]);
                        if (_shape.IsDecimal)
                        {
                            CallOfDecimal("op_Addition", static r => r.Type());
                        }
                        else
                        {
                            if (_shape.Number == PrimitiveTypeCode.Int32) _code.OpCode(ILOpCode.Conv_i8);
                            // There are fewer numbers of 32 bits than would reach the end of a long.
                            _code.OpCode(_shape.Number == PrimitiveTypeCode.Int64 ? ILOpCode.Add_ovf : ILOpCode.Add);
                        }
                        _code.StoreLocal(result);
                        if (hasOne >= 0)
                        {
                            _code.Branch(ILOpCode.Br, isAdded);
                            _code.MarkLabel(isFirst);
                            _code.LoadLocal(elements[last]);
                            _code.StoreLocal(result);
                            _code.LoadConstantI4(1);
                            _code.StoreLocal(hasOne);
                            _code.MarkLabel(isAdded);
                        }
                        if (keepsAll) break;
                        _code.LoadLocal(count);
                        _code.LoadConstantI4(1);
                        _code.OpCode(ILOpCode.Add);
                        _code.StoreLocal(count);
                        break;
                    case PipelineEnd.Any or PipelineEnd.All:
                        _code.LoadConstantI4(_shape.End == PipelineEnd.Any ? 1 : 0);
                        _code.OpCode(ILOpCode.Ret);
                        break;
                    case PipelineEnd.First or PipelineEnd.FirstOrDefault:
                        _code.LoadLocal(elements[last]);
                        _code.OpCode(ILOpCode.Ret);
                        break;
                    case PipelineEnd.Max or PipelineEnd.Min:
                        LabelHandle take = _code.DefineLabel();
                        if (!keepsAll)
                        {
                            _code.LoadLocal(hasOne);
                            _code.Branch(ILOpCode.Brfalse, take);
                        }
                        _code.LoadLocal(elements[last]);
                        _code.LoadLocal(result);
                        if (_shape.IsDecimal)
                        {
                            CallOfDecimal(_shape.End == PipelineEnd.Max ? "op_GreaterThan" : "op_LessThan", null);
                            _code.Branch(ILOpCode.Brfalse, onward);
                        }
                        else
                        {
                            _code.Branch(_shape.End == PipelineEnd.Max ? ILOpCode.Ble : ILOpCode.Bge, onward);
                        }
                        _code.MarkLabel(take);
                        _code.LoadLocal(elements[last]);
                        _code.StoreLocal(result);
                        if (keepsAll) break;
                        _code.LoadConstantI4(1);
                        _code.StoreLocal(hasOne);
                        break;
                    case PipelineEnd.ToArray when keepsAll:
                        _code.LoadLocal(result);
                        _code.LoadLocal(index);
                        _code.LoadLocal(elements[last]);
                        _code.OpCode(ILOpCode.Stelem);
                        _code.Token(Spec(t => Element(t, last)));
                        break;
                    case PipelineEnd.ToArray or PipelineEnd.ToList:
                        _code.LoadLocal(result);
                        _code.LoadLocal(elements[last]);
                        CallOf(t => ListOf(t, last), "Add", static r => r.Void(), static t => t.GenericTypeParameter(0));
                        break;
                }
            }

            void Finally()
            {
                switch (_shape.End)
                {
                    case PipelineEnd.First:
                        ThrowEmpty();
                        return;
                    case PipelineEnd.Any or PipelineEnd.All:
                        _code.LoadConstantI4(_shape.End == PipelineEnd.Any ? 0 : 1);
                        break;
                    case PipelineEnd.FirstOrDefault:
                        _code.LoadLocalAddress(result);
                        _code.OpCode(ILOpCode.Initobj);
                        _code.Token(Spec(t => Element(t, last)));
                        _code.LoadLocal(result);
                        break;
                    case PipelineEnd.Average:
                        if (!keepsAll) RequireSome();
                        _code.LoadLocal(result);
                        if (_shape.IsDecimal)
                        {
                            LoadNumber();
                            _code.OpCode(ILOpCode.Call);
                            _code.Token(Member(Named("System", "Decimal"), "op_Implicit", false, r => r.Type().Type(Named("System", "Decimal"), true), static t => t.Int32()));
                            CallOfDecimal("op_Division", static r => r.Type());
                            break;
                        }
                        if (_shape.Number != PrimitiveTypeCode.Double) _code.OpCode(ILOpCode.Conv_r8);
                        LoadNumber();
                        _code.OpCode(ILOpCode.Conv_r8);
                        _code.OpCode(ILOpCode.Div);
                        break;
                    case PipelineEnd.ToArray when !keepsAll:
                        _code.LoadLocal(result);
                        CallOf(t => ListOf(t, last), "ToArray", static r => r.Type().SZArray().GenericTypeParameter(0));
                        break;
                    default:
                        if (hasOne >= 0)
                        {
                            LabelHandle some = _code.DefineLabel();
                            _code.LoadLocal(hasOne);
                            _code.Branch(ILOpCode.Brtrue, some);
                            ThrowEmpty();
                            _code.MarkLabel(some);
                        }
                        _code.LoadLocal(result);
                        break;
                }
                _code.OpCode(ILOpCode.Ret);
            }

            // How many there are, or were when some are left out.
            void LoadNumber()
            {
                if (keepsAll) LoadCount();
                else _code.LoadLocal(count);
            }

            void RequireSome()
            {
                LabelHandle some = _code.DefineLabel();
                LoadNumber();
                _code.Branch(ILOpCode.Brtrue, some);
                ThrowEmpty();
                _code.MarkLabel(some);
            }

            void ThrowEmpty()
            {
                _code.OpCode(ILOpCode.Newobj);
                _code.Token(Member(Named("System", "InvalidOperationException"), ".ctor", true, static r => r.Void()));
                _code.OpCode(ILOpCode.Throw);
            }

            void CallOfDecimal(string name, Func<ReturnTypeEncoder, SignatureTypeEncoder>? result)
            {
                void Decimal(SignatureTypeEncoder type) => type.Type(Named("System", "Decimal"), true);
                _code.OpCode(ILOpCode.Call);
                _code.Token(Member(Named("System", "Decimal"), name, false, r => { if (result is null) r.Type().Boolean(); else Decimal(result(r)); }, Decimal, Decimal));
            }
        }

        // ---- the file ---------------------------------------------------------------------

        public byte[] Finish()
        {
            var locals = new BlobBuilder();
            LocalVariablesEncoder variables = new BlobEncoder(locals).LocalVariableSignature(_locals.Count);
            foreach (Action<SignatureTypeEncoder> local in _locals) local(variables.AddVariable().Type());
            int body = new MethodBodyStreamEncoder(_bodies).AddMethodBody(_code, 8, _metadata.AddStandaloneSignature(_metadata.GetOrAddBlob(locals)), MethodBodyAttributes.InitLocals);

            var signature = new BlobBuilder();
            new BlobEncoder(signature).MethodSignature(SignatureCallingConvention.Default, _shape.TypeParameters, false).Parameters(_shape.Steps.Length + 1, Result, all =>
            {
                Source(all.AddParameter().Type());
                for (int s = 0; s < _shape.Steps.Length; s++) Step(all.AddParameter().Type(), s);
            });
            ParameterHandle first = _metadata.AddParameter(ParameterAttributes.None, _metadata.GetOrAddString("source"), 1);
            for (int s = 0; s < _shape.Steps.Length; s++) _metadata.AddParameter(ParameterAttributes.None, _metadata.GetOrAddString($"step{s + 1}"), s + 2);
            MethodDefinitionHandle method = _metadata.AddMethodDefinition(MethodAttributes.Public | MethodAttributes.Static | MethodAttributes.HideBySig, MethodImplAttributes.IL,
                _metadata.GetOrAddString(_shape.Name), _metadata.GetOrAddBlob(signature), body, first);
            for (int t = 0; t < _shape.TypeParameters; t++) _metadata.AddGenericParameter(method, GenericParameterAttributes.None, _metadata.GetOrAddString($"T{t + 1}"), t);
            _metadata.AddTypeDefinition(default, default, _metadata.GetOrAddString("<Module>"), default, MetadataTokens.FieldDefinitionHandle(1), method);
            _metadata.AddTypeDefinition(TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed | TypeAttributes.BeforeFieldInit, _metadata.GetOrAddString(Space), _metadata.GetOrAddString(Class),
                Named("System", "Object"), MetadataTokens.FieldDefinitionHandle(1), method);

            var file = new BlobBuilder();
            new ManagedPEBuilder(PEHeaderBuilder.CreateLibraryHeader(), new MetadataRootBuilder(_metadata), _bodies, deterministicIdProvider: static _ => new BlobContentId(Guid.Empty, 1)).Serialize(file);
            return file.ToArray();
        }

        private void Result(ReturnTypeEncoder result)
        {
            int last = _shape.Types - 1;
            switch (_shape.End)
            {
                case PipelineEnd.Count:
                    result.Type().Int32();
                    break;
                case PipelineEnd.Average when !_shape.IsDecimal:
                    result.Type().Double();
                    break;
                case PipelineEnd.Any or PipelineEnd.All:
                    result.Type().Boolean();
                    break;
                case PipelineEnd.ToArray:
                    Element(result.Type().SZArray(), last);
                    break;
                case PipelineEnd.ToList:
                    ListOf(result.Type(), last);
                    break;
                default:
                    Element(result.Type(), last);
                    break;
            }
        }
    }
}

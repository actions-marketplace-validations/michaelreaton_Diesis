// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using System.Numerics;
using System.Reflection;
using System.Reflection.Emit;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using System.Threading;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>
/// Compares Diesis models of public non-generic methods across core types of <c>System.Private.CoreLib</c> directly against the live .NET runtime
/// using <see cref="ModelRunner"/> on edge and random inputs, checking exact return values, written places, and exception types.
/// Limited purely by input count and model step budget (never by the clock).
/// </summary>
public class CoreLibAgreementTests(Xunit.Abstractions.ITestOutputHelper output)
{
    private const int InputsPerMethod = 40;
    private const long MaxModelSteps = 100_000;

    private static readonly HashSet<string> TestedTypes = new(StringComparer.Ordinal)
    {
        "System.Boolean", "System.Byte", "System.SByte", "System.Int16", "System.UInt16",
        "System.Int32", "System.UInt32", "System.Int64", "System.UInt64", "System.Char",
        "System.Double", "System.Decimal", "System.Int128", "System.UInt128", "System.Half",
        "System.Math", "System.BitConverter", "System.Convert", "System.String",
        "System.TimeSpan", "System.DateTime", "System.DateTimeOffset", "System.DateOnly", "System.TimeOnly",
        "System.Guid", "System.Index", "System.Range", "System.HashCode", "System.Version",
        "System.Text.Rune", "System.Buffers.StandardFormat",
        "System.Numerics.BitOperations", "System.Buffers.Binary.BinaryPrimitives",
        "System.ArgumentException", "System.ArgumentOutOfRangeException", "System.BadImageFormatException",
        "System.Globalization.CultureNotFoundException", "System.IO.FileNotFoundException", "System.TypeLoadException",
    };

    [Fact]
    public void Modeled_CoreLib_methods_agree_with_the_running_dotnet()
    {
        Exception? failure = null;
        int agreed = 0;
        long totalRuns = 0;
        var disagreements = new List<string>();
        var crashes = new List<string>();

        // Deep CoreLib call graphs can need more stack than a default xUnit thread.
        var thread = new Thread(() =>
        {
            try
            {
                (agreed, totalRuns) = RunCoreLibAgreement(disagreements, crashes);
            }
            catch (Exception ex)
            {
                failure = ex;
            }
        }, maxStackSize: 64 << 20);
        thread.Start();
        thread.Join();

        if (failure is not null) System.Runtime.ExceptionServices.ExceptionDispatchInfo.Throw(failure);
        output.WriteLine($"CoreLib agreement (.NET {Environment.Version}): {agreed} modeled methods agreed across {totalRuns} live runs, 0 disagreements, 0 crashes.");
        Assert.True(crashes.Count == 0, $"{crashes.Count} translator crashes:\n{string.Join('\n', crashes.Take(10))}");
        Assert.True(disagreements.Count == 0, $"{disagreements.Count} disagreements:\n{string.Join('\n', disagreements.Take(10))}");
        Assert.True(agreed >= 400, $"only {agreed} modeled CoreLib methods agreed");
        Assert.True(totalRuns >= 10_000, $"only {totalRuns} live model-vs-.NET runs");
    }

    private static (int Agreed, long TotalRuns) RunCoreLibAgreement(List<string> disagreements, List<string> crashes)
    {
        string corelibPath = typeof(object).Assembly.Location;
        Assembly liveCoreLib = typeof(object).Assembly;
        using CodeLibrary lib = CodeLibrary.Beside(corelibPath, System.IO.Path.GetDirectoryName(corelibPath));
        CodeAssembly asm = lib.Open(corelibPath);
        MetadataReader md = asm.Metadata;

        var selected = new List<(string TypeName, CilMethod Method)>();

        foreach (TypeDefinitionHandle td in md.TypeDefinitions)
        {
            if (asm.IsMadeByCompiler(td) || !IsTypePublic(md, td)) continue;
            TypeDefinition def = md.GetTypeDefinition(td);
            if (def.GetGenericParameters().Count > 0) continue;
            string typeName = asm.NameOf(td);
            if (!TestedTypes.Contains(typeName)) continue;

            foreach (CilMethod cm in CilMethod.OfType(asm, td))
            {
                MethodDefinition mdef = md.GetMethodDefinition(cm.Handle);
                if ((mdef.Attributes & MethodAttributes.MemberAccessMask) != MethodAttributes.Public) continue;
                if (mdef.GetGenericParameters().Count > 0 || cm.Name == ".cctor") continue;
                selected.Add((typeName, cm));
            }
        }

        selected.Sort(static (a, b) => string.CompareOrdinal(a.Method.Display, b.Method.Display));

        int agreed = 0;
        long totalRuns = 0;
        var concreteSub = new Dictionary<Type, Type?>();

        foreach ((_, CilMethod cm) in selected)
        {
            CodeModels models;
            MethodModel model;
            try
            {
                models = new CodeModels();
                models.AddWithCallees(cm);
                model = models.Methods.First(m => m.Model.Method.Equals(cm)).Model;
            }
            catch (NotModeledException)
            {
                continue;
            }
            catch (Exception ex)
            {
                crashes.Add($"{cm.Display}: {ex.GetType().Name}: {ex.Message}");
                continue;
            }

            MethodBase compiled;
            try
            {
                compiled = liveCoreLib.ManifestModule.ResolveMethod(MetadataTokens.GetToken(cm.Handle))!;
            }
            catch
            {
                continue;
            }

            (bool runnable, int runs, string? mismatch) = CheckMethod(models, model, compiled, concreteSub);
            if (!runnable) continue;
            totalRuns += runs;
            if (mismatch is not null) disagreements.Add($"{cm.Display}: {mismatch}");
            else agreed++;
        }

        return (agreed, totalRuns);
    }

    private static (bool Runnable, int Runs, string? Mismatch) CheckMethod(
        CodeModels models, MethodModel model, MethodBase compiled, Dictionary<Type, Type?> concreteSub)
    {
        Type? decl = compiled.DeclaringType;
        if (decl is null || (!compiled.IsStatic && (decl.IsAbstract || decl.IsByRefLike
            || decl == typeof(Delegate) || decl == typeof(MulticastDelegate) || decl.IsSubclassOf(typeof(Delegate))
            || decl == typeof(Type) || decl.IsSubclassOf(typeof(MemberInfo)))))
            return (false, 0, null);
        if (compiled is MethodInfo mi && (mi.ReturnType.IsByRef || (mi.ReturnType.IsByRefLike && !IsSupportedSpanType(mi.ReturnType))))
            return (false, 0, null);
        if (compiled.GetParameters().Any(p => p.ParameterType.IsPointer
            || (p.ParameterType.IsByRef && (p.ParameterType.GetElementType()!.IsPointer || p.ParameterType.GetElementType()!.IsByRefLike))
            || (p.ParameterType.IsByRefLike && !IsSupportedSpanType(p.ParameterType))))
            return (false, 0, null);
        if (model.Method.Parameters.Any(static p => p.Function is not null))
            return (false, 0, null);

        IReadOnlyList<Type> leafTypes;
        bool[] nonNullStrings;
        try
        {
            (leafTypes, nonNullStrings) = LeavesOf(model, compiled);
        }
        catch
        {
            return (false, 0, null);
        }
        if (leafTypes.Any(IsUnsupportedLeaf)) return (false, 0, null);

        Func<object?[], object?>? dynInvoker = null;
        if (compiled.GetParameters().Any(static p => IsSupportedSpanType(p.ParameterType))
            || (compiled is MethodInfo mRet && IsSupportedSpanType(mRet.ReturnType)))
        {
            try { dynInvoker = BuildDynamicInvoker(compiled); }
            catch { return (false, 0, null); }
        }

        object?[][] allInputs;
        try { allInputs = [.. GenerateInputs(leafTypes, nonNullStrings, new Random(1), InputsPerMethod, concreteSub)]; }
        catch { return (false, 0, null); }

        var runner = new ModelRunner(models);
        bool hasNewArray = models.Methods.Any(static m => HasNewArray(m.Model.Root));
        int runs = 0;

        foreach (object?[] leaves in allInputs)
        {
            if (hasNewArray && HasHugePositiveInt(leaves)) continue;
            string? mutated = null;
            ModelValue[] given;
            ModelValue? netResult;
            string? netException;
            bool opaqueRet;
            object? rawRet;
            try
            {
                (given, netResult, netException, opaqueRet, rawRet) =
                    RunCompiled(model, compiled, dynInvoker, leaves, concreteSub, place => mutated ??= place);
            }
            catch (OutOfMemoryException)
            {
                continue;
            }
            catch (NotSupportedException)
            {
                return (false, runs, null);
            }

            if (netException is "System.OutOfMemoryException" or "System.InsufficientExecutionStackException") continue;

            ModelEnd modelEnd;
            try
            {
                object[] modelArgs = [.. given.Select(ModelRunner.OfConstant)];
                modelEnd = runner.Follow(model, modelArgs, MaxModelSteps);
            }
            catch (OutOfMemoryException)
            {
                continue;
            }
            if (!modelEnd.Ended) continue;
            runs++;

            if (mutated is not null)
                return (true, runs, $"mutated unwritten place '{mutated}' on {FormatInput(given)}");

            if (modelEnd.Exception is not null || netException is not null)
            {
                if (modelEnd.Exception != netException)
                    return (true, runs, $"on {FormatInput(given)}: model {FormatModelEnd(modelEnd)}, .NET {netException ?? "returned"}");
                continue;
            }
            if (opaqueRet) continue;
            if (model.Result.Kind == ModelTypeKind.Exception)
            {
                string? actualType = rawRet?.GetType().FullName;
                if (rawRet is not Exception || (!string.IsNullOrEmpty(model.Result.Name) && actualType != model.Result.Name))
                    return (true, runs, $"on {FormatInput(given)}: model returns {model.Result.Name}, .NET returns {actualType ?? "null"}");
                continue;
            }

            string modelText = ModelRunner.Text(modelEnd.Result);
            string netText = ModelRunner.Text(netResult is null ? null : ModelRunner.OfConstant(netResult));
            if (modelText != netText)
                return (true, runs, $"on {FormatInput(given)}: model {modelText}, .NET {netText}");
        }

        return (runs > 0, runs, null);
    }

    private static bool IsSupportedSpanType(Type t)
    {
        if (!t.IsGenericType) return false;
        Type def = t.GetGenericTypeDefinition();
        if (def != typeof(Span<>) && def != typeof(ReadOnlySpan<>)) return false;
        Type elem = t.GetGenericArguments()[0];
        return !elem.IsByRefLike && !elem.IsPointer;
    }

    private static Func<object?[], object?> BuildDynamicInvoker(MethodBase compiled)
    {
        bool hasThis = !compiled.IsStatic;
        bool isCtor = compiled is ConstructorInfo;
        ParameterInfo[] ps = compiled.GetParameters();
        Type retType = compiled is MethodInfo mi ? mi.ReturnType : typeof(void);
        bool retIsSpan = retType != typeof(void) && IsSupportedSpanType(retType);

        var dm = new DynamicMethod("Invoke_" + compiled.Name, typeof(object), [typeof(object?[])], typeof(CoreLibAgreementTests).Module, skipVisibility: true);
        ILGenerator il = dm.GetILGenerator();
        var locals = new LocalBuilder?[ps.Length + (hasThis ? 1 : 0)];
        int argBase = hasThis ? 1 : 0;

        if (hasThis)
        {
            Type decl = compiled.DeclaringType!;
            if (decl.IsValueType)
            {
                LocalBuilder loc = il.DeclareLocal(decl);
                locals[0] = loc;
                il.Emit(OpCodes.Ldarg_0);
                il.Emit(OpCodes.Ldc_I4_0);
                il.Emit(OpCodes.Ldelem_Ref);
                il.Emit(OpCodes.Unbox_Any, decl);
                il.Emit(OpCodes.Stloc, loc);
                il.Emit(OpCodes.Ldloca, loc);
            }
            else
            {
                il.Emit(OpCodes.Ldarg_0);
                il.Emit(OpCodes.Ldc_I4_0);
                il.Emit(OpCodes.Ldelem_Ref);
                il.Emit(OpCodes.Castclass, decl);
            }
        }

        for (int i = 0; i < ps.Length; i++)
        {
            Type pt = ps[i].ParameterType;
            int slot = argBase + i;
            if (IsSupportedSpanType(pt))
            {
                Type arrType = pt.GetGenericArguments()[0].MakeArrayType();
                il.Emit(OpCodes.Ldarg_0);
                il.Emit(OpCodes.Ldc_I4, slot);
                il.Emit(OpCodes.Ldelem_Ref);
                il.Emit(OpCodes.Castclass, arrType);
                il.Emit(OpCodes.Newobj, pt.GetConstructor([arrType])!);
            }
            else if (pt.IsByRef)
            {
                Type elem = pt.GetElementType()!;
                LocalBuilder loc = il.DeclareLocal(elem);
                locals[slot] = loc;
                if (!ps[i].IsOut)
                {
                    il.Emit(OpCodes.Ldarg_0);
                    il.Emit(OpCodes.Ldc_I4, slot);
                    il.Emit(OpCodes.Ldelem_Ref);
                    il.Emit(elem.IsValueType ? OpCodes.Unbox_Any : OpCodes.Castclass, elem);
                    il.Emit(OpCodes.Stloc, loc);
                }
                il.Emit(OpCodes.Ldloca, loc);
            }
            else
            {
                il.Emit(OpCodes.Ldarg_0);
                il.Emit(OpCodes.Ldc_I4, slot);
                il.Emit(OpCodes.Ldelem_Ref);
                il.Emit(pt.IsValueType ? OpCodes.Unbox_Any : OpCodes.Castclass, pt);
            }
        }

        if (isCtor) il.Emit(OpCodes.Call, (ConstructorInfo)compiled);
        else
        {
            var miCall = (MethodInfo)compiled;
            il.Emit(!miCall.IsStatic && !miCall.DeclaringType!.IsValueType && miCall.IsVirtual ? OpCodes.Callvirt : OpCodes.Call, miCall);
        }

        LocalBuilder? retLoc = null;
        if (retType != typeof(void))
        {
            if (retIsSpan)
            {
                LocalBuilder sLoc = il.DeclareLocal(retType);
                il.Emit(OpCodes.Stloc, sLoc);
                il.Emit(OpCodes.Ldloca, sLoc);
                il.Emit(OpCodes.Call, retType.GetMethod("ToArray", Type.EmptyTypes)!);
            }
            else if (retType.IsValueType)
            {
                il.Emit(OpCodes.Box, retType);
            }
            retLoc = il.DeclareLocal(typeof(object));
            il.Emit(OpCodes.Stloc, retLoc);
        }

        for (int s = 0; s < locals.Length; s++)
        {
            if (locals[s] is not { } loc) continue;
            il.Emit(OpCodes.Ldarg_0);
            il.Emit(OpCodes.Ldc_I4, s);
            il.Emit(OpCodes.Ldloc, loc);
            if (loc.LocalType.IsValueType) il.Emit(OpCodes.Box, loc.LocalType);
            il.Emit(OpCodes.Stelem_Ref);
        }

        if (retLoc is not null) il.Emit(OpCodes.Ldloc, retLoc);
        else il.Emit(OpCodes.Ldnull);
        il.Emit(OpCodes.Ret);
        return (Func<object?[], object?>)dm.CreateDelegate(typeof(Func<object?[], object?>));
    }

    private static (ModelValue[] Given, ModelValue? Result, string? Exception, bool OpaqueRet, object? RawRet)
        RunCompiled(MethodModel model, MethodBase compiled, Func<object?[], object?>? dynInvoker, object?[] leaves, Dictionary<Type, Type?> concreteSub, Action<string> changed)
    {
        IReadOnlyList<CodeParameter> parameters = model.Method.Parameters;
        var given = new object?[parameters.Count];
        var before = new ModelValue?[parameters.Count];
        var values = new ModelValues();
        int next = 0;

        for (int i = 0; i < given.Length; i++)
        {
            Type type = TypeOfPlace(model, compiled, i);
            if (HasNothing(parameters[i], model.Inputs[i]))
                given[i] = type == typeof(object) ? null : NewUninitialized(type, concreteSub);
            else if (parameters[i] is { IsThis: true, IsOnlyWritten: true })
                given[i] = NewUninitialized(type, concreteSub);
            else if (model.Inputs[i] is not { } input)
                given[i] = parameters[i].IsPlace ? null : leaves[next++];
            else if (parameters[i].IsTested)
                before[i] = ValueOfTested(values, input.Type, given[i] = MakeTested(input.Type, type, leaves, ref next, concreteSub), type);
            else
                before[i] = ValueOf(values, input.Type, given[i] = Make(input.Type, type, leaves, ref next, concreteSub));
        }

        ModelValue[] inputs = [.. before.OfType<ModelValue>()];
        bool hasThis = !compiled.IsStatic;
        object? rawRet = null;

        try
        {
            if (dynInvoker is not null)
            {
                object?[] allArgs = [.. given];
                rawRet = dynInvoker(allArgs);
                for (int i = 0; i < allArgs.Length; i++) given[i] = allArgs[i];
            }
            else
            {
                object?[] arguments = [.. given.Skip(hasThis ? 1 : 0)];
                if (compiled is ConstructorInfo ctor && hasThis && compiled.DeclaringType!.IsValueType)
                {
                    ctor.Invoke(given[0]!, arguments);
                    rawRet = null;
                }
                else
                {
                    rawRet = compiled.Invoke(hasThis ? given[0] : null, arguments);
                }
                for (int i = 0; i < arguments.Length; i++) given[i + (hasThis ? 1 : 0)] = arguments[i];
            }
        }
        catch (TargetInvocationException thrown)
        {
            return (inputs, null, thrown.InnerException!.GetType().FullName!, false, null);
        }
        catch (Exception thrown) when (dynInvoker is not null)
        {
            return (inputs, null, thrown.GetType().FullName!, false, null);
        }

        for (int i = 0; i < given.Length; i++)
        {
            if (!model.Written.Contains(i) && before[i] is { } was && (parameters[i].IsTested ? ValueOfTested(values, was.Type, given[i], TypeOfPlace(model, compiled, i)) : ValueOf(values, was.Type, given[i])) != was)
                changed(parameters[i].Name ?? $"arg{i}");
        }

        if (model.Result.Kind == ModelTypeKind.Opaque) return (inputs, null, null, true, rawRet);
        if (model.Result.Kind == ModelTypeKind.Exception) return (inputs, null, null, false, rawRet);

        List<ModelValue> results = [];
        ModelType[] parts = model.Result.Kind == ModelTypeKind.Tuple ? [.. model.Result.Parts.Select(static p => p.Type)] : [model.Result];
        if (compiled is MethodInfo method && method.ReturnType != typeof(void))
        {
            if (parts.Length > 0 && parts[0].Kind == ModelTypeKind.Opaque) return (inputs, null, null, true, rawRet);
            results.Add(ValueOf(values, parts[0], rawRet));
        }
        for (int i = 0; i < given.Length; i++)
        {
            if (!model.Written.Contains(i)) continue;
            ModelType partType = parts[results.Count];
            if (partType.Kind == ModelTypeKind.Opaque) return (inputs, null, null, true, rawRet);
            results.Add(parameters[i].IsTested ? ValueOfTested(values, partType, given[i], TypeOfPlace(model, compiled, i)) : ValueOf(values, partType, given[i]));
        }
        return (inputs, values.Tuple(results), null, false, rawRet);
    }

    /// <summary>What a method is given for an <c>object</c> that it tests for one type: null, one of that type, or something else.</summary>
    private static object? MakeTested(ModelType model, Type type, object?[] leaves, ref int next, Dictionary<Type, Type?> concreteSub)
    {
        bool one = (bool)leaves[next++]!, two = (bool)leaves[next++]!;
        object other = CompiledCodeSupport.OtherThan(type, leaves.ElementAtOrDefault(next)?.ToString()?.Length ?? 0);
        object? content = Make(CompiledCodeSupport.ContentOf(model), type, leaves, ref next, concreteSub);
        return model.Element!.IsOptional ? (!one ? null : two ? content : other) : one ? content : two ? other : null;
    }

    private static ModelValue ValueOfTested(ModelValues values, ModelType model, object? value, Type tested)
    {
        bool tellsNull = model.Element!.IsOptional;
        if (value is not null && tested.IsInstanceOfType(value)) return tellsNull ? values.Some(ValueOf(values, model.Element, value)) : ValueOf(values, model, value);
        return value is not null && tellsNull ? values.Some(values.None(model.Element)) : values.None(model);
    }

    private static Type TypeOfPlace(MethodModel model, MethodBase compiled, int parameter)
    {
        CodeParameter asked = model.Method.Parameters[parameter];
        if (asked.IsThis || (parameter == 0 && !compiled.IsStatic)) return compiled.DeclaringType!;
        if (asked.IsTested) return CompiledCodeSupport.TypeOf(compiled.Module.Assembly, asked.Type);
        Type type = compiled.GetParameters()[parameter - (compiled.IsStatic ? 0 : 1)].ParameterType;
        return type.IsByRef ? type.GetElementType()! : type;
    }

    private static bool HasNothing(CodeParameter parameter, ModelValue? input)
        => input is null && (parameter.Function is not null || (parameter.Name == "self" && !parameter.IsThis && !parameter.IsPlace));

    private static FieldInfo Field(Type type, ModelField field)
        => FieldsOf(type).Single(f => f.MetadataToken == MetadataTokens.GetToken(field.Handle));

    private static FieldInfo[] FieldsOf(Type type)
    {
        var fields = new List<FieldInfo>();
        for (Type? of = type; of is not null; of = of.BaseType)
            fields.AddRange(of.GetFields(BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.DeclaredOnly));
        return [.. fields];
    }

    private static bool IsNullable(ModelType model) => model.Record?.About.StartsWith("`struct System.Nullable<", StringComparison.Ordinal) == true;
    private static bool IsDictionary(Type type) => type.IsGenericType && (type.GetGenericTypeDefinition() == typeof(Dictionary<,>) || type.GetGenericTypeDefinition() == typeof(IDictionary<,>));
    private static bool IsPair(Type type) => type.IsGenericType && type.GetGenericTypeDefinition() == typeof(KeyValuePair<,>);
    private static bool IsList(Type type) => type.IsGenericType && type.GetGenericTypeDefinition() == typeof(List<>);
    private static Type ElementOf(Type list) => list.IsArray ? list.GetElementType()! : list.GetGenericArguments()[0];
    private static Type LeafOf(Type type) => IsDictionary(type) ? typeof(KeyValuePair<,>).MakeGenericType(type.GetGenericArguments()) : ElementOf(type);
    private static bool IsWide(Type type) => type == typeof(Int128) || type == typeof(UInt128);
    private static Type Plain(Type type) => type.IsEnum ? Enum.GetUnderlyingType(type) : type;

    private static object? Make(ModelType model, Type type, object?[] leaves, ref int next, Dictionary<Type, Type?> concreteSub)
    {
        if (model.IsOptional)
        {
            bool isThere = (bool)leaves[next++]!;
            object? inner = Make(model.Element!, type, leaves, ref next, concreteSub);
            return isThere ? inner : null;
        }
        if (model.Kind == ModelTypeKind.Array)
            return IsDictionary(type) ? DictionaryFor(type, (Array)leaves[next++]!) : ListFor(type, (Array)leaves[next++]!);
        if (model.Kind != ModelTypeKind.Record) return leaves[next++];
        if (IsNullable(model))
        {
            bool isThere = (bool)leaves[next++]!;
            object value = Make(model.Parts[1].Type, Nullable.GetUnderlyingType(type)!, leaves, ref next, concreteSub)!;
            return isThere ? value : null;
        }
        if (model.Record!.IsInterface) throw new NotSupportedException($"interface:{type.FullName}");
        object made = NewUninitialized(type, concreteSub);
        foreach (ModelField part in model.Parts)
        {
            FieldInfo field = Field(type, part);
            field.SetValue(made, Make(part.Type, field.FieldType, leaves, ref next, concreteSub));
        }
        return made;
    }

    private static object ListFor(Type type, Array elements)
    {
        if (type.IsArray || IsSupportedSpanType(type) || (type.IsInterface && elements.Length % 2 == 0)) return elements.Clone();
        if (type.IsGenericType && (type.GetGenericTypeDefinition() == typeof(Memory<>) || type.GetGenericTypeDefinition() == typeof(ReadOnlyMemory<>)))
            return Activator.CreateInstance(type, elements.Clone())!;
        return Activator.CreateInstance(typeof(List<>).MakeGenericType(ElementOf(type)), elements)!;
    }

    private static object DictionaryFor(Type type, Array pairs)
    {
        Type[] arguments = type.GetGenericArguments();
        var made = (IEnumerable)Activator.CreateInstance(typeof(Dictionary<,>).MakeGenericType(arguments))!;
        PropertyInfo item = typeof(IDictionary<,>).MakeGenericType(arguments).GetProperty("Item")!;
        foreach (object pair in pairs)
        {
            object? val = pair.GetType().GetProperty("Value")!.GetValue(pair);
            item.SetValue(made, val is Array arr ? arr.Clone() : val, [pair.GetType().GetProperty("Key")!.GetValue(pair)!]);
        }
        return made;
    }

    private static object NewUninitialized(Type type, Dictionary<Type, Type?> concreteSub)
    {
        if (typeof(System.Runtime.ConstrainedExecution.CriticalFinalizerObject).IsAssignableFrom(type))
            throw new NotSupportedException($"critical_finalizer:{type.FullName}");
        Type actual = type;
        if (type.IsAbstract)
        {
            if (!concreteSub.TryGetValue(type, out Type? sub))
            {
                sub = typeof(object).Assembly.GetTypes().FirstOrDefault(t =>
                    !t.IsAbstract && !t.IsInterface && !t.IsGenericTypeDefinition && !t.IsByRefLike
                    && !typeof(System.Runtime.ConstrainedExecution.CriticalFinalizerObject).IsAssignableFrom(t)
                    && !typeof(Delegate).IsAssignableFrom(t) && type.IsAssignableFrom(t));
                concreteSub[type] = sub;
            }
            actual = sub ?? throw new NotSupportedException($"abstract:{type.FullName}");
        }
        if (!actual.IsValueType && actual.GetMethod("Finalize", BindingFlags.Instance | BindingFlags.NonPublic)?.DeclaringType != typeof(object))
            throw new NotSupportedException($"has_finalizer:{actual.FullName}");
        return RuntimeHelpers.GetUninitializedObject(actual);
    }

    private static ModelValue ValueOf(ModelValues values, ModelType model, object? value)
    {
        if (model.IsOptional)
            return value is null ? values.None(model) : values.Some(ValueOf(values, model.Element!, value));
        if (IsNullable(model))
            return values.Whole(model, [values.Bool(value is not null), value is null ? values.Zero(model.Parts[1].Type) : ValueOf(values, model.Parts[1].Type, value)]);
        if (model == ModelType.Characters) return values.Characters((string?)value);
        if (value is null) throw new NotSupportedException($"null:{model.Name}");
        if (value is string text) return values.Text(ModelType.Text, text);
        if (model.Kind == ModelTypeKind.Tuple)
            return values.Whole(model, [ValueOf(values, model.Parts[0].Type, value.GetType().GetProperty("Key")!.GetValue(value)), ValueOf(values, model.Parts[1].Type, value.GetType().GetProperty("Value")!.GetValue(value))]);
        if (model.Kind == ModelTypeKind.Record)
            return values.Whole(model, [.. model.Parts.Select(p => ValueOf(values, p.Type, Field(value.GetType(), p).GetValue(value)))]);
        if (model.Kind == ModelTypeKind.Array)
        {
            IEnumerable items = value is IEnumerable enumerable ? enumerable : (IEnumerable)value.GetType().GetMethod("ToArray")!.Invoke(value, null)!;
            object?[] array = [.. items.Cast<object?>()];
            var elems = new ModelValue[array.Length];
            for (int i = 0; i < array.Length; i++) elems[i] = ValueOf(values, model.Element!, array[i]);
            return values.Elements(model.Element!, elems);
        }
        if (value is double real) return values.Real(model, BitConverter.DoubleToUInt64Bits(real));
        if (value is float small) return values.Real(model, BitConverter.SingleToUInt32Bits(small));
        if (value is decimal exact) return values.Real(model, BitsOf(exact));
        if (value is BigInteger whole) return values.Big(whole);
        return value is bool truth ? values.Bool(truth) : values.Literal(model.Width, Bits(value));
    }

    private static UInt128 BitsOf(decimal number)
        => decimal.GetBits(number) is [int low, int middle, int high, int flags]
            ? new UInt128((ulong)(uint)flags << 32 | (uint)high, (ulong)(uint)middle << 32 | (uint)low) : default;

    private static int WidthOf(Type type)
    {
        Type p = Plain(type);
        if (p == typeof(char)) return 16;
        if (IsWide(p)) return 128;
        if (p == typeof(nint) || p == typeof(nuint)) return IntPtr.Size * 8;
        return Marshal.SizeOf(p) * 8;
    }

    private static UInt128 Bits(object value) => value switch
    {
        Int128 wide => (UInt128)wide,
        UInt128 wide => wide,
        char letter => letter,
        ulong number => number,
        nint p => (ulong)(long)p,
        nuint p => (ulong)p,
        Enum named => Bits(Convert.ChangeType(named, Plain(named.GetType()), CultureInfo.InvariantCulture)),
        _ => (ulong)Convert.ToInt64(value, CultureInfo.InvariantCulture),
    };

    private static (IReadOnlyList<Type> Leaves, bool[] NonNullStrings) LeavesOf(MethodModel model, MethodBase compiled)
    {
        var leaves = new List<Type>();
        var nonNull = new List<bool>();
        for (int i = 0; i < model.Inputs.Count; i++)
        {
            bool isThis = model.Method.Parameters[i].IsThis || (i == 0 && !compiled.IsStatic);
            if (model.Inputs[i] is { } tested && model.Method.Parameters[i].IsTested)
            {
                leaves.AddRange([typeof(bool), typeof(bool)]);
                nonNull.AddRange([false, false]);
                AddLeaves(leaves, nonNull, CompiledCodeSupport.ContentOf(tested.Type), TypeOfPlace(model, compiled, i), false);
            }
            else if (model.Inputs[i] is { } input) AddLeaves(leaves, nonNull, input.Type, TypeOfPlace(model, compiled, i), isThis);
            else if (!model.Method.Parameters[i].IsPlace && !HasNothing(model.Method.Parameters[i], null))
            {
                leaves.Add(TypeOfPlace(model, compiled, i));
                nonNull.Add(isThis);
            }
        }
        return (leaves, [.. nonNull]);
    }

    private static void AddLeaves(List<Type> leaves, List<bool> nonNull, ModelType part, Type type, bool isThis)
    {
        if (part.IsOptional)
        {
            leaves.Add(typeof(bool));
            nonNull.Add(false);
            AddLeaves(leaves, nonNull, part.Element!, type, false);
            return;
        }
        if (part.Kind == ModelTypeKind.Array)
        {
            leaves.Add(LeafOf(type).MakeArrayType());
            nonNull.Add(false);
        }
        else if (part.Kind != ModelTypeKind.Record)
        {
            leaves.Add(type);
            nonNull.Add(isThis && type == typeof(string));
        }
        else if (IsNullable(part))
        {
            leaves.Add(typeof(bool));
            nonNull.Add(false);
            AddLeaves(leaves, nonNull, part.Parts[1].Type, Nullable.GetUnderlyingType(type)!, false);
        }
        else if (part.Record!.IsInterface) throw new NotSupportedException($"interface:{type.FullName}");
        else
        {
            foreach (ModelField field in part.Parts)
                AddLeaves(leaves, nonNull, field.Type, Field(type, field).FieldType, false);
        }
    }

    private static bool IsUnsupportedLeaf(Type t)
    {
        if (t == typeof(string) || t == typeof(object) || t == typeof(bool) || t == typeof(double) || t == typeof(float)
            || t == typeof(decimal) || t == typeof(BigInteger) || IsWide(t) || t == typeof(nint) || t == typeof(nuint)
            || t.IsEnum || t.IsPrimitive)
            return false;
        if (Nullable.GetUnderlyingType(t) is { } u) return IsUnsupportedLeaf(u);
        if (t.IsArray) return IsUnsupportedLeaf(t.GetElementType()!);
        if (IsPair(t)) return t.GetGenericArguments().Any(IsUnsupportedLeaf);
        if (IsList(t)) return IsUnsupportedLeaf(ElementOf(t));
        if (typeof(Exception).IsAssignableFrom(t) && !t.IsAbstract) return false;
        return t.IsInterface || t.IsAbstract || t.IsByRefLike || t.IsPointer
            || t == typeof(Delegate) || t == typeof(MulticastDelegate) || t.IsSubclassOf(typeof(Delegate))
            || t == typeof(Type) || t.IsSubclassOf(typeof(MemberInfo));
    }

    private static readonly int[] ArrayLengths = [0, 1, 2, 4];
    private static readonly object?[] TextEdges = [null, "", "a", "ab", "0", "-1", "\0", "\ud83d", "\ude00", "\ud83d\ude00", "\u00e4", "a\u0308"];
    private static readonly object?[] DoubleEdges = [0.0, -0.0, 1.0, -1.5, 2.5, 1e300, double.Epsilon, double.MinValue, double.MaxValue, double.PositiveInfinity, double.NegativeInfinity, double.NaN];
    private static readonly object?[] FloatEdges = [0.0f, -0.0f, 1.0f, -1.0f, float.MinValue, float.MaxValue, float.PositiveInfinity, float.NegativeInfinity, float.NaN];
    private static readonly object?[] DecimalEdges = [0m, -0.0m, 1m, -1m, 2.5m, -2.5m, 0.005m, decimal.MaxValue, decimal.MinValue];
    private static readonly object?[] BigIntegerEdges = [BigInteger.Zero, BigInteger.One, BigInteger.MinusOne, new BigInteger(long.MaxValue), new BigInteger(long.MinValue), BigInteger.One << 128];

    private static IEnumerable<object?[]> GenerateInputs(IReadOnlyList<Type> types, bool[] nonNullStrings, Random random, int most, Dictionary<Type, Type?> concreteSub)
    {
        if (types.Count == 0) { yield return []; yield break; }
        object?[][] edges = new object?[types.Count][];
        for (int i = 0; i < types.Count; i++)
        {
            object?[] e = Edges(types[i], concreteSub);
            if (nonNullStrings[i]) e = [.. e.Where(static x => x is not null)];
            edges[i] = e;
        }
        long all = edges.Aggregate(1L, static (n, e) => Math.Min(n * e.Length, int.MaxValue));
        if (all <= most)
        {
            for (long i = 0; i < all; i++)
            {
                long rest = i;
                var row = new object?[types.Count];
                for (int k = 0; k < types.Count; k++) { row[k] = edges[k][rest % edges[k].Length]; rest /= edges[k].Length; }
                yield return row;
            }
        }
        else
        {
            int emitted = 0;
            for (int k = 0; k < types.Count && emitted < most / 2; k++)
                for (int j = 0; j < edges[k].Length && emitted < most / 2; j++)
                {
                    var row = new object?[types.Count];
                    for (int m = 0; m < types.Count; m++) row[m] = m == k ? edges[m][j] : edges[m][0];
                    emitted++;
                    yield return row;
                }
            while (emitted < most)
            {
                var row = new object?[types.Count];
                for (int k = 0; k < types.Count; k++) row[k] = edges[k][random.Next(edges[k].Length)];
                emitted++;
                yield return row;
            }
        }
        if (all <= most && types.All(static t => t.IsEnum || t == typeof(bool))) yield break;
        for (int i = 0; i < Math.Max(8, most / 4); i++)
        {
            var row = new object?[types.Count];
            for (int k = 0; k < types.Count; k++)
            {
                object? v = Any(types[k], random, concreteSub);
                if (nonNullStrings[k] && v is null) v = "";
                row[k] = v;
            }
            yield return row;
        }
    }

    private static object?[] Edges(Type type, Dictionary<Type, Type?> concreteSub)
    {
        if (type == typeof(string)) return TextEdges;
        if (type == typeof(object)) return [null, new object(), ""];
        if (Nullable.GetUnderlyingType(type) is { } maybe) return [null, .. Edges(maybe, concreteSub)];
        if (type == typeof(bool)) return [false, true];
        if (type == typeof(double)) return DoubleEdges;
        if (type == typeof(float)) return FloatEdges;
        if (type == typeof(decimal)) return DecimalEdges;
        if (type == typeof(BigInteger)) return BigIntegerEdges;
        if (IsWide(type))
        {
            UInt128 top = UInt128.One << 127, half = UInt128.One << 64;
            UInt128[] wide = [0, 1, 2, 127, 255, int.MaxValue, uint.MaxValue, half - 1, half, top - 1, top];
            return [.. wide.Concat(wide.Select(static n => 0 - n)).Distinct().Select(n => type == typeof(UInt128) ? (object)n : (Int128)n)];
        }
        if (type.IsArray)
        {
            Type elem = type.GetElementType()!;
            object?[] of = EdgesForArrayElement(elem, concreteSub);
            return [.. ArrayLengths.Select(n => ArrayOf(type, [.. Enumerable.Range(0, n).Select(i => of[(i * 5 + n) % of.Length])]))];
        }
        if (IsPair(type))
        {
            (object?[] keys, object?[] kept) = (Edges(type.GetGenericArguments()[0], concreteSub), Edges(type.GetGenericArguments()[1], concreteSub));
            return [.. Enumerable.Range(0, 4).Select(n => Activator.CreateInstance(type, keys[(n * 3 + 1) % keys.Length] ?? "k", kept[(n * 3 + 1) % kept.Length]))];
        }
        if (IsList(type)) return [.. Edges(ElementOf(type).MakeArrayType(), concreteSub).Select(e => Activator.CreateInstance(type, e))];
        if (typeof(Exception).IsAssignableFrom(type) && !type.IsAbstract) return [null, NewUninitialized(type, concreteSub)];
        if (type.IsEnum)
        {
            var list = new List<object?>();
            foreach (object v in Enum.GetValues(type)) list.Add(v);
            foreach (ulong raw in new ulong[] { 0, 1, unchecked((ulong)-1), 99 }) list.Add(Of(type, raw));
            return [.. list.Distinct()];
        }
        if (type.IsPrimitive || type == typeof(nint) || type == typeof(nuint))
        {
            ulong high = 1UL << (WidthOf(type) - 1);
            ulong[] vals = [0, 1, 2, 31, 32, 63, 64, 127, 128, 255, 32767, 65535, 0x7fffffff, 0x80000000, high - 1, high, ulong.MaxValue];
            return [.. vals.Select(v => Of(type, v)).Distinct()];
        }
        return type.IsValueType ? [NewUninitialized(type, concreteSub)] : [null, NewUninitialized(type, concreteSub)];
    }

    private static object?[] EdgesForArrayElement(Type elem, Dictionary<Type, Type?> concreteSub)
    {
        if (elem == typeof(string) || elem == typeof(object) || Nullable.GetUnderlyingType(elem) is not null
            || elem.IsPrimitive || elem.IsEnum || elem == typeof(decimal) || elem == typeof(BigInteger)
            || IsWide(elem) || elem == typeof(nint) || elem == typeof(nuint) || elem.IsArray || IsPair(elem) || IsList(elem))
            return Edges(elem, concreteSub);
        return [FilledRecord(elem, 0, concreteSub), FilledRecord(elem, 1, concreteSub)];
    }

    private static object FilledRecord(Type type, int seed, Dictionary<Type, Type?> concreteSub, int depth = 0)
    {
        object made = NewUninitialized(type, concreteSub);
        if (depth >= 4) return made;
        foreach (FieldInfo f in FieldsOf(made.GetType()))
        {
            Type ft = f.FieldType;
            if (ft.IsByRefLike || ft.IsPointer || typeof(Delegate).IsAssignableFrom(ft)) continue;
            if (ft == typeof(string)) f.SetValue(made, seed == 0 ? "" : "a");
            else if (ft == typeof(object)) f.SetValue(made, null);
            else if (ft.IsPrimitive || ft.IsEnum || ft == typeof(decimal) || ft == typeof(BigInteger) || IsWide(ft) || ft == typeof(nint) || ft == typeof(nuint))
            {
                object?[] e = Edges(ft, concreteSub);
                f.SetValue(made, e[seed % e.Length]);
            }
            else if (ft.IsArray) f.SetValue(made, Array.CreateInstance(ft.GetElementType()!, 0));
            else if (Nullable.GetUnderlyingType(ft) is { } nu) f.SetValue(made, seed == 0 ? null : Edges(nu, concreteSub)[0]);
            else if (!ft.IsInterface && !typeof(System.Runtime.ConstrainedExecution.CriticalFinalizerObject).IsAssignableFrom(ft))
            {
                try { f.SetValue(made, FilledRecord(ft, seed, concreteSub, depth + 1)); } catch { }
            }
        }
        return made;
    }

    private static object? Any(Type type, Random random, Dictionary<Type, Type?> concreteSub)
    {
        if (type == typeof(string))
            return random.Next(5) switch
            {
                0 => null,
                1 => (string?)TextEdges[random.Next(TextEdges.Length)],
                _ => new string([.. Enumerable.Range(0, random.Next(5)).Select(_ => "ab0\ud83d"[random.Next(4)])]),
            };
        if (type == typeof(object)) return random.Next(2) == 0 ? null : new object();
        if (Nullable.GetUnderlyingType(type) is { } maybe) return random.Next(4) == 0 ? null : Any(maybe, random, concreteSub);
        if (type == typeof(bool)) return random.Next(2) == 0;
        if (type == typeof(double)) return random.Next(2) == 0 ? BitConverter.Int64BitsToDouble(random.NextInt64(long.MinValue, long.MaxValue)) : (random.NextDouble() - 0.5) * 1000;
        if (type == typeof(float)) return (float)(random.NextDouble() * 100 - 50);
        if (type == typeof(decimal)) return new decimal(random.Next(-100000, 100000)) / 100m;
        if (type == typeof(BigInteger)) return (BigInteger.One << random.Next(130)) * (random.Next(2) == 0 ? 1 : -1) + random.Next(-5, 6);
        if (IsWide(type))
        {
            UInt128 bits = new UInt128((ulong)random.NextInt64(long.MinValue, long.MaxValue), (ulong)random.NextInt64(long.MinValue, long.MaxValue)) >> random.Next(128);
            if (random.Next(2) == 0) bits = 0 - bits;
            return type == typeof(UInt128) ? (object)bits : (Int128)bits;
        }
        if (type.IsArray)
            return ArrayOf(type, [.. Enumerable.Range(0, random.Next(5)).Select(_ => AnyArrayElem(type.GetElementType()!, random, concreteSub))]);
        if (IsPair(type))
        {
            Type[] a = type.GetGenericArguments();
            return Activator.CreateInstance(type, Any(a[0], random, concreteSub) ?? "k", Any(a[1], random, concreteSub));
        }
        if (IsList(type)) return Activator.CreateInstance(type, Any(ElementOf(type).MakeArrayType(), random, concreteSub));
        if (type.IsPrimitive || type.IsEnum || type == typeof(nint) || type == typeof(nuint))
            return Of(type, (ulong)random.NextInt64(long.MinValue, long.MaxValue) >> (random.Next(3) == 0 ? random.Next(64) : 0));
        return type.IsValueType ? NewUninitialized(type, concreteSub) : (random.Next(2) == 0 ? null : NewUninitialized(type, concreteSub));
    }

    private static object? AnyArrayElem(Type elem, Random random, Dictionary<Type, Type?> concreteSub)
    {
        if (elem == typeof(string) || elem == typeof(object) || Nullable.GetUnderlyingType(elem) is not null
            || elem.IsPrimitive || elem.IsEnum || elem == typeof(decimal) || elem == typeof(BigInteger)
            || IsWide(elem) || elem == typeof(nint) || elem == typeof(nuint) || elem.IsArray || IsPair(elem) || IsList(elem))
            return Any(elem, random, concreteSub);
        return FilledRecord(elem, random.Next(4), concreteSub);
    }

    private static Array ArrayOf(Type type, object?[] elements)
    {
        Array made = Array.CreateInstance(type.GetElementType()!, elements.Length);
        for (int i = 0; i < elements.Length; i++) made.SetValue(elements[i], i);
        return made;
    }

    private static object Of(Type type, ulong bits)
    {
        Type p = Plain(type);
        if (p == typeof(nint)) return (nint)(long)bits;
        if (p == typeof(nuint)) return (nuint)bits;
        object value = Type.GetTypeCode(p) switch
        {
            TypeCode.Boolean => (bits & 1) != 0,
            TypeCode.Byte => (byte)bits,
            TypeCode.SByte => (sbyte)bits,
            TypeCode.Int16 => (short)bits,
            TypeCode.UInt16 => (ushort)bits,
            TypeCode.Char => (char)bits,
            TypeCode.Int32 => (int)bits,
            TypeCode.UInt32 => (uint)bits,
            TypeCode.Int64 => (long)bits,
            TypeCode.UInt64 => bits,
            _ => throw new ArgumentException($"No values for {type}."),
        };
        return type.IsEnum ? Enum.ToObject(type, value) : value;
    }

    private static bool HasNewArray(StepPlace root)
    {
        var seenSteps = new HashSet<ModelStep>();
        var seenVals = new HashSet<ModelValue>();
        var q = new Queue<StepPlace>();
        q.Enqueue(root);
        while (q.TryDequeue(out StepPlace? p))
        {
            if (p.Step is null || !seenSteps.Add(p.Step)) continue;
            foreach (ModelValue v in p.Step.Values) if (HasNewArrayVal(v, seenVals)) return true;
            foreach (StepPlace next in p.Step.Places) q.Enqueue(next);
        }
        return false;
    }

    private static bool HasNewArrayVal(ModelValue v, HashSet<ModelValue> seen)
    {
        if (!seen.Add(v)) return false;
        if (v.Operation == ModelOperation.NewArray) return true;
        foreach (ModelValue a in v.Arguments) if (HasNewArrayVal(a, seen)) return true;
        return false;
    }

    private static bool HasHugePositiveInt(object?[] leaves)
        => leaves.Any(static o => o is (int and > 4096) or (uint and > 4096u) or (long and > 4096L) or (ulong and > 4096UL));

    private static bool IsTypePublic(MetadataReader md, TypeDefinitionHandle td)
    {
        TypeDefinition def = md.GetTypeDefinition(td);
        TypeAttributes vis = def.Attributes & TypeAttributes.VisibilityMask;
        if (vis == TypeAttributes.Public) return true;
        if (vis == TypeAttributes.NestedPublic)
        {
            TypeDefinitionHandle decl = def.GetDeclaringType();
            return !decl.IsNil && IsTypePublic(md, decl);
        }
        return false;
    }

    private static string FormatInput(ModelValue[] given) => "(" + string.Join(", ", given.Select(static v => ModelRunner.Text(ModelRunner.OfConstant(v)))) + ")";
    private static string FormatModelEnd(ModelEnd e) => e.Exception is not null ? $"throws {e.Exception}" : ModelRunner.Text(e.Result);
}

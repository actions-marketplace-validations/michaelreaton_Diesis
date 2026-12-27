// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Numerics;
using System.Reflection;
using System.Reflection.Emit;

namespace Diesis.Proving.Tests;

/// <summary>
/// Writes an assembly of methods that do nothing but call a method of .NET. The framework knows many methods by their names, and that is only seen where one is called. Each is
/// called with what the caller is given, twice with the same, with constants, and from generic code through every interface that its type has.
/// </summary>
internal sealed class CallerWriter
{
    private const MethodAttributes Open = MethodAttributes.Public | MethodAttributes.Static | MethodAttributes.HideBySig;

    private readonly PersistedAssemblyBuilder _file;
    private readonly ModuleBuilder _module;
    private readonly List<TypeBuilder> _types = [];
    private readonly Dictionary<Type, MethodInfo> _functions = [];
    /// <summary>The type for the callers of one method. A type with all of them would take long to read.</summary>
    private TypeBuilder _type = null!;
    private int _count;

    public CallerWriter(string name)
    {
        _file = new PersistedAssemblyBuilder(new AssemblyName(name), typeof(object).Assembly);
        _module = _file.DefineDynamicModule(name);
    }

    /// <summary>
    /// The callers of each method, first the one that hands on what it is given. When that has no model, one with a constant that chooses between ways may have one, and no other.
    /// </summary>
    public List<List<Caller>> Callers { get; } = [];

    /// <param name="Type">The name of its type in the assembly.</param>
    /// <param name="Name">Its own name.</param>
    /// <param name="Text">What it says, for people.</param>
    /// <param name="Called">The method of .NET.</param>
    /// <param name="Chooses">Whether it has a constant that chooses between ways: a value of an enum, a <c>bool</c> or a text.</param>
    internal sealed record Caller(string Type, string Name, string Text, MethodBase Called, bool Chooses);

    /// <summary>The methods that nobody can call here, since they take or give something that is not a plain value.</summary>
    public List<string> Without { get; } = [];

    public void Save(string path)
    {
        foreach (TypeBuilder type in _types) type.CreateType();
        using FileStream to = File.Create(path);
        _file.Save(to);
    }

    /// <summary>Every public method, operator, property and constructor of a type, called by its name and through its interfaces.</summary>
    /// <param name="type">The type.</param>
    /// <param name="arguments">What generic methods are called with.</param>
    public void AddAll(Type type, IReadOnlyList<Type> arguments)
    {
        const BindingFlags all = BindingFlags.Public | BindingFlags.Static | BindingFlags.Instance | BindingFlags.DeclaredOnly;
        foreach (MethodInfo method in type.GetMethods(all).OrderBy(static m => m.ToString(), StringComparer.Ordinal))
            foreach (MethodInfo known in WithArguments(method, arguments)) AddPlain(type, known, ParametersOf(known, type), known.IsStatic || !type.IsValueType ? null : 0, method.ToString()!);
        if (type is { IsAbstract: false })
        {
            foreach (ConstructorInfo constructor in type.GetConstructors(all).OrderBy(static c => c.ToString(), StringComparer.Ordinal))
                AddPlain(type, constructor, [.. constructor.GetParameters().Select(static p => (p.ParameterType, p.Attributes))], null, constructor.ToString()!);
        }
        if (type.IsInterface || type.IsByRefLike || type is { IsAbstract: true, IsSealed: true }) return;
        foreach (Type face in type.GetInterfaces().Where(static i => i.IsVisible).OrderBy(static i => i.ToString(), StringComparer.Ordinal))
            foreach (MethodInfo method in face.GetMethods(all).Where(static m => m.IsAbstract || m.IsVirtual).OrderBy(static m => m.ToString(), StringComparer.Ordinal))
                foreach (MethodInfo known in WithArguments(method, arguments)) AddGeneric(type, face, known);
        // What every value has from its base classes, and only generic code calls without a box.
        for (Type? of = type.IsValueType ? type.BaseType : null; of is not null; of = of.BaseType)
            foreach (MethodInfo method in of.GetMethods(all).Where(static m => m is { IsStatic: false, DeclaringType: var home } && (m.IsVirtual || home == typeof(Enum))).OrderBy(static m => m.ToString(), StringComparer.Ordinal))
                AddGeneric(type, of, method);
    }

    private static List<MethodInfo> WithArguments(MethodInfo method, IReadOnlyList<Type> arguments)
    {
        if (!method.IsGenericMethodDefinition) return [method];
        int count = method.GetGenericArguments().Length;
        IEnumerable<Type[]> all = count == 1 ? arguments.Select(static a => (Type[])[a]) : count == 2 ? arguments.Take(4).SelectMany(a => arguments.Take(3).Select(b => (Type[])[a, b])) : [];
        var known = new List<MethodInfo>();
        foreach (Type[] some in all)
        {
            try
            {
                known.Add(method.MakeGenericMethod(some));
            }
            catch (ArgumentException)
            {
                // The method does not take this type.
            }
        }
        return known;
    }

    private static List<(Type Type, ParameterAttributes Attributes)> ParametersOf(MethodInfo method, Type type)
        => [.. method.IsStatic ? [] : new[] { (type, ParameterAttributes.None) }, .. method.GetParameters().Select(static p => (p.ParameterType, p.Attributes))];

    /// <summary>The call of a method of an interface from <c>static R M&lt;T&gt;(T a, ..) where T : I&lt;T&gt;</c>.</summary>
    private void AddGeneric(Type type, Type face, MethodInfo method)
    {
        Begin();
        MethodBuilder generic = _type.DefineMethod("Generic" + _count++, Open);
        GenericTypeParameterBuilder self = generic.DefineGenericParameters("T")[0];
        Type constraint = face;
        MethodInfo called = method;
        Type[] parameters = [.. method.GetParameters().Select(static p => p.ParameterType)];
        Type returns = method.ReturnType;
        if (face.IsGenericType && face.GetGenericArguments().Contains(type))
        {
            Type definition = face.GetGenericTypeDefinition();
            Type[] of = [.. face.GetGenericArguments().Select(a => a == type ? self : a)];
            constraint = definition.MakeGenericType(of);
            MethodInfo plain = definition.GetMethods(BindingFlags.Public | BindingFlags.Static | BindingFlags.Instance | BindingFlags.DeclaredOnly).Single(m => m.MetadataToken == method.MetadataToken);
            called = TypeBuilder.GetMethod(constraint, plain);
            Type[] own = method.IsGenericMethod ? method.GetGenericArguments() : [];
            if (own.Length > 0) called = called.MakeGenericMethod(own);
            Type[] names = definition.GetGenericArguments();
            parameters = [.. plain.GetParameters().Select(p => With(p.ParameterType))];
            returns = With(plain.ReturnType);

            Type With(Type t)
                => t.IsGenericMethodParameter ? own[t.GenericParameterPosition] : t.IsGenericTypeParameter ? of[Array.IndexOf(names, t)]
                    : t.IsByRef ? With(t.GetElementType()!).MakeByRefType() : t.IsSZArray ? With(t.GetElementType()!).MakeArrayType()
                    : t.IsGenericType ? t.GetGenericTypeDefinition().MakeGenericType([.. t.GetGenericArguments().Select(With)]) : t;
        }
        if (face.IsInterface) self.SetInterfaceConstraints(constraint);
        else self.SetBaseTypeConstraint(face == typeof(Enum) ? face : null);
        // What is taken as an object is a T that is boxed there: about a box that comes from elsewhere nothing is known.
        bool[] isBoxed = [.. parameters.Select(static p => p == typeof(object) || p == typeof(Enum))];
        parameters = [.. parameters.Select((p, i) => isBoxed[i] ? self : p)];
        int first = method.IsStatic ? 0 : 1;
        generic.SetParameters([.. first == 1 ? (Type[])[self] : [], .. parameters]);
        generic.SetReturnType(returns);
        ParameterInfo[] given = method.GetParameters();
        for (int i = 0; i < given.Length; i++) generic.DefineParameter(first + i + 1, given[i].Attributes & (ParameterAttributes.Out | ParameterAttributes.In), "p" + i);
        ILGenerator code = generic.GetILGenerator();
        if (first == 1) code.Emit(OpCodes.Ldarga_S, (byte)0);
        for (int i = 0; i < given.Length; i++)
        {
            code.Emit(OpCodes.Ldarg_S, (byte)(first + i));
            if (isBoxed[i]) code.Emit(OpCodes.Box, self);
        }
        code.Emit(OpCodes.Constrained, self);
        code.Emit(method.IsStatic ? OpCodes.Call : OpCodes.Callvirt, called);
        code.Emit(OpCodes.Ret);
        List<(Type Type, ParameterAttributes Attributes)> taken = [.. ParametersOf(method, type).Select((p, i) => i >= first && isBoxed[i - first] ? (type, p.Attributes) : p)];
        Add(type, generic.MakeGenericMethod(type), method, taken, null, $"{method} of {face.Name} for T = {type}");
    }

    private void AddPlain(Type type, MethodBase method, List<(Type Type, ParameterAttributes Attributes)> parameters, int? onPlace, string text)
    {
        Begin();
        Add(type, method, method, parameters, onPlace, text);
    }

    private void Begin()
        => _types.Add(_type = _module.DefineType("Callers" + _types.Count, TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed | TypeAttributes.BeforeFieldInit));

    // ---- one method ----------------------------------------------------------------------------

    /// <param name="type">The type that is looked at.</param>
    /// <param name="call">What is called.</param>
    /// <param name="method">The method of .NET that this is.</param>
    /// <param name="parameters">What it takes, with the value that it is called on.</param>
    /// <param name="onPlace">The number of the argument of which the address is given, since it is a struct that the method is called on.</param>
    /// <param name="text">What it is, for people.</param>
    private void Add(Type type, MethodBase call, MethodBase method, List<(Type Type, ParameterAttributes Attributes)> parameters, int? onPlace, string text)
    {
        Type returns = method is MethodInfo { ReturnType: var given } ? given : type;
        var taken = new Taken?[parameters.Count];
        for (int i = 0; i < taken.Length; i++) taken[i] = For(parameters[i].Type, parameters[i].Attributes, type);
        if (taken.Any(static t => t is null) || !CanBeGiven(returns))
        {
            Without.Add($"{type}: {text}");
            return;
        }
        string of = $"{type.Name}: {text}";
        Callers.Add([]);
        Write(call, method, taken!, new object?[taken.Length], false, onPlace, returns, of);
        for (int i = 1; i < taken.Length; i++)
        {
            if (!taken.Take(i).Any(t => t!.Type == taken[i]!.Type && !t.Type.IsByRef)) continue;
            Write(call, method, taken!, new object?[taken.Length], true, onPlace, returns, of + " of one value");
            break;
        }
        foreach (object?[] constants in Constants(parameters).Where(c => !MayBeLong(method) || !IsLarge(c))) Write(call, method, taken!, constants, false, onPlace, returns, $"{of} with {string.Join(", ", constants.Select(Shown))}");
    }

    /// <summary>Whether a number says how much room the result takes. A large one takes all the memory there is.</summary>
    public static bool MayBeLong(MethodBase method)
        => method.GetParameters().Any(p => p.ParameterType == typeof(int) && (method.IsConstructor || p.Name is "capacity" or "totalWidth" or "newSize" or "shiftAmount"
            || method.DeclaringType == typeof(Enumerable) || method.ToString()!.Contains("BigInteger", StringComparison.Ordinal)));

    public static bool IsLarge(IEnumerable<object?> given) => given.Any(static v => v is int number && Math.Abs((long)number) > 3000);

    private static string Shown(object? constant) => constant switch
    {
        null => "_",
        _ when constant == Null => "null",
        string text => $"\"{Readable(text)}\"",
        char letter => $"'{Letter(letter)}'",
        _ => Convert.ToString(constant, CultureInfo.InvariantCulture)!,
    };

    /// <summary>A text without halves of letters, which no file can have.</summary>
    public static string Readable(string text) => string.Concat(text.Select(Letter));

    private static string Letter(char letter) => letter is >= ' ' and <= '~' ? letter.ToString() : $"\\u{(int)letter:x4}";

    private void Write(MethodBase call, MethodBase method, Taken[] taken, object?[] constants, bool isSame, int? onPlace, Type returns, string text)
    {
        // The arguments that the caller has.
        var from = new int[taken.Length];
        var own = new List<Taken>();
        for (int i = 0; i < taken.Length; i++)
        {
            int same = isSame && !taken[i].Type.IsByRef ? Array.FindIndex(taken, t => t.Type == taken[i].Type) : i;
            from[i] = constants[i] is not null || taken[i].Type == typeof(void) ? -1 : same < i ? from[same] : own.Count;
            if (from[i] == own.Count) own.Add(taken[i]);
        }
        Type? elements = ElementsOf(returns);
        Type result = elements?.MakeArrayType() ?? (returns.IsByRef ? returns.GetElementType()! : returns);
        // A short number is an int from then on, and what stands above its bits is only seen there.
        if (Type.GetTypeCode(result) is TypeCode.Byte or TypeCode.SByte or TypeCode.Int16 or TypeCode.UInt16 or TypeCode.Char && !result.IsEnum) result = typeof(int);
        string name = "Call" + _count++;
        MethodBuilder caller = _type.DefineMethod(name, Open, result, [.. own.Select(static t => t.Type)]);
        for (int i = 0; i < own.Count; i++) caller.DefineParameter(i + 1, own[i].Attributes, "p" + i);
        ILGenerator code = caller.GetILGenerator();
        for (int i = 0; i < taken.Length; i++)
        {
            if (constants[i] is { } constant) Load(code, constant, taken[i].Type);
            else
            {
                if (from[i] >= 0) code.Emit(OpCodes.Ldarg_S, (byte)from[i]);
                taken[i].Then?.Invoke(code);
            }
            if (onPlace != i) continue;
            LocalBuilder place = code.DeclareLocal(method.DeclaringType!);
            code.Emit(OpCodes.Stloc, place);
            code.Emit(OpCodes.Ldloca, place);
        }
        if (call is ConstructorInfo constructor) code.Emit(OpCodes.Newobj, constructor);
        else code.Emit(call.IsStatic || onPlace is not null || method.DeclaringType == typeof(Enum) ? OpCodes.Call : OpCodes.Callvirt, (MethodInfo)call);
        if (returns.IsByRef) code.Emit(OpCodes.Ldobj, returns.GetElementType()!);
        if (elements is not null)
        {
            if (returns.IsByRefLike)
            {
                LocalBuilder seen = code.DeclareLocal(returns);
                code.Emit(OpCodes.Stloc, seen);
                code.Emit(OpCodes.Ldloca, seen);
                code.Emit(OpCodes.Call, returns.GetMethod("ToArray", Type.EmptyTypes)!);
            }
            else
            {
                code.Emit(OpCodes.Call, typeof(Enumerable).GetMethod(nameof(Enumerable.ToArray))!.MakeGenericMethod(elements));
            }
        }
        code.Emit(OpCodes.Ret);
        Callers[^1].Add(new Caller(_type.Name, name, text, method, constants.Any(static c => c is Enum or bool or string || c == Null)));
    }

    // ---- what a method is given ------------------------------------------------------------------

    /// <summary>What the caller has for an argument, and what it does with it before the call. It has nothing when the type is <c>void</c>.</summary>
    private sealed record Taken(Type Type, ParameterAttributes Attributes, Action<ILGenerator>? Then);

    private Taken? For(Type type, ParameterAttributes attributes, Type about)
    {
        if (type.IsByRef)
        {
            Type there = type.GetElementType()!;
            attributes &= ParameterAttributes.Out | ParameterAttributes.In;
            if (attributes == ParameterAttributes.Out) return CanBeGiven(there) && ElementsOf(there) is null ? new Taken(type, attributes, null) : null;
            if (For(there, default, about) is not { Type.IsByRef: false } inside) return null;
            if (inside.Then is null && inside.Type == there) return new Taken(type, attributes, null);
            return new Taken(inside.Type, default, code =>
            {
                inside.Then?.Invoke(code);
                LocalBuilder place = code.DeclareLocal(there);
                code.Emit(OpCodes.Stloc, place);
                code.Emit(OpCodes.Ldloca, place);
            });
        }
        if (IsPlain(type)) return new Taken(type, default, null);
        if (type == typeof(Enum)) return new Taken(typeof(DayOfWeek), default, static code => code.Emit(OpCodes.Box, typeof(DayOfWeek)));
        if (type == typeof(object) && about == type) return new Taken(typeof(string), default, null);
        if (type == typeof(object))
            return For(about, default, about) is { Type.IsByRef: false } boxed && !about.IsByRefLike ? boxed with { Then = boxed.Then + (code => code.Emit(OpCodes.Box, about)) } : null;
        if (type == typeof(Array)) return new Taken(typeof(int[]), default, null);
        if (type == typeof(TimeSpan)) return new Taken(typeof(long), default, static code => code.Emit(OpCodes.Newobj, typeof(TimeSpan).GetConstructor([typeof(long)])!));
        if (type == typeof(DateTime)) return new Taken(typeof(ulong), default, static code => Moment(code));
        if (type == typeof(DateOnly)) return new Taken(typeof(uint), default, static code => Day(code));
        if (type == typeof(TimeOnly)) return new Taken(typeof(ulong), default, static code => TimeOfDay(code));
        if (type == typeof(IFormatProvider) || type == typeof(CultureInfo))
            return new Taken(typeof(void), default, static code => code.Emit(OpCodes.Call, typeof(CultureInfo).GetProperty(nameof(CultureInfo.InvariantCulture))!.GetMethod!));
        if (type.IsSubclassOf(typeof(Delegate))) return FunctionFor(type) is { } function ? new Taken(typeof(void), default, code =>
        {
            code.Emit(OpCodes.Ldnull);
            code.Emit(OpCodes.Ldftn, function);
            code.Emit(OpCodes.Newobj, type.GetConstructors()[0]);
        }) : null;
        if (!type.IsGenericType) return null;
        Type definition = type.GetGenericTypeDefinition();
        Type element = type.GetGenericArguments()[0];
        if (definition == typeof(Span<>) || definition == typeof(ReadOnlySpan<>))
            return IsPlain(element) ? new Taken(element.MakeArrayType(), default, code => code.Emit(OpCodes.Newobj, type.GetConstructor([element.MakeArrayType()])!)) : null;
        if (definition == typeof(IEnumerable<>)) return IsPlain(element) ? new Taken(element.MakeArrayType(), default, null) : null;
        if (definition == typeof(IEqualityComparer<>) || definition == typeof(EqualityComparer<>)) return DefaultOf(typeof(EqualityComparer<>));
        if (definition == typeof(IComparer<>) || definition == typeof(Comparer<>)) return DefaultOf(typeof(Comparer<>));
        return null;

        Taken DefaultOf(Type comparer) => new(typeof(void), default, code => code.Emit(OpCodes.Call, comparer.MakeGenericType(element).GetProperty("Default")!.GetMethod!));
    }

    /// <summary>A moment of any kind: every number is one.</summary>
    private static void Moment(ILGenerator code)
    {
        LocalBuilder number = code.DeclareLocal(typeof(ulong));
        code.Emit(OpCodes.Stloc, number);
        code.Emit(OpCodes.Ldloc, number);
        code.Emit(OpCodes.Ldc_I8, DateTime.MaxValue.Ticks + 1);
        code.Emit(OpCodes.Rem_Un);
        code.Emit(OpCodes.Ldloc, number);
        code.Emit(OpCodes.Ldc_I8, 3L);
        code.Emit(OpCodes.Rem_Un);
        code.Emit(OpCodes.Conv_I4);
        code.Emit(OpCodes.Newobj, typeof(DateTime).GetConstructor([typeof(long), typeof(DateTimeKind)])!);
    }

    private static void Day(ILGenerator code)
    {
        code.Emit(OpCodes.Ldc_I4, DateOnly.MaxValue.DayNumber + 1);
        code.Emit(OpCodes.Rem_Un);
        code.Emit(OpCodes.Call, typeof(DateOnly).GetMethod(nameof(DateOnly.FromDayNumber))!);
    }

    private static void TimeOfDay(ILGenerator code)
    {
        code.Emit(OpCodes.Ldc_I8, TimeSpan.TicksPerDay);
        code.Emit(OpCodes.Rem_Un);
        code.Emit(OpCodes.Newobj, typeof(TimeOnly).GetConstructor([typeof(long)])!);
    }

    /// <summary>A function that a method can be given: what it was given, that as another number, or whether it is more than one or not null.</summary>
    private MethodInfo? FunctionFor(Type type)
    {
        if (_functions.TryGetValue(type, out MethodInfo? known)) return known;
        MethodInfo asked = type.GetMethod("Invoke")!;
        Type[] given = [.. asked.GetParameters().Select(static p => p.ParameterType)];
        if (given.Length == 0 || given.Any(static g => g.IsByRef || g.IsByRefLike)) return null;
        int same = Array.IndexOf(given, asked.ReturnType);
        bool isNumber = given[0] is { IsPrimitive: true } && given[0] != typeof(nint) && given[0] != typeof(nuint);
        bool isQuestion = asked.ReturnType == typeof(bool) && (isNumber || !given[0].IsValueType);
        OpCode? converts = !isNumber || given[0] == typeof(bool) ? null : Type.GetTypeCode(asked.ReturnType) switch
        {
            TypeCode.Int32 => OpCodes.Conv_I4,
            TypeCode.Int64 => OpCodes.Conv_I8,
            TypeCode.Double => OpCodes.Conv_R8,
            TypeCode.Byte => OpCodes.Conv_U1,
            TypeCode.Char => OpCodes.Conv_U2,
            _ => null,
        };
        if (same < 0 && !isQuestion && converts is null) return null;
        MethodBuilder function = _type.DefineMethod("Function" + _count++, Open, asked.ReturnType, given);
        ILGenerator code = function.GetILGenerator();
        code.Emit(OpCodes.Ldarg_S, (byte)Math.Max(same, 0));
        if (same >= 0) { }
        else if (converts is { } conversion) code.Emit(conversion);
        else if (!given[0].IsValueType)
        {
            code.Emit(OpCodes.Ldnull);
            code.Emit(OpCodes.Cgt_Un);
        }
        else
        {
            Load(code, given[0] == typeof(char) ? 'a' : Convert.ChangeType(1, given[0], CultureInfo.InvariantCulture), given[0]);
            code.Emit(given[0] == typeof(ulong) || given[0] == typeof(uint) ? OpCodes.Cgt_Un : OpCodes.Cgt);
        }
        code.Emit(OpCodes.Ret);
        _functions.Add(type, function);
        return function;
    }

    /// <summary>Whether values of a type can be made and compared here as they are.</summary>
    private static bool IsPlain(Type type)
    {
        if (type == typeof(string) || type == typeof(decimal) || type == typeof(BigInteger) || type == typeof(Int128) || type == typeof(UInt128)) return true;
        if (type.IsPrimitive || type.IsEnum || type == typeof(Index) || type == typeof(Range)) return true;
        if (type.IsSZArray) return type.GetElementType()! is var element && !element.IsArray && IsPlain(element);
        if (Nullable.GetUnderlyingType(type) is { } maybe) return IsPlain(maybe);
        return type.IsGenericType && type.GetGenericTypeDefinition() is var definition && type.GetGenericArguments().All(IsPlain)
            && (definition == typeof(List<>) || definition == typeof(Dictionary<,>) || definition == typeof(IDictionary<,>) || definition == typeof(KeyValuePair<,>) || definition == typeof(Memory<>) || definition == typeof(ReadOnlyMemory<>));
    }

    /// <summary>The type of the elements of what is looked at as an array: a span, or what a query gives.</summary>
    private static Type? ElementsOf(Type type)
        => type.IsGenericType && type.GetGenericTypeDefinition() is var definition
            && (definition == typeof(Span<>) || definition == typeof(ReadOnlySpan<>) || definition == typeof(IEnumerable<>) || definition == typeof(IOrderedEnumerable<>))
            ? type.GetGenericArguments()[0] : null;

    private static bool CanBeGiven(Type type)
    {
        if (type == typeof(void)) return true;
        if (type.IsByRef) return CanBeGiven(type.GetElementType()!);
        if (ElementsOf(type) is { } element) return IsPlain(element) || element.IsValueType;
        return !type.IsPointer && !type.IsByRefLike && (IsPlain(type) || (type.IsValueType && !type.ContainsGenericParameters));
    }

    // ---- constants -------------------------------------------------------------------------------

    private static readonly object Null = new();

    /// <summary>One argument after the other as a constant, then what chooses between ways together with the numbers beside it, and then everything.</summary>
    private static IEnumerable<object?[]> Constants(List<(Type Type, ParameterAttributes Attributes)> parameters)
    {
        object[][] of = [.. parameters.Select(static p => ConstantsOf(p.Type))];
        for (int i = 0; i < of.Length; i++)
        {
            foreach (object constant in of[i])
            {
                var one = new object?[of.Length];
                one[i] = constant;
                yield return one;
            }
        }
        if (of.Length < 2) yield break;
        int[] ways = [.. Enumerable.Range(0, of.Length).Where(i => parameters[i].Type.IsEnum || parameters[i].Type == typeof(int) || parameters[i].Type == typeof(string))];
        if (parameters.Any(static p => p.Type.IsEnum) && ways.Length > 1 && ways.Length < of.Length)
        {
            for (int k = 0; k < 16; k++)
            {
                var some = new object?[of.Length];
                int rest = k;
                foreach (int i in ways.OrderByDescending(i => parameters[i].Type.IsEnum))
                {
                    some[i] = of[i][rest % of[i].Length];
                    rest = (rest / of[i].Length) + (k / 3);
                }
                yield return some;
            }
        }
        if (of.Any(static o => o.Length == 0)) yield break;
        for (int k = 0; k < 8; k++) yield return [.. of.Select((o, i) => o[((k * (i + 1)) + i) % o.Length])];
    }

    private static object[] ConstantsOf(Type type)
    {
        if (type.IsEnum) return [.. Enum.GetValues(type).Cast<object>().Take(8)];
        if (type == typeof(string)) return [Null, "", "a", "ab", "\ud83d"];
        if (type == typeof(decimal)) return [0m, 1.0m, -1m, 2.5m, decimal.MaxValue];
        return Type.GetTypeCode(type) switch
        {
            TypeCode.Boolean => [false, true],
            TypeCode.Char => ['a', '\0', ' ', '\ud83d'],
            TypeCode.Double => [0.0, -0.0, 1.0, double.NaN, double.NegativeInfinity, 2.5],
            TypeCode.Int32 => [0, 1, 2, -1, 28, int.MinValue],
            TypeCode.UInt32 => [0u, 1u, 3u, uint.MaxValue],
            TypeCode.Int64 => [0L, 1L, -1L, long.MinValue],
            TypeCode.UInt64 => [0UL, 1UL, 10UL, ulong.MaxValue],
            TypeCode.Byte => [(byte)0, (byte)1, byte.MaxValue],
            TypeCode.SByte => [(sbyte)0, (sbyte)-1, sbyte.MinValue],
            TypeCode.Int16 => [(short)0, (short)-1, short.MinValue],
            TypeCode.UInt16 => [(ushort)0, (ushort)1, ushort.MaxValue],
            _ => [],
        };
    }

    private static void Load(ILGenerator code, object constant, Type type)
    {
        switch (constant)
        {
            case string text:
                code.Emit(OpCodes.Ldstr, text);
                break;
            case double number:
                code.Emit(OpCodes.Ldc_R8, number);
                break;
            case float number:
                code.Emit(OpCodes.Ldc_R4, number);
                break;
            case long number:
                code.Emit(OpCodes.Ldc_I8, number);
                break;
            case ulong number:
                code.Emit(OpCodes.Ldc_I8, unchecked((long)number));
                break;
            case uint number:
                code.Emit(OpCodes.Ldc_I4, unchecked((int)number));
                break;
            case decimal number:
            {
                int[] parts = decimal.GetBits(number);
                for (int i = 0; i < 3; i++) code.Emit(OpCodes.Ldc_I4, parts[i]);
                code.Emit(parts[3] < 0 ? OpCodes.Ldc_I4_1 : OpCodes.Ldc_I4_0);
                code.Emit(OpCodes.Ldc_I4, (parts[3] >> 16) & 255);
                code.Emit(OpCodes.Newobj, typeof(decimal).GetConstructor([typeof(int), typeof(int), typeof(int), typeof(bool), typeof(byte)])!);
                break;
            }
            case var _ when constant == Null:
                code.Emit(OpCodes.Ldnull);
                break;
            default:
                if (type.IsEnum && Enum.GetUnderlyingType(type) == typeof(long)) code.Emit(OpCodes.Ldc_I8, Convert.ToInt64(constant, CultureInfo.InvariantCulture));
                else code.Emit(OpCodes.Ldc_I4, constant is char letter ? letter : Convert.ToInt32(constant, CultureInfo.InvariantCulture));
                break;
        }
    }
}

// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

namespace Diesis.Proving.Tests;

/// <summary>The types of an assembly as .NET has them after loading it, and the same as the translator reads them. So one question can be put to both. Nothing of the assembly runs.</summary>
/// <param name="library">Where the translator finds assemblies.</param>
/// <param name="read">The assembly as the translator reads it.</param>
/// <param name="loaded">The same assembly in .NET.</param>
internal sealed class RuntimeTypes(CodeLibrary library, CodeAssembly read, Assembly loaded)
{
    private const BindingFlags Declared = BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.DeclaredOnly;

    /// <summary>All types that can have objects. A generic one comes once for each of several choices of its type arguments.</summary>
    public IEnumerable<Type> All()
        => loaded.GetTypes().Where(static t => !t.IsInterface).SelectMany(static t => t.ContainsGenericParameters ? WithArguments(t) : [t]);

    /// <summary>
    /// A generic type with the same argument for all its type parameters. Among them is each type that its methods name: when <c>F(T)</c> and <c>F(int)</c> become alike, it is with one of these.
    /// </summary>
    private static List<Type> WithArguments(Type type)
    {
        Type[] parameters = type.GetGenericArguments();
        var named = new HashSet<Type> { typeof(int), typeof(string), typeof(object), typeof(long), typeof(DayOfWeek) };
        foreach (Type of in type.GetInterfaces().Concat(BaseClasses(type)))
        {
            foreach (Type argument in of.GetGenericArguments()) Add(argument);
            foreach (MethodInfo method in of.GetMethods(Declared).Where(static m => m.IsVirtual))
                foreach (Type asked in method.GetParameters().Select(static p => p.ParameterType).Append(method.ReturnType)) Add(asked);
        }
        var made = new List<Type>();
        foreach (Type argument in named.Take(45))
        {
            try
            {
                made.Add(type.MakeGenericType([.. parameters.Select(_ => argument)]));
            }
            catch (Exception problem) when (problem is ArgumentException or TypeLoadException)
            {
                // The type asks for another kind of argument.
            }
        }
        return made;

        void Add(Type asked)
        {
            while (asked.HasElementType) asked = asked.GetElementType()!;
            if (!asked.ContainsGenericParameters && !asked.IsByRefLike && asked != typeof(void)) named.Add(asked);
            else foreach (Type inner in asked.GetGenericArguments().Where(static a => !a.IsGenericParameter)) Add(inner);
        }
    }

    private static IEnumerable<Type> BaseClasses(Type type)
    {
        for (Type? of = type; of is not null; of = of.BaseType) yield return of;
    }

    /// <summary>A type as the translator names it: where it is defined, which one it is there, and its type arguments.</summary>
    public (CodeAssembly Assembly, TypeDefinitionHandle Type, IReadOnlyList<CilType> Arguments) Read(Type type)
        => (type.Assembly == loaded ? read : library.Load(type.Assembly.GetName().Name!), (TypeDefinitionHandle)MetadataTokens.EntityHandle(type.MetadataToken),
            type.IsGenericType ? [.. type.GetGenericArguments().Select(InSignature)] : []);

    /// <summary>A method of a type as the translator names it.</summary>
    public CilMethod Read(MethodInfo method)
    {
        (CodeAssembly assembly, _, IReadOnlyList<CilType> arguments) = Read(method.DeclaringType!);
        return new CilMethod(assembly, (MethodDefinitionHandle)MetadataTokens.EntityHandle(method.MetadataToken), new CilContext(arguments, []));
    }

    /// <summary>Whether both speak of the same method.</summary>
    public bool IsSame(CilMethod? method, MethodBase? other)
        => method is null || other is null ? method is null && other is null : MetadataTokens.GetToken(method.Handle) == other.MetadataToken && method.Assembly == Read(other.DeclaringType!).Assembly;

    private CilType InSignature(Type type)
    {
        CodeAssembly core = library.Load("System.Private.CoreLib");
        if (type == typeof(object)) return core.Types.GetPrimitiveType(PrimitiveTypeCode.Object);
        if (type == typeof(string)) return core.Types.GetPrimitiveType(PrimitiveTypeCode.String);
        if (type.IsPrimitive) return core.Types.GetPrimitiveType(Enum.Parse<PrimitiveTypeCode>(type.Name));
        if (type.IsSZArray) return core.Types.GetSZArrayType(InSignature(type.GetElementType()!));
        (CodeAssembly assembly, TypeDefinitionHandle definition, IReadOnlyList<CilType> arguments) = Read(type);
        CilType named = assembly.Types.GetTypeFromDefinition(assembly.Metadata, definition, (byte)(type.IsValueType ? SignatureTypeKind.ValueType : SignatureTypeKind.Class));
        return arguments.Count == 0 ? named : assembly.Types.GetGenericInstantiation(named, [.. arguments]);
    }
}

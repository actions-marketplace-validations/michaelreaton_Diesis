// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <remarks>
/// Which method runs when a call names a method of an interface or of a base class and the type is known. The name alone does not say it: a class can have a method that looks as if it filled the place of
/// the interface, while the place is filled by another one. So this goes the way of the runtime (ECMA-335, II.12.2): from the type to its base classes, each time first what the class names for the place,
/// then, where the class lists the interface, a public method with the name and the types. Then a derived class may have an override of what was found. Where this leaves a doubt, there is no model.
/// </remarks>
internal sealed partial class CilMethod
{
    private bool IsNewSlot => (_definition.Attributes & MethodAttributes.NewSlot) != 0;

    private bool IsPublic => (_definition.Attributes & MethodAttributes.MemberAccessMask) == MethodAttributes.Public;

    /// <summary>A class or struct, or a class below it, with what stands for its type parameters.</summary>
    private sealed record Level(CodeAssembly Assembly, TypeDefinitionHandle Type, CilContext Context)
    {
        public TypeDefinition Definition => Assembly.Metadata.GetTypeDefinition(Type);

        public IEnumerable<CilMethod> Methods => OfType(Assembly, Type).Select(m => new CilMethod(Assembly, m.Handle, Context));
    }

    /// <summary>The method that runs when a call names one of an interface or of a base class, for a type that is known. Of a class, objects of a derived one may have another.</summary>
    /// <param name="type">The type of the object, or the one that has a static method.</param>
    /// <param name="from">The assembly with the call.</param>
    /// <param name="token">What the call names.</param>
    /// <param name="context">What stands for the type parameters of the method that calls.</param>
    public static CilMethod ResolveIn(CilType type, CodeAssembly from, EntityHandle token, CilContext context)
    {
        if (token.Kind is not (HandleKind.MemberReference or HandleKind.MethodDefinition)) throw new NotModeledException("a call through an interface");
        CilMethod wanted = Resolve(from, token, context);
        NotModeledException doubt = new($"a call of {wanted.Name} through an interface");
        if (wanted.Signature.GenericParameterCount > 0) throw doubt;
        (CodeAssembly assembly, TypeDefinitionHandle definition) = DefinitionOf(type, from);
        // An object of any class can stand behind it.
        if (CodeTypes.IsInterface(assembly, definition)) throw new NotModeledException("a call through an interface");
        bool isStruct = CodeTypes.IsStruct(assembly, definition);
        // An object of a class derived from this one may fill the place in its own way.
        if (!wanted.IsStatic && !isStruct && (assembly.Metadata.GetTypeDefinition(definition).Attributes & TypeAttributes.Sealed) == 0) throw doubt;
        List<Level> levels = LevelsOf(new Level(assembly, definition, new CilContext(type.Arguments, [])));
        // What a struct has from its base class runs on a copy of it in an object.
        if (isStruct) levels.RemoveRange(1, levels.Count - 1);

        (int At, CilMethod Method) found = CodeTypes.IsInterface(wanted.Assembly, wanted.DeclaringType)
            ? FillerOf(wanted, levels, 0, doubt) ?? throw doubt : (levels.FindIndex(l => l.Assembly == wanted.Assembly && l.Type == wanted.DeclaringType), wanted);
        // For a struct, the class that has the method is not among the levels.
        CilMethod last = LastOf(found, levels, isOfStruct: isStruct && found.At < 0, doubt);
        // What every object has from .NET is about the object itself.
        return last is { Assembly.Name: "System.Private.CoreLib", TypeName: "System.Object" or "System.ValueType" or "System.Enum" } ? throw doubt : last;
    }

    /// <summary>The methods of the class that has a method, then those of its base class, and so on, without <c>object</c>.</summary>
    public static IEnumerable<IEnumerable<CilMethod>> OfClassAndBases(CilMethod method)
        => LevelsOf(new Level(method.Assembly, method.DeclaringType, method.Context)).SkipLast(1).Select(static level => level.Methods);

    /// <summary>A type and its base classes, from the most derived one on.</summary>
    private static List<Level> LevelsOf(Level first)
    {
        var levels = new List<Level> { first };
        // In a damaged file they could stand in a circle.
        while (levels.Count < 100 && levels[^1] is var last && !last.Definition.BaseType.IsNil)
        {
            CilType below = TypeAt(last.Assembly, last.Definition.BaseType, last.Context);
            (CodeAssembly assembly, TypeDefinitionHandle type) = DefinitionOf(below, last.Assembly);
            levels.Add(new Level(assembly, type, new CilContext(below.Arguments, [])));
        }
        return levels;
    }

    /// <summary>The method that fills the place of a method of an interface, and at which level it stands.</summary>
    /// <param name="wanted">The method of the interface.</param>
    /// <param name="levels">The type and its base classes.</param>
    /// <param name="from">At which of them to begin.</param>
    /// <param name="doubt">What to say where this is not certain.</param>
    /// <returns>Null when no class fills it, and at most the interface itself has code for it.</returns>
    private static (int At, CilMethod Method)? FillerOf(CilMethod wanted, List<Level> levels, int from, NotModeledException doubt)
    {
        for (int i = from; i < levels.Count; i++)
        {
            CilMethod[] named = [.. NamedFor(wanted, levels[i], doubt).Distinct()];
            if (named.Length > 1) throw doubt;
            bool isListed = Lists(levels[i], wanted);
            if ((named.Length == 1 || isListed) && levels.Take(i).Any(l => ListsAVariant(l, wanted))) throw doubt;
            if (named.Length == 1) return (i, named[0]);
            // The place of a static method is always named.
            if (wanted.IsStatic || !isListed) continue;
            for (int k = i; k < levels.Count; k++)
            {
                CilMethod[] alike = [.. levels[k].Methods.Where(m => m.IsVirtual && m.IsPublic && m.Name == wanted.Name && SameSignature(m.Signature, wanted.Signature))];
                if (alike.Length > 1) throw doubt;
                if (alike.Length == 0) continue;
                // The class says again that it has the interface, and has no method of its own for it. When a base class has filled the place in another way, this one may keep that or not.
                if (k > i && FillerOf(wanted, levels, i + 1, doubt) is { } before && !before.Method.Equals(alike[0])) throw doubt;
                return (k, alike[0]);
            }
        }
        return null;
    }

    /// <summary>The methods that a class names for the place of another one.</summary>
    private static IEnumerable<CilMethod> NamedFor(CilMethod wanted, Level level, NotModeledException doubt)
    {
        MetadataReader metadata = level.Assembly.Metadata;
        foreach (MethodImplementation filled in level.Definition.GetMethodImplementations().Select(metadata.GetMethodImplementation))
        {
            if (NameOf(filled.MethodDeclaration) != wanted.Name || !Resolve(level.Assembly, filled.MethodDeclaration, level.Context).Equals(wanted)) continue;
            yield return filled.MethodBody.Kind == HandleKind.MethodDefinition ? new CilMethod(level.Assembly, (MethodDefinitionHandle)filled.MethodBody, level.Context) : throw doubt;
        }

        string? NameOf(EntityHandle method) => method.Kind switch
        {
            HandleKind.MethodDefinition => metadata.GetString(metadata.GetMethodDefinition((MethodDefinitionHandle)method).Name),
            HandleKind.MemberReference => metadata.GetString(metadata.GetMemberReference((MemberReferenceHandle)method).Name),
            _ => null,
        };
    }

    /// <summary>Whether a class lists the interface of a method itself, or one that asks for it.</summary>
    private static bool Lists(Level level, CilMethod wanted)
    {
        string arguments = CilContext.TextOf(wanted.Context.OfType);
        return ArgumentsOf(level, wanted).Contains(arguments);
    }

    /// <summary>
    /// Whether a class lists the interface of a method with other types, where one can stand for the other (<c>in</c> and <c>out</c>). .NET takes that one before the exact one of a base class.
    /// </summary>
    private static bool ListsAVariant(Level level, CilMethod wanted)
    {
        MetadataReader metadata = wanted.Assembly.Metadata;
        return metadata.GetTypeDefinition(wanted.DeclaringType).GetGenericParameters().Any(p => (metadata.GetGenericParameter(p).Attributes & GenericParameterAttributes.VarianceMask) != 0)
            && ArgumentsOf(level, wanted).Any();
    }

    /// <summary>The types with which a class lists the interface of a method, itself or by another interface.</summary>
    private static IEnumerable<string> ArgumentsOf(Level level, CilMethod wanted)
    {
        var seen = new HashSet<(CodeAssembly, TypeDefinitionHandle, string)>();
        var open = new Stack<Level>([level]);
        while (open.TryPop(out Level? last))
        {
            foreach (InterfaceImplementationHandle handle in last.Definition.GetInterfaceImplementations())
            {
                CilType listed = TypeAt(last.Assembly, last.Assembly.Metadata.GetInterfaceImplementation(handle).Interface, last.Context);
                (CodeAssembly assembly, TypeDefinitionHandle type) = DefinitionOf(listed, last.Assembly);
                if (assembly == wanted.Assembly && type == wanted.DeclaringType) yield return CilContext.TextOf(listed.Arguments);
                if (seen.Add((assembly, type, CilContext.TextOf(listed.Arguments)))) open.Push(new Level(assembly, type, new CilContext(listed.Arguments, [])));
            }
        }
    }

    /// <summary>The last override of a method, on the way from the class that has it to the type itself. A method that hides it with <c>new</c> is no override, and neither is an override of that one.</summary>
    private static CilMethod LastOf((int At, CilMethod Method) found, List<Level> levels, bool isOfStruct, NotModeledException doubt)
    {
        CilMethod last = found.Method;
        if (found.At < 0 && !isOfStruct) throw doubt;
        if (!last.IsVirtual) return last;
        for (int i = (isOfStruct ? levels.Count : found.At) - 1; i >= 0 && !last.IsFinal; i--)
        {
            // An override with another result names the method of the base class.
            if (NamedFor(last, levels[i], doubt).Any()) throw doubt;
            CilMethod[] alike = [.. levels[i].Methods.Where(m => m.IsVirtual && m.Name == found.Method.Name && SameSignature(m.Signature, found.Method.Signature))];
            if (alike.Length > 1) throw doubt;
            if (alike.Length == 0) continue;
            if (alike[0].IsNewSlot) return last;
            last = alike[0];
        }
        return last;
    }

    private bool IsFinal => (_definition.Attributes & MethodAttributes.Final) != 0;
}

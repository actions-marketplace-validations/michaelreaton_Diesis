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
/// then, where the class lists the interface, a public method with the name and the types. Then a derived class may have an override of what was found. The types are compared as the class that lists the
/// interface or has the override is written, with its type parameters open, see <see cref="DeclaredSignature"/>. Where this leaves a doubt, there is no model.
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

        /// <summary>The type as it is written, with nothing in place of its type parameters.</summary>
        public Level Declared => this with { Context = CilContext.None };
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

    /// <summary>The method that an object of exactly this type runs for one of an interface.</summary>
    /// <param name="assembly">Where the type is defined.</param>
    /// <param name="type">Which one it is there.</param>
    /// <param name="arguments">What stands for its type parameters.</param>
    /// <param name="wanted">The method of the interface.</param>
    /// <returns>Null when neither the type nor a base class fills the place.</returns>
    internal static CilMethod? InsteadOf(CodeAssembly assembly, TypeDefinitionHandle type, IReadOnlyList<CilType> arguments, CilMethod wanted)
    {
        NotModeledException doubt = new($"a call of {wanted.Name} through an interface");
        List<Level> levels = LevelsOf(new Level(assembly, type, new CilContext(arguments, [])));
        if (CodeTypes.IsStruct(assembly, type)) levels.RemoveRange(1, levels.Count - 1);
        return FillerOf(wanted, levels, 0, doubt) is { } found ? LastOf(found, levels, isOfStruct: false, doubt) : null;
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
            string arguments = CilContext.TextOf(wanted.Context.OfType);
            CilContext[] written = [.. ListedFor(levels[i], wanted).Where(l => l.Arguments == arguments).Select(static l => l.Declared).DistinctBy(static c => CilContext.TextOf(c.OfType))];
            // The class lists it in two ways that only its type arguments make the same.
            if (written.Length != 1) throw doubt;
            MethodSignature<CilType> asked = new CilMethod(wanted.Assembly, wanted.Handle, written[0]).Signature;
            List<Level> declared = LevelsOf(levels[i].Declared);
            for (int k = i; k < levels.Count; k++)
            {
                CilMethod[] alike = [.. declared[k - i].Methods.Where(m => m.IsVirtual && m.IsPublic && m.Name == wanted.Name && DeclaredSignature.IsSame(m.Signature, asked))
                    .Select(m => new CilMethod(m.Assembly, m.Handle, levels[k].Context))];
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
        return ListedFor(level, wanted).Any(l => l.Arguments == arguments);
    }

    /// <summary>
    /// Whether a class lists the interface of a method with other types, where one can stand for the other (<c>in</c> and <c>out</c>). .NET takes that one before the exact one of a base class.
    /// </summary>
    private static bool ListsAVariant(Level level, CilMethod wanted)
    {
        MetadataReader metadata = wanted.Assembly.Metadata;
        return metadata.GetTypeDefinition(wanted.DeclaringType).GetGenericParameters().Any(p => (metadata.GetGenericParameter(p).Attributes & GenericParameterAttributes.VarianceMask) != 0)
            && ListedFor(level, wanted).Any();
    }

    /// <summary>The types with which a class lists the interface of a method, itself or by another interface, and the same as the class writes them, with its own type parameters.</summary>
    private static IEnumerable<(string Arguments, CilContext Declared)> ListedFor(Level level, CilMethod wanted)
    {
        var seen = new HashSet<(CodeAssembly, TypeDefinitionHandle, string, string)>();
        var open = new Stack<(Level Level, Level Declared)>([(level, level.Declared)]);
        while (open.TryPop(out (Level Level, Level Declared) last))
        {
            foreach (InterfaceImplementationHandle handle in last.Level.Definition.GetInterfaceImplementations())
            {
                EntityHandle named = last.Level.Assembly.Metadata.GetInterfaceImplementation(handle).Interface;
                CilType listed = TypeAt(last.Level.Assembly, named, last.Level.Context), written = TypeAt(last.Level.Assembly, named, last.Declared.Context);
                (CodeAssembly assembly, TypeDefinitionHandle type) = DefinitionOf(listed, last.Level.Assembly);
                CilContext declared = new(written.Arguments, []);
                string arguments = CilContext.TextOf(listed.Arguments);
                if (assembly == wanted.Assembly && type == wanted.DeclaringType) yield return (arguments, declared);
                if (seen.Add((assembly, type, arguments, CilContext.TextOf(written.Arguments)))) open.Push((new Level(assembly, type, new CilContext(listed.Arguments, [])), new Level(assembly, type, declared)));
            }
        }
    }

    /// <summary>
    /// The last override of a method, on the way from the class that has it to the type itself. An override takes the place of the nearest method above it with the name and the types, and that can be
    /// another one: a method that hides this one with <c>new</c>, or one with other types that only the type arguments make the same.
    /// </summary>
    private static CilMethod LastOf((int At, CilMethod Method) found, List<Level> levels, bool isOfStruct, NotModeledException doubt)
    {
        CilMethod last = found.Method;
        if (found.At < 0 && !isOfStruct) throw doubt;
        if (!last.IsVirtual) return last;
        var filled = new List<CilMethod> { last };
        for (int i = (isOfStruct ? levels.Count : found.At) - 1; i >= 0 && !last.IsFinal; i--)
        {
            // An override with another result names the method of the base class.
            if (filled.Any(m => NamedFor(m, levels[i], doubt).Any())) throw doubt;
            List<Level> declared = LevelsOf(levels[i].Declared);
            CilMethod[] overrides = [.. declared[0].Methods.Where(m => m.IsVirtual && !m.IsStatic && !m.IsNewSlot && m.Name == last.Name && Overrides(m, declared))];
            if (overrides.Length > 1) throw doubt;
            if (overrides.Length == 1) filled.Add(last = new CilMethod(overrides[0].Assembly, overrides[0].Handle, levels[i].Context));

            bool Overrides(CilMethod method, List<Level> above)
            {
                // The base classes of a struct are not generic, and it is right below them.
                if (isOfStruct) return DeclaredSignature.IsSame(method.Signature, found.Method.Signature);
                foreach (Level level in above.Skip(1))
                {
                    CilMethod[] same = [.. level.Methods.Where(m => !m.IsStatic && m.Name == method.Name && DeclaredSignature.IsSame(m.Signature, method.Signature))];
                    if (same.Length > 1) throw doubt;
                    if (same is [{ IsVirtual: true } nearest]) return nearest.Assembly == last.Assembly && nearest.Handle == last.Handle;
                }
                return false;
            }
        }
        return last;
    }

    private bool IsFinal => (_definition.Attributes & MethodAttributes.Final) != 0;
}

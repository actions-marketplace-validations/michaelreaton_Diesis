// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Reflection.PortableExecutable;
using System.Security.Cryptography;
using System.Text;
using System.Text.RegularExpressions;

namespace Diesis.Proving;

/// <summary>What a class of tests can reach.</summary>
/// <param name="Name">The class as the names of its tests begin, with <c>+</c> before a class inside of another.</param>
/// <param name="Hash">Of all compiled code of the project that a test in it can reach. As long as it is the same, that code is the same.</param>
/// <param name="Asks">What that code asks of the world outside: words of <see cref="OutsideWorld.Kinds"/>, or names of packages and types whose code is not known. With each, where that is.</param>
internal sealed record ReachedClass(string Name, string Hash, IReadOnlyDictionary<string, string> Asks);

/// <summary>
/// Follows compiled code of a project from its tests: each method called, each type named with its static constructor and all that can be called in it through another type.
/// Where code looks for other code by itself, all code of the project is reached. It would rather reach too much than too little.
/// </summary>
internal sealed partial class TestReach : IDisposable
{
    /// <summary>A place in the code of the project.</summary>
    private enum Kind
    {
        /// <summary>A method.</summary>
        Method,

        /// <summary>A static field.</summary>
        Field,

        /// <summary>A type that is named: what an object of it holds, its static constructor, and its virtual methods.</summary>
        Type,

        /// <summary>A type with everything in it.</summary>
        WholeType,

        /// <summary>A type with everything in it and in the types of its fields and properties, as a serializer goes through them.</summary>
        DeepType,

        /// <summary>All types that are named on the way, each as a <see cref="DeepType"/>: unknown code has been given an object that can be of any of them.</summary>
        AnyObject,

        /// <summary>All code of the project.</summary>
        Everything,
    }

    private readonly record struct Place(Kind Kind, ReachAssembly? In, EntityHandle Handle);

    private sealed record Found(byte[] Hash, HashSet<Place> To, HashSet<string> Asks);

    /// <summary>The same with numbers for the places.</summary>
    private readonly record struct Step(Place Place, int[] To, string[] Asks);

    /// <summary>These say what the compiler has done, and name its own types, whose numbers change with every method before them.</summary>
    private static readonly HashSet<string> s_silentAttributes =
    [
        "System.Runtime.CompilerServices.NullableAttribute", "System.Runtime.CompilerServices.NullableContextAttribute", "System.Runtime.CompilerServices.CompilerGeneratedAttribute",
        "System.Runtime.CompilerServices.AsyncStateMachineAttribute", "System.Runtime.CompilerServices.IteratorStateMachineAttribute", "System.Runtime.CompilerServices.AsyncIteratorStateMachineAttribute",
        "System.Runtime.CompilerServices.IsReadOnlyAttribute", "System.Diagnostics.DebuggerHiddenAttribute", "System.Diagnostics.DebuggerStepThroughAttribute", "System.Diagnostics.DebuggerBrowsableAttribute",
    ];

    private static readonly Place s_everything = new(Kind.Everything, null, default), s_anyObject = new(Kind.AnyObject, null, default);

    private readonly ReachAssembly _tests;
    private readonly Dictionary<string, ReachAssembly> _assemblies;
    private readonly Dictionary<Place, int> _numbers = [];
    private readonly List<Place> _places = [];
    private readonly List<Step?> _steps = [];
    private readonly List<byte[]> _hashes = [];

    /// <param name="tests">The file with the tests.</param>
    /// <param name="others">The files with the other code of the project.</param>
    /// <exception cref="BadImageFormatException">One of them is not compiled code.</exception>
    public TestReach(string tests, IEnumerable<string> others)
    {
        _tests = new ReachAssembly(tests);
        _assemblies = new Dictionary<string, ReachAssembly> { [_tests.Name] = _tests };
        foreach (string other in others)
        {
            var assembly = new ReachAssembly(other);
            if (!_assemblies.TryAdd(assembly.Name, assembly)) assembly.Dispose();
        }
        foreach (ReachAssembly assembly in _assemblies.Values) assembly.Others = _assemblies;
    }

    public void Dispose()
    {
        foreach (ReachAssembly assembly in _assemblies.Values) assembly.Dispose();
    }

    /// <summary>Every class in the file with the tests that is not made by the compiler. Whether it has tests is not asked.</summary>
    public IEnumerable<ReachedClass> Classes()
    {
        MetadataReader metadata = _tests.Metadata;
        // What a framework runs or reads before any test, whichever that is.
        Place[] always = [.. _assemblies.Values.Select(static a => new Place(Kind.Type, a, MetadataTokens.TypeDefinitionHandle(1))), .. metadata.TypeDefinitions.Where(RunsForAll).Select(t => new Place(Kind.WholeType, _tests, t))];
        var assembly = new Found([], [], []);
        foreach (ReachAssembly a in _assemblies.Values)
        {
            var text = new ReachText();
            Attributes(a, text, a.Metadata.GetAssemblyDefinition().GetCustomAttributes(), assembly, all: false);
            Attributes(a, text, a.Metadata.GetModuleDefinition().GetCustomAttributes(), assembly, all: false);
            a.Resources(text.Add);
            assembly = assembly with { Hash = SHA256.HashData([.. assembly.Hash, .. text.Hash()]) };
        }
        var reached = new List<(string Name, int[] Places, SortedDictionary<string, string> Asks)>();
        foreach (TypeDefinitionHandle type in metadata.TypeDefinitions)
        {
            string name = _tests.NameOf(type);
            if (!name.Contains('<', StringComparison.Ordinal)) reached.Add(Follow(name, [new Place(Kind.WholeType, _tests, type), .. always, .. assembly.To], assembly));
        }

        // In the order of the hashes, which does not depend on the numbers that the places were given.
        int[] order = [.. Enumerable.Range(0, _hashes.Count)];
        Array.Sort(order, (a, b) => _hashes[a].AsSpan().SequenceCompareTo(_hashes[b]));
        var rank = new int[order.Length];
        for (int i = 0; i < order.Length; i++) rank[order[i]] = i;
        foreach ((string name, int[] places, SortedDictionary<string, string> asks) in reached)
        {
            using var hash = IncrementalHash.CreateHash(HashAlgorithmName.SHA256);
            hash.AppendData(assembly.Hash);
            int[] ranks = Array.ConvertAll(places, p => rank[p]);
            Array.Sort(ranks);
            var all = new byte[ranks.Length * SHA256.HashSizeInBytes];
            for (int i = 0; i < ranks.Length; i++) _hashes[order[ranks[i]]].CopyTo(all, i * SHA256.HashSizeInBytes);
            hash.AppendData(all);
            yield return new ReachedClass(name, Convert.ToHexString(hash.GetHashAndReset()), asks);
        }
    }

    private (string, int[], SortedDictionary<string, string>) Follow(string name, IEnumerable<Place> from, Found assembly)
    {
        // From where each place was reached first.
        var above = new Dictionary<int, int>();
        var places = new List<int>();
        var asks = new SortedDictionary<string, string>(StringComparer.Ordinal);
        foreach (string ask in assembly.Asks) asks[ask] = "an attribute of the assembly";
        int anyObject = Number(s_anyObject);
        foreach (Place place in from) Go(Number(place), -1);
        for (int i = 0; i < places.Count; i++)
        {
            int at = places[i];
            Step step = Look(at);
            foreach (string ask in step.Asks)
                if (!asks.ContainsKey(ask)) asks[ask] = Way(at);
            foreach (int next in step.To) Go(next, at);
            if (at == anyObject)
                foreach (int type in places.Where(p => _places[p].Kind == Kind.Type).ToArray()) Go(Number(_places[type] with { Kind = Kind.DeepType }), at);
            else if (step.Place.Kind == Kind.Type && above.ContainsKey(anyObject)) Go(Number(step.Place with { Kind = Kind.DeepType }), anyObject);
        }
        return (name, [.. places], asks);

        void Go(int next, int before)
        {
            if (above.TryAdd(next, before)) places.Add(next);
        }

        string Way(int place)
        {
            string at = Text(place);
            for (int step = place; step >= 0; step = above[step])
                if (_places[step].Kind == Kind.Everything) return $"{at}, with all other code, as {(above[step] >= 0 ? Text(above[step]) : "an attribute")} may look for any of it";
            return at;
        }

        string Text(int place) => _places[place].In is { } a ? a.NameWithMember(_places[place].Handle) : "";
    }

    private int Number(Place place)
    {
        if (_numbers.TryGetValue(place, out int number)) return number;
        _numbers[place] = number = _places.Count;
        _places.Add(place);
        _steps.Add(null);
        _hashes.Add([]);
        return number;
    }

    private Step Look(int number)
    {
        if (_steps[number] is { } known) return known;
        Found found = Look(_places[number]);
        var step = new Step(_places[number], [.. found.To.Select(Number)], [.. found.Asks]);
        _steps[number] = step;
        _hashes[number] = found.Hash;
        return step;
    }

    private bool RunsForAll(TypeDefinitionHandle type)
    {
        TypeDefinition definition = _tests.Metadata.GetTypeDefinition(type);
        return Named(definition.GetCustomAttributes()) || definition.GetMethods().Any(m => Named(_tests.Metadata.GetMethodDefinition(m).GetCustomAttributes()));

        bool Named(CustomAttributeHandleCollection attributes) => attributes.Any(a => _tests.AttributeName(a) is var name
            && (name.Contains("CollectionDefinition", StringComparison.Ordinal) || name.Contains("SetUpFixture", StringComparison.Ordinal) || name.Contains("AssemblyInitialize", StringComparison.Ordinal) || name.Contains("AssemblyCleanup", StringComparison.Ordinal)
                || name.Contains("GlobalTest", StringComparison.Ordinal)));
    }

    private Found Look(Place place)
    {
        var found = new Found([], [], []);
        var text = new ReachText();
        text.Add(place.Kind.ToString());
        switch (place.Kind)
        {
            case Kind.Everything:
                foreach (ReachAssembly a in _assemblies.Values)
                {
                    // Code that looks at code can also see the version.
                    text.Add(a.Name).Add(a.Metadata.GetAssemblyDefinition().Version.ToString()).Add(a.Described());
                    Attributes(a, text, a.Metadata.GetAssemblyDefinition().GetCustomAttributes(), found, all: true);
                    foreach (TypeDefinitionHandle type in a.Metadata.TypeDefinitions) found.To.Add(new Place(Kind.WholeType, a, type));
                }
                break;
            case Kind.AnyObject:
                break;
            case Kind.Field:
                Field(place.In!, (FieldDefinitionHandle)place.Handle, text, found);
                break;
            case Kind.Method:
                Method(place.In!, (MethodDefinitionHandle)place.Handle, text, found);
                break;
            default:
                Type(place, text, found);
                break;
        }
        return found with { Hash = text.Hash() };
    }

    private void Type(Place place, ReachText text, Found found)
    {
        ReachAssembly a = place.In!;
        var handle = (TypeDefinitionHandle)place.Handle;
        TypeDefinition type = a.Metadata.GetTypeDefinition(handle);
        text.Add(a.Name).Add(a.TextOf(handle)).Add((int)type.Attributes);
        bool whole = place.Kind != Kind.Type;
        if (whole) found.To.Add(new Place(Kind.Type, a, handle));
        if (place.Kind == Kind.DeepType) found.To.Add(new Place(Kind.WholeType, a, handle));

        foreach (MethodDefinitionHandle method in type.GetMethods())
        {
            MethodDefinition definition = a.Metadata.GetMethodDefinition(method);
            if (whole || (definition.Attributes & MethodAttributes.Virtual) != 0 || a.Metadata.StringComparer.Equals(definition.Name, ".cctor")) found.To.Add(new Place(Kind.Method, a, method));
            if (place.Kind == Kind.DeepType) Mention(a, definition, found, Kind.DeepType);
        }
        // Static methods of an interface are only tied to their bodies here.
        foreach (MethodImplementationHandle tie in type.GetMethodImplementations())
        {
            MethodImplementation implementation = a.Metadata.GetMethodImplementation(tie);
            if (implementation.MethodBody.Kind == HandleKind.MethodDefinition) found.To.Add(new Place(Kind.Method, a, implementation.MethodBody));
        }
        if (whole)
            foreach (TypeDefinitionHandle inside in type.GetNestedTypes()) found.To.Add(new Place(Kind.WholeType, a, inside));

        TypeLayout layout = type.GetLayout();
        text.Add(layout.Size).Add(layout.PackingSize);
        bool isEnum = !type.BaseType.IsNil && a.NameOf(type.BaseType) == "System.Enum";
        foreach (FieldDefinitionHandle field in type.GetFields())
        {
            // A static field counts where it is used. The names of an enum are what it prints.
            if ((a.Metadata.GetFieldDefinition(field).Attributes & FieldAttributes.Static) == 0 || isEnum) Field(a, field, text, found);
            else if (whole) found.To.Add(new Place(Kind.Field, a, field));
            if (place.Kind == Kind.DeepType) Mention(a, ReachAssembly.TypesIn(a.Metadata.GetFieldDefinition(field)), found, Kind.DeepType);
        }
        if (!type.BaseType.IsNil)
        {
            text.Add(a.TextOf(type.BaseType));
            Mention(a, a.TypesIn(type.BaseType), found, place.Kind);
        }
        foreach (InterfaceImplementationHandle one in type.GetInterfaceImplementations())
        {
            EntityHandle face = a.Metadata.GetInterfaceImplementation(one).Interface;
            text.Add(a.TextOf(face));
            Mention(a, a.TypesIn(face), found, place.Kind);
        }
        Attributes(a, text, type.GetCustomAttributes(), found, all: true);
        Generic(a, type.GetGenericParameters(), text, found);
        if (whole) Members(a, type, text, found);
    }

    /// <summary>What code sees that goes through the members of a type: in which order they stand, and the properties and events, which no instruction names.</summary>
    private void Members(ReachAssembly a, TypeDefinition type, ReachText text, Found found)
    {
        foreach (MethodDefinitionHandle method in type.GetMethods()) text.Add(a.TextOf(method));
        foreach (FieldDefinitionHandle field in type.GetFields()) text.Add(a.TextOf(field));
        foreach (PropertyDefinitionHandle one in type.GetProperties())
        {
            PropertyDefinition property = a.Metadata.GetPropertyDefinition(one);
            PropertyAccessors ways = property.GetAccessors();
            Add(text.Add(a.Metadata.GetString(property.Name)).Add((int)property.Attributes), property.DecodeSignature(a.Text, null));
            text.Add(ways.Getter.IsNil ? "" : a.TextOf(ways.Getter)).Add(ways.Setter.IsNil ? "" : a.TextOf(ways.Setter));
            if (!property.GetDefaultValue().IsNil) text.Add(a.Metadata.GetBlobBytes(a.Metadata.GetConstant(property.GetDefaultValue()).Value));
            Attributes(a, text, property.GetCustomAttributes(), found, all: true);
        }
        foreach (EventDefinitionHandle one in type.GetEvents())
        {
            EventDefinition happens = a.Metadata.GetEventDefinition(one);
            text.Add(a.Metadata.GetString(happens.Name)).Add((int)happens.Attributes).Add(a.TextOf(happens.Type));
            Attributes(a, text, happens.GetCustomAttributes(), found, all: true);
        }
    }

    private void Generic(ReachAssembly a, GenericParameterHandleCollection parameters, ReachText text, Found found)
    {
        foreach (GenericParameterHandle one in parameters)
        {
            GenericParameter parameter = a.Metadata.GetGenericParameter(one);
            text.Add(a.Metadata.GetString(parameter.Name)).Add((int)parameter.Attributes);
            foreach (GenericParameterConstraintHandle constraint in parameter.GetConstraints()) text.Add(a.TextOf(a.Metadata.GetGenericParameterConstraint(constraint).Type));
            Attributes(a, text, parameter.GetCustomAttributes(), found, all: true);
        }
    }

    private void Field(ReachAssembly a, FieldDefinitionHandle handle, ReachText text, Found found)
    {
        FieldDefinition field = a.Metadata.GetFieldDefinition(handle);
        text.Add(a.TextOf(handle)).Add((int)field.Attributes).Add(field.DecodeSignature(a.Text, null)).Add(field.GetOffset());
        if (!field.GetDefaultValue().IsNil) text.Add(a.Metadata.GetBlobBytes(a.Metadata.GetConstant(field.GetDefaultValue()).Value));
        if (!field.GetMarshallingDescriptor().IsNil) text.Add(a.Metadata.GetBlobBytes(field.GetMarshallingDescriptor()));
        if (field.GetRelativeVirtualAddress() is not 0 and int address) text.Add(a.DataAt(address, field));
        Mention(a, ReachAssembly.TypesIn(field), found, Kind.Type);
        Attributes(a, text, field.GetCustomAttributes(), found, all: true);
    }

    private void Method(ReachAssembly a, MethodDefinitionHandle handle, ReachText text, Found found)
    {
        MethodDefinition method = a.Metadata.GetMethodDefinition(handle);
        found.To.Add(new Place(Kind.Type, a, method.GetDeclaringType()));
        text.Add(a.Name).Add(a.TextOf(handle)).Add((int)method.Attributes).Add((int)method.ImplAttributes);
        foreach (ParameterHandle one in method.GetParameters())
        {
            Parameter parameter = a.Metadata.GetParameter(one);
            // Test frameworks print the name, and whatever makes objects looks for a value with it.
            text.Add(parameter.SequenceNumber).Add((int)parameter.Attributes).Add(a.Metadata.GetString(parameter.Name));
            if (!parameter.GetDefaultValue().IsNil) text.Add(a.Metadata.GetBlobBytes(a.Metadata.GetConstant(parameter.GetDefaultValue()).Value));
            Attributes(a, text, parameter.GetCustomAttributes(), found, all: true);
        }
        Attributes(a, text, method.GetCustomAttributes(), found, all: true);
        Generic(a, method.GetGenericParameters(), text, found);
        if (method.RelativeVirtualAddress == 0)
        {
            // .NET itself makes the bodies for delegates.
            if ((method.ImplAttributes & MethodImplAttributes.CodeTypeMask) == MethodImplAttributes.Runtime) return;
            if ((method.Attributes & MethodAttributes.PinvokeImpl) != 0) found.Asks.Add(OutsideWorld.NativeCode);
            // .NET finds the body by a name.
            else if ((method.Attributes & MethodAttributes.Abstract) == 0) found.To.Add(s_everything);
            return;
        }
        if ((method.ImplAttributes & MethodImplAttributes.CodeTypeMask) != MethodImplAttributes.IL)
        {
            found.Asks.Add(OutsideWorld.NativeCode);
            return;
        }
        MethodBodyBlock body = a.File.GetMethodBody(method.RelativeVirtualAddress);
        text.Add(body.LocalVariablesInitialized ? 1 : 0);
        if (!body.LocalSignature.IsNil)
        {
            StandaloneSignature locals = a.Metadata.GetStandaloneSignature(body.LocalSignature);
            foreach (string type in locals.DecodeLocalSignature(a.Text, null)) text.Add(type);
            var named = new List<EntityHandle>();
            locals.DecodeLocalSignature(new TypesNamed(named), null);
            Mention(a, named, found, Kind.Type);
        }
        foreach (ExceptionRegion region in body.ExceptionRegions)
        {
            text.Add((int)region.Kind).Add(region.TryOffset).Add(region.TryLength).Add(region.HandlerOffset).Add(region.HandlerLength).Add(region.FilterOffset);
            if (region.CatchType.IsNil) continue;
            text.Add(a.TextOf(region.CatchType));
            Mention(a, a.TypesIn(region.CatchType), found, Kind.Type);
        }
        List<CilInstruction> code = CilCode.Read(body.GetILReader(), "a method");
        HandedOver? handed = null;
        for (int i = 0; i < code.Count; i++)
        {
            CilInstruction instruction = code[i];
            int call = i;
            text.Add((int)instruction.Operation);
            if (instruction.Operation == ILOpCode.Ldstr) text.Add(a.Metadata.GetUserString(MetadataTokens.UserStringHandle((int)instruction.Operand & 0xFFFFFF)));
            else if (HasToken(instruction.Operation)) Token(a, MetadataTokens.EntityHandle((int)instruction.Operand), instruction.Operation, text, found, n => (handed ??= new HandedOver(a, method, body, code)).Before(call, n));
            else
            {
                text.Add(instruction.Operand);
                foreach (int target in instruction.Targets) text.Add(target);
            }
        }
    }

    private static bool HasToken(ILOpCode operation) => operation is ILOpCode.Jmp or ILOpCode.Call or ILOpCode.Calli or ILOpCode.Callvirt or ILOpCode.Newobj or ILOpCode.Cpobj or ILOpCode.Ldobj or ILOpCode.Castclass or ILOpCode.Isinst
        or ILOpCode.Unbox or ILOpCode.Unbox_any or ILOpCode.Ldfld or ILOpCode.Ldflda or ILOpCode.Stfld or ILOpCode.Ldsfld or ILOpCode.Ldsflda or ILOpCode.Stsfld or ILOpCode.Stobj or ILOpCode.Box or ILOpCode.Newarr or ILOpCode.Ldelema
        or ILOpCode.Ldelem or ILOpCode.Stelem or ILOpCode.Refanyval or ILOpCode.Mkrefany or ILOpCode.Ldtoken or ILOpCode.Ldftn or ILOpCode.Ldvirtftn or ILOpCode.Initobj or ILOpCode.Constrained or ILOpCode.Sizeof;

    private static void Token(ReachAssembly a, EntityHandle token, ILOpCode operation, ReachText text, Found found, Func<int, string?[]> arguments, bool closed = true)
    {
        switch (token.Kind)
        {
            case HandleKind.TypeDefinition or HandleKind.TypeReference or HandleKind.TypeSpecification:
                text.Add(a.TextOf(token));
                Mention(a, a.TypesIn(token), found, operation == ILOpCode.Ldtoken ? Kind.DeepType : Kind.Type);
                break;
            case HandleKind.FieldDefinition:
                text.Add(a.TextOf((FieldDefinitionHandle)token));
                Use(a, (FieldDefinitionHandle)token, found);
                break;
            case HandleKind.MethodDefinition:
                text.Add(a.TextOf((MethodDefinitionHandle)token));
                Call(a, (MethodDefinitionHandle)token, found);
                break;
            case HandleKind.StandaloneSignature:
                Add(text, a.Metadata.GetStandaloneSignature((StandaloneSignatureHandle)token).DecodeMethodSignature(a.Text, null));
                break;
            case HandleKind.MethodSpecification:
            {
                MethodSpecification generic = a.Metadata.GetMethodSpecification((MethodSpecificationHandle)token);
                ImmutableArray<string> types = generic.DecodeSignature(a.Text, null);
                foreach (string type in types) text.Add(type);
                var named = new List<EntityHandle>();
                generic.DecodeSignature(new TypesNamed(named), null);
                Mention(a, named, found, generic.Method.Kind == HandleKind.MemberReference && LooksInside(a, a.Metadata.GetMemberReference((MemberReferenceHandle)generic.Method).Parent) ? Kind.DeepType : Kind.Type);
                Token(a, generic.Method, operation, text, found, arguments, types.All(IsWritten) && named.TrueForAll(t => IsClosed(a, t)));
                break;
            }
            case HandleKind.MemberReference:
                Member(a, a.Metadata.GetMemberReference((MemberReferenceHandle)token), text, found, arguments, closed);
                break;
            default:
                throw new BadImageFormatException("An instruction names something that is no code.");
        }
    }

    private static ReachText Add(ReachText text, MethodSignature<string> signature)
    {
        text.Add(signature.Header.RawValue).Add(signature.GenericParameterCount).Add(signature.ReturnType).Add(signature.RequiredParameterCount);
        foreach (string type in signature.ParameterTypes) text.Add(type);
        return text;
    }

    /// <summary>Whether code outside of the project may go through the fields and properties of a type that it is given: all of it but .NET's own collections and the like, and test frameworks.</summary>
    private static bool LooksInside(ReachAssembly a, EntityHandle parent)
        => a.OuterOf(parent) is { Kind: HandleKind.TypeReference } type && a.Find(type) is null && !OutsideWorld.IsTestFramework(a.ScopeOf(type)) 
            && (OutsideWorld.MakesObjects(a.NameOf(type)) || OutsideWorld.AskedBy(a.ScopeOf(type), a.NameOf(type), "", 0) is not null);

    private static void Member(ReachAssembly a, MemberReference member, ReachText text, Found found, Func<int, string?[]> arguments, bool closed = true)
    {
        string name = a.Metadata.GetString(member.Name);
        bool isField = member.GetKind() == MemberReferenceKind.Field;
        MethodSignature<string> signature = isField ? default : member.DecodeMethodSignature(a.Text, null);
        if (!isField) Add(text, signature);
        if (member.Parent.Kind == HandleKind.MethodDefinition)
        {
            text.Add(a.TextOf((MethodDefinitionHandle)member.Parent));
            Call(a, (MethodDefinitionHandle)member.Parent, found);
            return;
        }
        text.Add(a.TextOf(member.Parent));
        Mention(a, a.TypesIn(member.Parent), found, LooksInside(a, member.Parent) ? Kind.DeepType : Kind.Type);
        // An array has no type of its own in a file.
        if (a.OuterOf(member.Parent) is not { } outer)
        {
            text.Add(name);
            return;
        }
        (ReachAssembly In, EntityHandle Type)? at = outer.Kind == HandleKind.TypeDefinition ? (a, outer) : a.Find(outer) is { } other ? (other.In, other.Type) : null;
        // What a type does not have itself, one above it has.
        while (at is { } here && here.Type.Kind == HandleKind.TypeDefinition)
        {
            TypeDefinition type = here.In.Metadata.GetTypeDefinition((TypeDefinitionHandle)here.Type);
            bool any = false;
            if (isField)
            {
                foreach (FieldDefinitionHandle field in here.In.FieldsOf((TypeDefinitionHandle)here.Type)[name])
                {
                    text.Add(here.In.TextOf(field));
                    Use(here.In, field, found);
                    any = true;
                }
            }
            else
            {
                foreach (MethodDefinitionHandle method in here.In.MethodsOf((TypeDefinitionHandle)here.Type)[name])
                {
                    text.Add(here.In.TextOf(method));
                    Call(here.In, method, found);
                    any = true;
                }
            }
            if (any) return;
            if (type.BaseType.IsNil || here.In.OuterOf(type.BaseType) is not { } above) break;
            at = above.Kind == HandleKind.TypeDefinition ? (here.In, above) : here.In.Find(above) is { } found2 ? (found2.In, found2.Type) : (here.In, above);
        }
        (ReachAssembly from, EntityHandle foreign) = at ?? (a, outer);
        text.Add(name);
        if (foreign.Kind != HandleKind.TypeReference)
        {
            found.To.Add(s_everything);
            return;
        }
        string assembly = from.ScopeOf(foreign);
        if (OutsideWorld.AskedBy(assembly, from.NameOf(foreign), name, isField ? 0 : signature.ParameterTypes.Length) is not { } asks) return;
        if (asks == OutsideWorld.Reflection)
        {
            found.To.Add(s_everything);
            return;
        }
        found.Asks.Add(asks);
        if (OutsideWorld.Kinds.Contains(asks) || isField) return;
        bool typeClosed = member.Parent.Kind != HandleKind.TypeSpecification || (IsWritten(a.TextOf(member.Parent)) && a.TypesIn(member.Parent).TrueForAll(t => t == outer || IsClosed(a, t)));
        if (!signature.ParameterTypes.Any(IsOpen)) return;
        // Unknown code that is given an object can look at all that is in it.
        string?[] handed = arguments(signature.ParameterTypes.Length);
        for (int i = 0; i < handed.Length; i++)
        {
            if (!IsOpen(signature.ParameterTypes[i])) continue;
            if (handed[i] is { } type && IsPlain(type)) continue;
            // Of these there are no others with more in them.
            if (handed[i] is { } one && from.Types.TryGetValue(one, out TypeDefinitionHandle own) && (from.Metadata.GetTypeDefinition(own).Attributes & TypeAttributes.Sealed) != 0) found.To.Add(new Place(Kind.DeepType, from, own));
            else found.To.Add(s_anyObject);
        }

        // An object, or whatever type the call was made with. What a package has declared itself it uses through the methods that it has declared.
        // Two marks stand for a type argument of the method, and one for that of its type.
        bool IsOpen(string type) => type.Contains("System.Object", StringComparison.Ordinal)
            || (!type.StartsWith($"[{assembly}]", StringComparison.Ordinal) && ((!closed && type.Contains("!!", StringComparison.Ordinal)) || (!typeClosed && type.Replace("!!", "", StringComparison.Ordinal).Contains('!', StringComparison.Ordinal))));

        static bool IsPlain(string type) => type is "null" or "System.String" or "System.Boolean" or "System.Char" or "System.SByte" or "System.Byte" or "System.Int16" or "System.UInt16" or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64"
            or "System.Single" or "System.Double" or "System.IntPtr" or "System.UIntPtr";
    }

    /// <summary>Whether a type argument is known here: neither any object nor a type parameter of the code around it.</summary>
    private static bool IsWritten(string type) => !type.Contains('!', StringComparison.Ordinal) && !type.Contains("System.Object", StringComparison.Ordinal);

    /// <summary>Whether an object of a type cannot be of another type with more in it.</summary>
    private static bool IsClosed(ReachAssembly a, EntityHandle type)
    {
        (ReachAssembly In, TypeDefinitionHandle Type)? own = type.Kind == HandleKind.TypeDefinition ? (a, (TypeDefinitionHandle)type) : a.Find(type);
        return own is { } of ? (of.In.Metadata.GetTypeDefinition(of.Type).Attributes & TypeAttributes.Sealed) != 0 : OutsideWorld.IsClosed(a.NameOf(type));
    }

    private static void Use(ReachAssembly a, FieldDefinitionHandle field, Found found)
    {
        FieldDefinition definition = a.Metadata.GetFieldDefinition(field);
        found.To.Add(new Place(Kind.Type, a, definition.GetDeclaringType()));
        if ((definition.Attributes & FieldAttributes.Static) != 0) found.To.Add(new Place(Kind.Field, a, field));
    }

    /// <summary>
    /// What may run instead of a virtual method needs no search: an object of another type has to be made first, and then that type is named somewhere on the way, with all its virtual methods.
    /// </summary>
    private static void Call(ReachAssembly a, MethodDefinitionHandle method, Found found) => found.To.Add(new Place(Kind.Method, a, method));

    private static void Mention(ReachAssembly a, MethodDefinition method, Found found, Kind kind)
    {
        var named = new List<EntityHandle>();
        method.DecodeSignature(new TypesNamed(named), null);
        Mention(a, named, found, kind);
    }

    private static void Mention(ReachAssembly a, IEnumerable<EntityHandle> types, Found found, Kind kind)
    {
        foreach (EntityHandle type in types)
        {
            if (type.Kind == HandleKind.TypeDefinition) found.To.Add(new Place(kind, a, type));
            else if (a.Find(type) is { } other) found.To.Add(new Place(kind, other.In, other.Type));
        }
    }

    /// <param name="a">Where they are.</param>
    /// <param name="text">Gets what they say.</param>
    /// <param name="attributes">The attributes.</param>
    /// <param name="found">Gets the types that they name.</param>
    /// <param name="all">Whether to look also at those that say which version this is, and what the build was called. They change with every commit, and only code that looks for them sees them.</param>
    private void Attributes(ReachAssembly a, ReachText text, CustomAttributeHandleCollection attributes, Found found, bool all)
    {
        foreach (CustomAttributeHandle handle in attributes)
        {
            CustomAttribute attribute = a.Metadata.GetCustomAttribute(handle);
            string name = a.AttributeName(handle);
            if (s_silentAttributes.Contains(name)) continue;
            if (!all && (name.StartsWith("System.Reflection.Assembly", StringComparison.Ordinal) || name.StartsWith("System.Runtime.CompilerServices.", StringComparison.Ordinal))) continue;
            byte[] value = a.Metadata.GetBlobBytes(attribute.Value);
            text.Add(name).Add(value);
            EntityHandle type = a.AttributeType(handle);
            if (type.Kind == HandleKind.TypeReference && a.Find(type) is null)
            {
                string assembly = a.ScopeOf(type);
                if (OutsideWorld.IsTestFramework(assembly) && OutsideWorld.AskedBy(assembly, name, "", 0) is { } asks and not OutsideWorld.Reflection) found.Asks.Add(asks);
            }
            Mention(a, a.TypesIn(type), found, Kind.WholeType);
            // A type in an attribute stands there as a text, with its length before it, which can look like a letter.
            foreach (Match word in Word().Matches(Encoding.UTF8.GetString(value)))
                foreach (ReachAssembly one in _assemblies.Values)
                    if (one.Types.TryGetValue(word.Value, out TypeDefinitionHandle named) || one.Types.TryGetValue(word.Value[1..], out named)) found.To.Add(new Place(Kind.WholeType, one, named));
        }
    }

    [GeneratedRegex(@"[\w.+`<>$|=-]+", RegexOptions.CultureInvariant)]
    private static partial Regex Word();

    /// <summary>Collects parts in such a way that different parts never look alike.</summary>
    private sealed class ReachText
    {
        private readonly StringBuilder _text = new();

        public ReachText Add(string part)
        {
            _text.Append(part.Length).Append(':').Append(part);
            return this;
        }

        public ReachText Add(long number)
        {
            _text.Append(number).Append(';');
            return this;
        }

        public ReachText Add(byte[] part) => Add(Convert.ToHexString(part));

        // Bytes of UTF-16, in which also a broken text has a form of its own.
        public byte[] Hash()
        {
            using var hash = IncrementalHash.CreateHash(HashAlgorithmName.SHA256);
            foreach (ReadOnlyMemory<char> chunk in _text.GetChunks()) hash.AppendData(System.Runtime.InteropServices.MemoryMarshal.AsBytes(chunk.Span));
            return hash.GetHashAndReset();
        }
    }
}

/// <summary>A file with code of the project, and names for what is in it that stay the same when something else is added.</summary>
internal sealed partial class ReachAssembly : IDisposable
{
    private readonly Dictionary<EntityHandle, string> _texts = [];
    private readonly Dictionary<EntityHandle, string> _names = [];
    private readonly Dictionary<TypeDefinitionHandle, ILookup<string, MethodDefinitionHandle>> _methods = [];
    private readonly Dictionary<TypeDefinitionHandle, ILookup<string, FieldDefinitionHandle>> _fields = [];

    public PEReader File { get; }

    public MetadataReader Metadata { get; }

    public string Name { get; }

    public Dictionary<string, TypeDefinitionHandle> Types { get; } = [];

    /// <summary>All files of the project by name, this one too.</summary>
    public IReadOnlyDictionary<string, ReachAssembly> Others { get; set; } = new Dictionary<string, ReachAssembly>();

    public TypeTexts Text { get; }

    public ReachAssembly(string path)
    {
        // Read whole, so that a build is not held up.
        File = new PEReader(ImmutableArray.Create(System.IO.File.ReadAllBytes(path)));
        if (!File.HasMetadata) throw new BadImageFormatException($"{path} is no .NET assembly.");
        Metadata = File.GetMetadataReader();
        Name = Metadata.GetString(Metadata.GetAssemblyDefinition().Name);
        Text = new TypeTexts(this);
        foreach (TypeDefinitionHandle type in Metadata.TypeDefinitions) Types.TryAdd(NameOf(type), type);
    }

    public void Dispose() => File.Dispose();

    /// <summary>A hash of all that describes the code in the file, as code can read it that looks for code. The number that each build gets is left out: it changes also with a comment.</summary>
    public byte[] Described()
    {
        byte[] all = [.. File.GetMetadata().GetContent()];
        all.AsSpan(Metadata.GetHeapMetadataOffset(HeapIndex.Guid), Metadata.GetHeapSize(HeapIndex.Guid)).Clear();
        return SHA256.HashData(all);
    }

    /// <summary>The name as it is in the file, without type arguments.</summary>
    public string NameOf(EntityHandle type)
    {
        if (_names.TryGetValue(type, out string? known)) return known;
        string name;
        switch (type.Kind)
        {
            case HandleKind.TypeDefinition:
            {
                TypeDefinition definition = Metadata.GetTypeDefinition((TypeDefinitionHandle)type);
                name = Join(definition.GetDeclaringType(), definition.Namespace, definition.Name);
                break;
            }
            case HandleKind.TypeReference:
            {
                TypeReference reference = Metadata.GetTypeReference((TypeReferenceHandle)type);
                name = Join(reference.ResolutionScope.Kind == HandleKind.TypeReference ? reference.ResolutionScope : default, reference.Namespace, reference.Name);
                break;
            }
            default:
                name = OuterOf(type) is { } outer ? NameOf(outer) : "";
                break;
        }
        return _names[type] = name;

        string Join(EntityHandle outer, StringHandle space, StringHandle own)
            => !outer.IsNil ? $"{NameOf(outer)}+{Metadata.GetString(own)}" : space.IsNil ? Metadata.GetString(own) : $"{Metadata.GetString(space)}.{Metadata.GetString(own)}";
    }

    /// <summary>For people: a type, or a member with the type before it.</summary>
    public string NameWithMember(EntityHandle handle) => handle.Kind switch
    {
        HandleKind.MethodDefinition => $"{NameOf(Metadata.GetMethodDefinition((MethodDefinitionHandle)handle).GetDeclaringType())}.{Metadata.GetString(Metadata.GetMethodDefinition((MethodDefinitionHandle)handle).Name)}",
        HandleKind.FieldDefinition => $"{NameOf(Metadata.GetFieldDefinition((FieldDefinitionHandle)handle).GetDeclaringType())}.{Metadata.GetString(Metadata.GetFieldDefinition((FieldDefinitionHandle)handle).Name)}",
        _ => NameOf(handle),
    };

    /// <summary>The type itself for one with type arguments. Null for an array, a pointer or a type parameter.</summary>
    public EntityHandle? OuterOf(EntityHandle type)
    {
        if (type.Kind != HandleKind.TypeSpecification) return type;
        BlobReader blob = Metadata.GetBlobReader(Metadata.GetTypeSpecification((TypeSpecificationHandle)type).Signature);
        SignatureTypeCode code = blob.ReadSignatureTypeCode();
        if (code != SignatureTypeCode.GenericTypeInstance) return null;
        blob.ReadCompressedInteger();
        return blob.ReadTypeHandle();
    }

    /// <summary>The assembly that a reference is to.</summary>
    public string ScopeOf(EntityHandle type)
    {
        while (type.Kind == HandleKind.TypeReference)
        {
            EntityHandle scope = Metadata.GetTypeReference((TypeReferenceHandle)type).ResolutionScope;
            if (scope.Kind == HandleKind.AssemblyReference) return Metadata.GetString(Metadata.GetAssemblyReference((AssemblyReferenceHandle)scope).Name);
            type = scope;
        }
        return Name;
    }

    /// <summary>The methods of a type by name.</summary>
    public ILookup<string, MethodDefinitionHandle> MethodsOf(TypeDefinitionHandle type)
        => _methods.TryGetValue(type, out ILookup<string, MethodDefinitionHandle>? known) ? known : _methods[type] = Metadata.GetTypeDefinition(type).GetMethods().ToLookup(m => Metadata.GetString(Metadata.GetMethodDefinition(m).Name));

    /// <summary>The fields of a type by name.</summary>
    public ILookup<string, FieldDefinitionHandle> FieldsOf(TypeDefinitionHandle type)
        => _fields.TryGetValue(type, out ILookup<string, FieldDefinitionHandle>? known) ? known : _fields[type] = Metadata.GetTypeDefinition(type).GetFields().ToLookup(f => Metadata.GetString(Metadata.GetFieldDefinition(f).Name));

    /// <summary>What a reference names, when that is code of the project.</summary>
    public (ReachAssembly In, TypeDefinitionHandle Type)? Find(EntityHandle type)
        => type.Kind == HandleKind.TypeReference && Others.TryGetValue(ScopeOf(type), out ReachAssembly? other) && other.Types.TryGetValue(NameOf(type), out TypeDefinitionHandle found) ? (other, found) : null;

    public List<EntityHandle> TypesIn(EntityHandle type)
    {
        if (type.Kind != HandleKind.TypeSpecification) return [type];
        var named = new List<EntityHandle>();
        Metadata.GetTypeSpecification((TypeSpecificationHandle)type).DecodeSignature(new TypesNamed(named), null);
        return named;
    }

    public static List<EntityHandle> TypesIn(FieldDefinition field)
    {
        var named = new List<EntityHandle>();
        field.DecodeSignature(new TypesNamed(named), null);
        return named;
    }

    public EntityHandle AttributeType(CustomAttributeHandle attribute)
    {
        EntityHandle constructor = Metadata.GetCustomAttribute(attribute).Constructor;
        return constructor.Kind == HandleKind.MemberReference ? Metadata.GetMemberReference((MemberReferenceHandle)constructor).Parent : Metadata.GetMethodDefinition((MethodDefinitionHandle)constructor).GetDeclaringType();
    }

    public string AttributeName(CustomAttributeHandle attribute) => NameOf(AttributeType(attribute));

    /// <summary>Hands on what is embedded in the file besides code: names and contents.</summary>
    public void Resources(Func<string, object> add)
    {
        PEMemoryBlock all = File.PEHeaders.CorHeader is { ResourcesDirectory: { Size: > 0 } directory } ? File.GetSectionData(directory.RelativeVirtualAddress) : default;
        foreach (ManifestResourceHandle handle in Metadata.ManifestResources)
        {
            ManifestResource resource = Metadata.GetManifestResource(handle);
            add(Metadata.GetString(resource.Name));
            if (!resource.Implementation.IsNil) continue;
            BlobReader content = all.GetReader((int)resource.Offset, all.Length - (int)resource.Offset);
            add(Convert.ToHexString(SHA256.HashData(content.ReadBytes(content.ReadInt32()))));
        }
    }

    /// <summary>The bytes that a field begins with.</summary>
    public byte[] DataAt(int address, FieldDefinition field)
    {
        var named = new List<EntityHandle>();
        int size = field.DecodeSignature(new TypesNamed(named), null);
        if (named is [{ Kind: HandleKind.TypeDefinition } type]) size = Metadata.GetTypeDefinition((TypeDefinitionHandle)type).GetLayout().Size;
        PEMemoryBlock block = File.GetSectionData(address);
        // Of an unknown size, all that comes after it.
        return [.. block.GetContent(0, size > 0 && size <= block.Length ? size : block.Length)];
    }

    /// <summary>A name for a type, method or static field that no other one has. The compiler numbers what it makes itself; these numbers are replaced by others that depend on fewer things.</summary>
    public string TextOf(EntityHandle handle)
    {
        if (_texts.TryGetValue(handle, out string? known)) return known;
        switch (handle.Kind)
        {
            case HandleKind.TypeSpecification:
                return _texts[handle] = Metadata.GetTypeSpecification((TypeSpecificationHandle)handle).DecodeSignature(Text, null);
            case HandleKind.TypeReference:
                return _texts[handle] = Find(handle) is { } other ? $"[{other.In.Name}]{other.In.TextOf(other.Type)}" : $"[{ScopeOf(handle)}]{NameOf(handle)}";
            case HandleKind.TypeDefinition:
            {
                TypeDefinitionHandle outer = Metadata.GetTypeDefinition((TypeDefinitionHandle)handle).GetDeclaringType();
                if (outer.IsNil) return _texts[handle] = NameOf(handle);
                string before = TextOf(outer);
                Number(Metadata.GetTypeDefinition(outer).GetNestedTypes().Select(t => ((EntityHandle)t, OwnName(t), "")), before + "+");
                break;
            }
            case HandleKind.MethodDefinition:
            {
                TypeDefinitionHandle type = Metadata.GetMethodDefinition((MethodDefinitionHandle)handle).GetDeclaringType();
                Number(Metadata.GetTypeDefinition(type).GetMethods().Select(m => ((EntityHandle)m, Metadata.GetString(Metadata.GetMethodDefinition(m).Name), SignatureOf(m))), TextOf(type) + "::");
                break;
            }
            default:
            {
                TypeDefinition type = Metadata.GetTypeDefinition(Metadata.GetFieldDefinition((FieldDefinitionHandle)handle).GetDeclaringType());
                ILookup<string, string> made = type.GetMethods().Select(m => Metadata.GetString(Metadata.GetMethodDefinition(m).Name)).Where(static n => n.Contains(">b__", StringComparison.Ordinal))
                    .ToLookup(static n => n[(n.IndexOf(">b__", StringComparison.Ordinal) + 4)..], static n => n[..(n.IndexOf(">b__", StringComparison.Ordinal) + 1)]);
                // The field that keeps a function belongs to the method with the same number.
                Number(type.GetFields().Select(f => ((EntityHandle)f, Metadata.GetString(Metadata.GetFieldDefinition(f).Name))).Select(f => (f.Item1, f.Item2, f.Item2.StartsWith("<>9__", StringComparison.Ordinal) ? made[f.Item2[5..]].FirstOrDefault() ?? "" : "")),
                    TextOf(Metadata.GetFieldDefinition((FieldDefinitionHandle)handle).GetDeclaringType()) + "::");
                break;
            }
        }
        return _texts[handle];

        void Number(IEnumerable<(EntityHandle Handle, string Name, string More)> members, string before)
        {
            var count = new Dictionary<string, int>();
            foreach ((EntityHandle member, string name, string more) in members)
            {
                string plain = Made().Replace(name, "$1#") + more;
                int number = count[plain] = count.GetValueOrDefault(plain) + 1;
                _texts[member] = number == 1 ? before + plain : $"{before}{plain} ({number.ToString(CultureInfo.InvariantCulture)})";
            }
        }

        // The type that holds what a function has captured is named after the first function in it.
        string OwnName(TypeDefinitionHandle type)
        {
            TypeDefinition definition = Metadata.GetTypeDefinition(type);
            string name = Metadata.GetString(definition.Name);
            if (!name.StartsWith("<>c__DisplayClass", StringComparison.Ordinal)) return name;
            string? first = definition.GetMethods().Select(m => Metadata.GetString(Metadata.GetMethodDefinition(m).Name)).FirstOrDefault(static n => n.StartsWith('<'));
            return first is null ? name : $"{name} {Made().Replace(first, "$1#")}";
        }
    }

    private string SignatureOf(MethodDefinitionHandle method)
    {
        MethodSignature<string> signature = Metadata.GetMethodDefinition(method).DecodeSignature(Text, null);
        return $"`{signature.GenericParameterCount}({string.Join(",", signature.ParameterTypes)}):{signature.ReturnType}";
    }

    [GeneratedRegex(@"(b__|g__[^|]*\||d__|<>c__DisplayClass|<>9__)[0-9]+", RegexOptions.CultureInvariant)]
    private static partial Regex Made();
}

/// <summary>Writes types with the names of <see cref="ReachAssembly.TextOf"/>.</summary>
internal sealed class TypeTexts(ReachAssembly assembly) : ISignatureTypeProvider<string, object?>
{
    public string GetPrimitiveType(PrimitiveTypeCode typeCode) => "System." + typeCode;

    public string GetTypeFromDefinition(MetadataReader reader, TypeDefinitionHandle handle, byte rawTypeKind) => assembly.TextOf(handle);

    public string GetTypeFromReference(MetadataReader reader, TypeReferenceHandle handle, byte rawTypeKind) => assembly.TextOf(handle);

    public string GetTypeFromSpecification(MetadataReader reader, object? genericContext, TypeSpecificationHandle handle, byte rawTypeKind) => assembly.TextOf(handle);

    public string GetGenericInstantiation(string genericType, ImmutableArray<string> typeArguments) => $"{genericType}<{string.Join(",", typeArguments)}>";

    public string GetArrayType(string elementType, ArrayShape shape) => $"{elementType}[{shape.Rank};{string.Join(",", shape.Sizes)};{string.Join(",", shape.LowerBounds)}]";

    public string GetSZArrayType(string elementType) => elementType + "[]";

    public string GetByReferenceType(string elementType) => elementType + "&";

    public string GetPointerType(string elementType) => elementType + "*";

    public string GetPinnedType(string elementType) => elementType + " pinned";

    public string GetModifiedType(string modifier, string unmodifiedType, bool isRequired) => $"{unmodifiedType} {(isRequired ? "modreq" : "modopt")}({modifier})";

    public string GetGenericMethodParameter(object? genericContext, int index) => "!!" + index.ToString(CultureInfo.InvariantCulture);

    public string GetGenericTypeParameter(object? genericContext, int index) => "!" + index.ToString(CultureInfo.InvariantCulture);

    public string GetFunctionPointerType(MethodSignature<string> signature) => $"method {signature.Header.RawValue} {signature.ReturnType}*({string.Join(",", signature.ParameterTypes)})";
}

/// <summary>Collects the types that a signature names. The number it gives is the size of a simple type.</summary>
internal sealed class TypesNamed(List<EntityHandle> named) : ISignatureTypeProvider<int, object?>
{
    public int GetPrimitiveType(PrimitiveTypeCode typeCode) => typeCode switch
    {
        PrimitiveTypeCode.Boolean or PrimitiveTypeCode.Byte or PrimitiveTypeCode.SByte => 1,
        PrimitiveTypeCode.Int16 or PrimitiveTypeCode.UInt16 or PrimitiveTypeCode.Char => 2,
        PrimitiveTypeCode.Int32 or PrimitiveTypeCode.UInt32 or PrimitiveTypeCode.Single => 4,
        PrimitiveTypeCode.Int64 or PrimitiveTypeCode.UInt64 or PrimitiveTypeCode.Double => 8,
        _ => 0,
    };

    public int GetTypeFromDefinition(MetadataReader reader, TypeDefinitionHandle handle, byte rawTypeKind) => Add(handle);

    public int GetTypeFromReference(MetadataReader reader, TypeReferenceHandle handle, byte rawTypeKind) => Add(handle);

    public int GetTypeFromSpecification(MetadataReader reader, object? genericContext, TypeSpecificationHandle handle, byte rawTypeKind) => reader.GetTypeSpecification(handle).DecodeSignature(this, genericContext);

    private int Add(EntityHandle type)
    {
        named.Add(type);
        return 0;
    }

    public int GetGenericInstantiation(int genericType, ImmutableArray<int> typeArguments) => 0;

    public int GetArrayType(int elementType, ArrayShape shape) => 0;

    public int GetSZArrayType(int elementType) => 0;

    public int GetByReferenceType(int elementType) => 0;

    public int GetPointerType(int elementType) => 0;

    public int GetPinnedType(int elementType) => 0;

    public int GetModifiedType(int modifier, int unmodifiedType, bool isRequired) => unmodifiedType;

    public int GetGenericMethodParameter(object? genericContext, int index) => 0;

    public int GetGenericTypeParameter(object? genericContext, int index) => 0;

    public int GetFunctionPointerType(MethodSignature<int> signature) => 0;
}

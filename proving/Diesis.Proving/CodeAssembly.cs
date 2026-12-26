// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.PortableExecutable;
using System.Runtime.InteropServices;
using System.Runtime.Versioning;

namespace Diesis.Proving;

/// <summary>A compiled assembly, read as a file. Nothing in it is run.</summary>
internal sealed class CodeAssembly : IDisposable
{
    private readonly PEReader _file;
    private Dictionary<string, TypeDefinitionHandle>? _types;

    private CodeAssembly(CodeLibrary library, PEReader file, string path)
    {
        Library = library;
        _file = file;
        Path = path;
        Metadata = file.GetMetadataReader();
        Name = Metadata.GetString(Metadata.GetAssemblyDefinition().Name);
        Types = new CilTypeReader(this);
    }

    public CodeLibrary Library { get; }

    public string Path { get; }

    public MetadataReader Metadata { get; }

    public CilTypeReader Types { get; }

    /// <summary>The types that were read so far as fields of a model.</summary>
    public Dictionary<(TypeDefinitionHandle Type, string Arguments), ModelRecord> Records { get; } = [];

    /// <summary>The own fields to which some method of this assembly makes a reference.</summary>
    public HashSet<FieldDefinitionHandle> ReferredFields => field ??= FindReferredFields();

    /// <summary>The own static fields that exactly one instruction of this assembly writes, and none makes a reference to.</summary>
    public HashSet<FieldDefinitionHandle> FieldsWrittenOnce => field ??= FindFieldsWrittenOnce();

    /// <summary>For each own static field, the methods of this assembly that read it.</summary>
    public Dictionary<FieldDefinitionHandle, HashSet<MethodDefinitionHandle>> UsesOfStaticFields => field ??= FindUsesOfStaticFields();

    /// <summary>Names for what the compiler has made of lambdas and local functions.</summary>
    public CompilerNames CompilerNames => field ??= new CompilerNames(this);

    /// <summary>The types by the names that they have in Lean. One that Lean cannot write has no model.</summary>
    public ILookup<string, TypeDefinitionHandle> TypesInLean => field ??= Metadata.TypeDefinitions.Select(t => (Type: t, Name: NameOf(t)))
        .Where(static t => !t.Name.AsSpan().ContainsAny('«', '»')).ToLookup(t => LeanNames.OfType(this, t.Type, []), static t => t.Type);

    public string Name { get; }

    /// <summary>The assemblies in the same folder that this one refers to. One that cannot be read as such is left out.</summary>
    public IEnumerable<CodeAssembly> ReferencesBeside()
    {
        string folder = System.IO.Path.GetDirectoryName(System.IO.Path.GetFullPath(Path)) ?? ".";
        foreach (AssemblyReferenceHandle reference in Metadata.AssemblyReferences)
        {
            string name = Metadata.GetString(Metadata.GetAssemblyReference(reference).Name);
            if (!File.Exists(System.IO.Path.Combine(folder, name + ".dll"))) continue;
            CodeAssembly? found = null;
            try
            {
                found = Library.Load(name);
            }
            catch (NotModeledException)
            {
                // It is there, and is not what its name says.
            }
            if (found is not null) yield return found;
        }
    }

    /// <summary>The number the compiler gave this build of the module.</summary>
    public Guid ModuleId => Metadata.GetGuid(Metadata.GetModuleDefinition().Mvid);

    /// <summary>The names of the local variables of a method by their numbers, from the file that the compiler writes for debuggers. Empty without one.</summary>
    public IReadOnlyDictionary<int, string> LocalNames(MethodDefinitionHandle method)
    {
        var names = new Dictionary<int, string>();
        try
        {
            if (!_file.TryOpenAssociatedPortablePdb(Path, static p => File.Exists(p) ? new MemoryStream(File.ReadAllBytes(p)) : null, out MetadataReaderProvider? provider, out _) || provider is null) return names;
            using (provider)
            {
                MetadataReader debug = provider.GetMetadataReader();
                foreach (LocalVariableHandle variable in debug.GetLocalScopes(method).SelectMany(s => debug.GetLocalScope(s).GetLocalVariables()))
                    names.TryAdd(debug.GetLocalVariable(variable).Index, debug.GetString(debug.GetLocalVariable(variable).Name));
            }
        }
        catch (Exception problem) when (problem is BadImageFormatException or IOException or UnauthorizedAccessException)
        {
            // Names are only nice to have.
        }
        return names;
    }

    /// <exception cref="IOException">The file could not be read.</exception>
    /// <exception cref="BadImageFormatException">It is not a .NET assembly.</exception>
    public static CodeAssembly Open(CodeLibrary library, string path)
    {
        // The whole file at once: another build may replace it while it is being read.
        var file = new PEReader(new MemoryStream(File.ReadAllBytes(path)));
        try
        {
            if (!file.HasMetadata || !file.GetMetadataReader().IsAssembly)
                throw new BadImageFormatException($"{path} is not a .NET assembly.");
            return new CodeAssembly(library, file, path);
        }
        catch
        {
            file.Dispose();
            throw;
        }
    }

    public void Dispose() => _file.Dispose();

    private HashSet<FieldDefinitionHandle> FindReferredFields() => [.. FieldsNamedBy(static o => o is ILOpCode.Ldflda or ILOpCode.Ldsflda).Keys];

    private HashSet<FieldDefinitionHandle> FindFieldsWrittenOnce()
        => [.. FieldsNamedBy(static o => o is ILOpCode.Stsfld).Where(f => f.Value == 1 && !ReferredFields.Contains(f.Key)).Select(static f => f.Key)];

    private Dictionary<FieldDefinitionHandle, HashSet<MethodDefinitionHandle>> FindUsesOfStaticFields()
    {
        var found = new Dictionary<FieldDefinitionHandle, HashSet<MethodDefinitionHandle>>();
        foreach (MethodDefinitionHandle handle in Metadata.MethodDefinitions)
        {
            int address = Metadata.GetMethodDefinition(handle).RelativeVirtualAddress;
            if (address == 0) continue;
            foreach (CilInstruction instruction in CilCode.Read(BodyAt(address).GetILReader(), ""))
            {
                if (instruction.Operation is not (ILOpCode.Ldsfld or ILOpCode.Ldsflda)) continue;
                EntityHandle token = CilStack.TokenOf(instruction);
                // Another kind of name has a field of a generic type, which no model reads, or one of another assembly.
                if (token.Kind == HandleKind.MemberReference && Metadata.GetMemberReference((MemberReferenceHandle)token).Parent.Kind == HandleKind.TypeDefinition) token = CodeTypes.FieldOf(this, token).Field;
                if (token.Kind != HandleKind.FieldDefinition) continue;
                if (!found.TryGetValue((FieldDefinitionHandle)token, out HashSet<MethodDefinitionHandle>? methods)) found.Add((FieldDefinitionHandle)token, methods = []);
                methods.Add(handle);
            }
        }
        return found;
    }

    /// <summary>The own fields that instructions of some kind name, each with the number of these instructions.</summary>
    private Dictionary<FieldDefinitionHandle, int> FieldsNamedBy(Func<ILOpCode, bool> isAsked)
    {
        var tokens = new Dictionary<EntityHandle, int>();
        foreach (MethodDefinitionHandle handle in Metadata.MethodDefinitions)
        {
            int address = Metadata.GetMethodDefinition(handle).RelativeVirtualAddress;
            if (address == 0) continue;
            foreach (CilInstruction instruction in CilCode.Read(BodyAt(address).GetILReader(), ""))
                if (isAsked(instruction.Operation) && CilStack.TokenOf(instruction) is var token) tokens[token] = tokens.GetValueOrDefault(token) + 1;
        }
        var found = new Dictionary<FieldDefinitionHandle, int>();
        foreach ((EntityHandle token, int count) in tokens)
        {
            try
            {
                // A field of a generic class has the name of the class with its type arguments in front of it.
                (CodeAssembly owner, FieldDefinitionHandle field) = CodeTypes.FieldOf(this, token);
                if (owner == this) found[field] = found.GetValueOrDefault(field) + count;
            }
            catch (NotModeledException)
            {
                // It belongs to another assembly, which is not there.
            }
        }
        return found;
    }

    public MethodBodyBlock BodyAt(int address) => _file.GetMethodBody(address);

    /// <summary>Bytes of the file, fewer than were asked for when there are no more.</summary>
    public ImmutableArray<byte> DataAt(int address, int length)
    {
        PEMemoryBlock block = _file.GetSectionData(address);
        return length == 0 ? [] : block.GetContent(0, Math.Min(length, block.Length));
    }

    /// <summary>The full name of a type, with <c>.</c> before a nested one.</summary>
    public string NameOf(EntityHandle type)
    {
        switch (type.Kind)
        {
            case HandleKind.TypeDefinition:
            {
                TypeDefinition definition = Metadata.GetTypeDefinition((TypeDefinitionHandle)type);
                TypeDefinitionHandle outer = definition.GetDeclaringType();
                return outer.IsNil ? Join(definition.Namespace, definition.Name) : $"{NameOf(outer)}.{Metadata.GetString(definition.Name)}";
            }
            case HandleKind.TypeReference:
            {
                TypeReference reference = Metadata.GetTypeReference((TypeReferenceHandle)type);
                return reference.ResolutionScope.Kind == HandleKind.TypeReference
                    ? $"{NameOf(reference.ResolutionScope)}.{Metadata.GetString(reference.Name)}"
                    : Join(reference.Namespace, reference.Name);
            }
            case HandleKind.TypeSpecification:
                return Metadata.GetTypeSpecification((TypeSpecificationHandle)type).DecodeSignature(Types, CilContext.None).Text;
            default:
                return type.Kind.ToString();
        }

        string Join(StringHandle space, StringHandle name)
            => space.IsNil ? Metadata.GetString(name) : $"{Metadata.GetString(space)}.{Metadata.GetString(name)}";
    }

    public bool TryFindType(string name, out TypeDefinitionHandle type)
    {
        if (_types is null)
        {
            _types = [];
            foreach (TypeDefinitionHandle handle in Metadata.TypeDefinitions) _types.TryAdd(NameOf(handle), handle);
        }
        return _types.TryGetValue(name, out type);
    }

    /// <summary>The definition a type token names, wherever it is.</summary>
    public (CodeAssembly Assembly, TypeDefinitionHandle Type) Resolve(EntityHandle type)
    {
        if (type.Kind == HandleKind.TypeDefinition) return (this, (TypeDefinitionHandle)type);
        if (type.Kind != HandleKind.TypeReference) throw new NotModeledException("a constructed type");

        EntityHandle scope = type;
        while (scope.Kind == HandleKind.TypeReference) scope = Metadata.GetTypeReference((TypeReferenceHandle)scope).ResolutionScope;
        string name = NameOf(type);
        if (scope.Kind == HandleKind.ModuleDefinition && TryFindType(name, out TypeDefinitionHandle here)) return (this, here);
        if (scope.Kind != HandleKind.AssemblyReference) throw new NotModeledException("a type of another module");
        string assembly = Metadata.GetString(Metadata.GetAssemblyReference((AssemblyReferenceHandle)scope).Name);
        return Library.Load(assembly).FindOrFollow(name);
    }

    /// <summary>A type of this assembly, or of the one it has moved to.</summary>
    private (CodeAssembly Assembly, TypeDefinitionHandle Type) FindOrFollow(string name)
    {
        if (TryFindType(name, out TypeDefinitionHandle here)) return (this, here);
        foreach (ExportedTypeHandle handle in Metadata.ExportedTypes)
        {
            ExportedType moved = Metadata.GetExportedType(handle);
            if (moved.Implementation.Kind != HandleKind.AssemblyReference) continue;
            string space = Metadata.GetString(moved.Namespace);
            string full = space.Length == 0 ? Metadata.GetString(moved.Name) : $"{space}.{Metadata.GetString(moved.Name)}";
            // A nested type moves with the outermost one.
            if (name != full && !name.StartsWith(full + ".", StringComparison.Ordinal)) continue;
            string assembly = Metadata.GetString(Metadata.GetAssemblyReference((AssemblyReferenceHandle)moved.Implementation).Name);
            CodeAssembly target = Library.Load(assembly);
            if (target != this) return target.FindOrFollow(name);
        }
        throw new NotModeledException($"the missing type {name}");
    }

    public bool HasAttribute(CustomAttributeHandleCollection attributes, string name)
        => attributes.Any(a => AttributeName(Metadata.GetCustomAttribute(a).Constructor) == name);

    /// <summary>Whether a type is one that the compiler has written, such as that behind an iterator, or stands inside of one.</summary>
    public bool IsMadeByCompiler(TypeDefinitionHandle type)
    {
        for (; !type.IsNil; type = Metadata.GetTypeDefinition(type).GetDeclaringType())
            if (HasAttribute(Metadata.GetTypeDefinition(type).GetCustomAttributes(), "System.Runtime.CompilerServices.CompilerGeneratedAttribute")) return true;
        return false;
    }

    private string AttributeName(EntityHandle constructor) => constructor.Kind switch
    {
        HandleKind.MethodDefinition => NameOf(Metadata.GetMethodDefinition((MethodDefinitionHandle)constructor).GetDeclaringType()),
        HandleKind.MemberReference => NameOf(Metadata.GetMemberReference((MemberReferenceHandle)constructor).Parent),
        _ => "",
    };
}

/// <summary>The assemblies a model is made from. Each is read once.</summary>
/// <param name="find">The path of an assembly by its simple name, or null.</param>
/// <param name="opened">Is given each assembly before it is used.</param>
internal sealed class CodeLibrary(Func<string, string?> find, Action<CodeAssembly>? opened = null) : IDisposable
{
    private readonly Dictionary<string, CodeAssembly> _loaded = [];

    public IEnumerable<CodeAssembly> All => _loaded.Values;

    /// <summary>What was made of each method so far. Null while it is being translated.</summary>
    public Dictionary<CilMethod, MethodModel?> Models { get; } = [];

    /// <summary>What is known of the static fields.</summary>
    public StaticFields StaticFields { get; } = new();

    /// <summary>Opens an assembly at a path. Others that refer to it by name get this one.</summary>
    public CodeAssembly Open(string path)
    {
        CodeAssembly assembly = CodeAssembly.Open(this, path);
        return Keep(assembly.Name, assembly);
    }

    // One that is refused must not be there when the next question comes.
    private CodeAssembly Keep(string name, CodeAssembly assembly)
    {
        try
        {
            opened?.Invoke(assembly);
        }
        catch
        {
            assembly.Dispose();
            throw;
        }
        _loaded[name] = assembly;
        return assembly;
    }

    public CodeAssembly Load(string name)
    {
        if (_loaded.TryGetValue(name, out CodeAssembly? known)) return known;
        string path = find(name) ?? throw new NotModeledException($"the missing assembly {name}");
        try
        {
            return Keep(name, CodeAssembly.Open(this, path));
        }
        catch (Exception problem) when (problem is IOException or UnauthorizedAccessException or BadImageFormatException)
        {
            throw new NotModeledException($"the unreadable assembly {name}");
        }
    }

    /// <summary>Looks beside a file and then among the assemblies of .NET.</summary>
    /// <param name="path">The file.</param>
    /// <param name="framework">The folder with these, or null for those of the .NET that the file was built for.</param>
    /// <exception cref="DirectoryNotFoundException">The file is for another .NET than this program, and that is not installed.</exception>
    public static CodeLibrary Beside(string path, string? framework = null)
    {
        string folder = Path.GetDirectoryName(Path.GetFullPath(path)) ?? ".";
        framework ??= OtherDotnet(path, Path.GetDirectoryName(Path.TrimEndingDirectorySeparator(RuntimeEnvironment.GetRuntimeDirectory())));
        string runtime = AppContext.GetData("TRUSTED_PLATFORM_ASSEMBLIES") as string ?? "";
        return new CodeLibrary(name =>
        {
            string beside = Path.Combine(folder, name + ".dll");
            if (File.Exists(beside)) return beside;
            if (framework is not null) return Path.Combine(framework, name + ".dll") is var there && File.Exists(there) ? there : null;
            return runtime.Split(Path.PathSeparator).FirstOrDefault(p => Path.GetFileNameWithoutExtension(p) == name);
        });
    }

    /// <summary>
    /// The folder of the .NET that a program or test project was built for, or null when it is the one that runs this. A model of a method of .NET has to come from the
    /// version that the tests will load: the same method can have another body in the next one. It is the newest release of this version that is installed, as <c>dotnet</c> takes it.
    /// </summary>
    /// <param name="path">The program or test project.</param>
    /// <param name="shared">Where each installed version has a folder.</param>
    /// <exception cref="DirectoryNotFoundException">That version is not installed.</exception>
    internal static string? OtherDotnet(string path, string? shared)
    {
        if (VersionOf(path) is not { } wanted || wanted.Major == Environment.Version.Major) return null;
        string? newest = shared is null || !Directory.Exists(shared) ? null
            : Directory.EnumerateDirectories(shared).Where(static d => !Path.GetFileName(d).Contains('-', StringComparison.Ordinal))
                .Select(static d => (Folder: d, Version: Version.TryParse(Path.GetFileName(d), out Version? version) ? version : null))
                .Where(d => d.Version is not null && d.Version.Major == wanted.Major && d.Version.Minor == wanted.Minor).OrderBy(static d => d.Version).LastOrDefault().Folder;
        return newest ?? throw new DirectoryNotFoundException(
            $"{path} is for .NET {wanted.ToString(2)}, and that is not installed beside the .NET {Environment.Version.ToString(2)} that runs diesis. Install it, or name its folder with --framework.");
    }

    /// <summary>The version of .NET that an assembly was built for, or null when it does not say so. A library for .NET Standard runs on any.</summary>
    private static Version? VersionOf(string path)
    {
        try
        {
            using var file = new PEReader(File.OpenRead(path));
            MetadataReader metadata = file.GetMetadataReader();
            foreach (CustomAttributeHandle handle in metadata.GetAssemblyDefinition().GetCustomAttributes())
            {
                CustomAttribute attribute = metadata.GetCustomAttribute(handle);
                if (attribute.Constructor.Kind != HandleKind.MemberReference
                    || metadata.GetMemberReference((MemberReferenceHandle)attribute.Constructor).Parent is not { Kind: HandleKind.TypeReference } type
                    || !metadata.StringComparer.Equals(metadata.GetTypeReference((TypeReferenceHandle)type).Name, "TargetFrameworkAttribute")) continue;
                BlobReader value = metadata.GetBlobReader(attribute.Value);
                value.ReadUInt16();
                var name = new FrameworkName(value.ReadSerializedString() ?? "");
                return name.Identifier == ".NETCoreApp" ? name.Version : null;
            }
        }
        catch (Exception problem) when (problem is IOException or UnauthorizedAccessException or BadImageFormatException or InvalidOperationException or ArgumentException)
        {
            // Whoever opens it next says what is wrong with it.
        }
        return null;
    }

    public void Dispose()
    {
        foreach (CodeAssembly assembly in _loaded.Values) assembly.Dispose();
        _loaded.Clear();
    }
}

/// <summary>A method of an assembly, with what its signature says.</summary>
internal sealed class CilMethod : IEquatable<CilMethod>
{
    private readonly MethodDefinition _definition;
    private readonly string? _about;

    /// <param name="assembly">Where it is defined.</param>
    /// <param name="handle">Which one it is there.</param>
    /// <param name="context">What stands for the type parameters of its type and for its own. Without it, the method is as it is declared.</param>
    /// <param name="functions">The delegates that it is given.</param>
    /// <param name="initializer">Which part of a static constructor it is, if it is only a part.</param>
    public CilMethod(CodeAssembly assembly, MethodDefinitionHandle handle, CilContext? context = null, IReadOnlyList<CodeFunction>? functions = null, StaticInitializer? initializer = null)
    {
        Initializer = initializer;
        Functions = functions ?? [];
        Context = context ?? CilContext.None;
        Assembly = assembly;
        Handle = handle;
        _definition = assembly.Metadata.GetMethodDefinition(handle);
        IsStatic = (_definition.Attributes & MethodAttributes.Static) != 0;
        Name = assembly.Metadata.GetString(_definition.Name);
        // What a message asks for has to be there when the file is closed already.
        _about = Name.StartsWith('<') ? assembly.CompilerNames.AboutOf(handle) : null;
        TypeName = CodeTypes.TextOf(assembly.NameOf(_definition.GetDeclaringType()), Context.OfType);
        Signature = _definition.DecodeSignature(assembly.Types, Context);
        if (initializer is null) return;
        FieldDefinition field = assembly.Metadata.GetFieldDefinition(initializer.Field);
        Name = CodeTypes.NameOf(assembly.Metadata.GetString(field.Name));
        Signature = new MethodSignature<CilType>(Signature.Header, field.DecodeSignature(assembly.Types, CilContext.None), 0, 0, []);
        _about = $"{TypeName}.{Name}";
    }

    public CodeAssembly Assembly { get; }

    public MethodDefinitionHandle Handle { get; }

    public string Name { get; }

    /// <summary>Which part of a static constructor it is, or null for a whole method.</summary>
    public StaticInitializer? Initializer { get; }

    public CilContext Context { get; }

    public IReadOnlyList<CilType> TypeArguments => Context.OfMethod;

    /// <summary>Whether it is generic, or in a generic type, and the type parameters are not known.</summary>
    public bool IsOpen => Signature.GenericParameterCount != TypeArguments.Count
        || Assembly.Metadata.GetTypeDefinition(DeclaringType).GetGenericParameters().Count != Context.OfType.Count;

    /// <summary>The type it belongs to, as a person writes it.</summary>
    public string TypeName { get; }

    public MethodSignature<CilType> Signature { get; }

    /// <summary>The delegates that a call hands over. A method has a model of its own for each choice of them.</summary>
    public IReadOnlyList<CodeFunction> Functions { get; }

    /// <summary>Whether it is a lambda without captured variables. It has an object without fields, of which nobody ever asks anything.</summary>
    public bool HasNoObject => !IsStatic && !IsConstructor && Assembly.IsMadeByCompiler(DeclaringType) && !CodeTypes.IsStruct(Assembly, DeclaringType)
        && Assembly.Metadata.GetTypeDefinition(DeclaringType).GetFields().All(f => (Assembly.Metadata.GetFieldDefinition(f).Attributes & FieldAttributes.Static) != 0);

    /// <summary>What a call hands over, <c>this</c> first.</summary>
    public IReadOnlyList<CodeParameter> Parameters => field ??= ReadParameters();

    public bool IsConstructor => Name == ".ctor";

    public bool IsMadeByCompiler => Assembly.HasAttribute(_definition.GetCustomAttributes(), "System.Runtime.CompilerServices.CompilerGeneratedAttribute");

    /// <summary>Whether a call that names this method may run another one.</summary>
    public bool IsOverridable => (_definition.Attributes & (MethodAttributes.Virtual | MethodAttributes.Final)) == MethodAttributes.Virtual
        && (Assembly.Metadata.GetTypeDefinition(DeclaringType).Attributes & TypeAttributes.Sealed) == 0;

    public bool IsVirtual => (_definition.Attributes & MethodAttributes.Virtual) != 0;

    private CodeParameter[] ReadParameters()
    {
        string?[] names = ParameterNames();
        var written = new bool[names.Length];
        foreach (ParameterHandle handle in _definition.GetParameters())
        {
            Parameter parameter = Assembly.Metadata.GetParameter(handle);
            if (parameter.SequenceNumber >= 1 && parameter.SequenceNumber <= names.Length)
                written[parameter.SequenceNumber - 1] = (parameter.Attributes & (ParameterAttributes.Out | ParameterAttributes.In)) == ParameterAttributes.Out;
        }
        CilType nothing = Assembly.Types.GetPrimitiveType(PrimitiveTypeCode.Object);
        IEnumerable<CodeParameter> own = Signature.ParameterTypes.Select((t, i) => Functions.FirstOrDefault(f => f.Parameter == i) is { } function ? ObjectOf(function, names[i])
            : t.IsPlace ? new CodeParameter(names[i], t.Element!, true, written[i]) : new CodeParameter(names[i], t, CodeTypes.HasPlace(t), false));
        if (IsStatic) return [.. own];
        if (HasNoObject) return [new CodeParameter("self", nothing, false, false), .. own];
        TypeDefinitionHandle type = DeclaringType;
        CilType self = Assembly.Types.GetTypeFromDefinition(Assembly.Metadata, type, 0);
        return [new CodeParameter("self", Context.OfType.Count == 0 ? self : Assembly.Types.GetGenericInstantiation(self, [.. Context.OfType]), true, IsConstructor) { IsThis = true }, .. own];

        // In place of a delegate, the object that it runs its method on.
        CodeParameter ObjectOf(CodeFunction function, string? name)
            => function.Method.IsStatic || function.Method.HasNoObject || function.Same is not null ? new CodeParameter(name, nothing, false, false) { Function = function }
                : function.Method.Parameters[0] is var self ? new CodeParameter(name, self.Type, CodeTypes.HasPlace(self.Type), false) { Function = function } : throw new InvalidOperationException();
    }

    public bool IsStatic { get; }

    public int Address => _definition.RelativeVirtualAddress;

    public MethodImplAttributes Implementation => _definition.ImplAttributes;

    public bool IsIntrinsic => Assembly.HasAttribute(_definition.GetCustomAttributes(), "System.Runtime.CompilerServices.IntrinsicAttribute");

    public TypeDefinitionHandle DeclaringType => _definition.GetDeclaringType();

    /// <summary>The method as a person writes it, with the types of its parameters. Of the conversions of a type, several can differ only in what they give.</summary>
    public string Display => _about ?? $"{TypeName}.{(IsConstructor ? "new" : Name)}{TypeArgumentText}({string.Join(", ", Signature.ParameterTypes.Select(static p => p.Text))}){(Name is "op_Implicit" or "op_Explicit" or "op_CheckedExplicit" ? " to " + Signature.ReturnType.Text : "")}";

    private string TypeArgumentText => TypeArguments.Count == 0 ? "" : $"<{CilContext.TextOf(TypeArguments)}>";

    /// <summary>The names of the parameters, null where the assembly gives none.</summary>
    public string?[] ParameterNames()
    {
        var names = new string?[Signature.ParameterTypes.Length];
        foreach (ParameterHandle handle in _definition.GetParameters())
        {
            Parameter parameter = Assembly.Metadata.GetParameter(handle);
            // Number 0 is the result.
            if (parameter.SequenceNumber >= 1 && parameter.SequenceNumber <= names.Length && !parameter.Name.IsNil)
                names[parameter.SequenceNumber - 1] = Assembly.Metadata.GetString(parameter.Name);
        }
        return names;
    }

    /// <summary>A type that an instruction names, with what stands for the type parameters of the method around it.</summary>
    public static CilType TypeAt(CodeAssembly from, EntityHandle token, CilContext context) => token.Kind switch
    {
        HandleKind.TypeDefinition => from.Types.GetTypeFromDefinition(from.Metadata, (TypeDefinitionHandle)token, 0),
        HandleKind.TypeReference => from.Types.GetTypeFromReference(from.Metadata, (TypeReferenceHandle)token, 0),
        HandleKind.TypeSpecification => from.Metadata.GetTypeSpecification((TypeSpecificationHandle)token).DecodeSignature(from.Types, context),
        _ => throw new NotModeledException("a damaged token"),
    };

    /// <summary>The method a call names, wherever it is defined.</summary>
    /// <param name="from">The assembly with the call.</param>
    /// <param name="token">What the call names.</param>
    /// <param name="context">What stands for the type parameters of the method that calls.</param>
    public static CilMethod Resolve(CodeAssembly from, EntityHandle token, CilContext context)
    {
        if (token.Kind == HandleKind.MethodSpecification)
        {
            MethodSpecification generic = from.Metadata.GetMethodSpecification((MethodSpecificationHandle)token);
            CilMethod declared = Resolve(from, generic.Method, context);
            return new CilMethod(declared.Assembly, declared.Handle, declared.Context with { OfMethod = generic.DecodeSignature(from.Types, context) });
        }
        if (token.Kind == HandleKind.MethodDefinition) return new CilMethod(from, (MethodDefinitionHandle)token);
        if (token.Kind != HandleKind.MemberReference) throw new NotModeledException("an unknown kind of call");

        MemberReference reference = from.Metadata.GetMemberReference((MemberReferenceHandle)token);
        if (reference.Parent.Kind == HandleKind.MethodDefinition) throw new NotModeledException("a method with a variable number of arguments");
        string name = from.Metadata.GetString(reference.Name);
        // Both signatures have the type parameters as they are declared.
        MethodSignature<CilType> signature = reference.DecodeMethodSignature(from.Types, CilContext.None);
        CilType owner = CodeTypes.AsInSignature(TypeAt(from, reference.Parent, context));
        (CodeAssembly assembly, TypeDefinitionHandle type) = DefinitionOf(owner, from);
        CilMethod found = OfType(assembly, type).FirstOrDefault(m => m.Name == name && SameSignature(m.Signature, signature))
            ?? throw new NotModeledException($"the missing method {assembly.NameOf(type)}.{name}");
        return owner.Arguments.IsEmpty ? found : new CilMethod(assembly, found.Handle, new CilContext(owner.Arguments, []));
    }

    /// <summary>
    /// The method with which a type fills a place in an interface, for a call that names the interface and the type. Only a method that the
    /// type names for this place is found: a static one always is.
    /// </summary>
    public static CilMethod ResolveIn(CilType type, CodeAssembly from, EntityHandle token, CilContext context)
    {
        if (token.Kind != HandleKind.MemberReference) throw new NotModeledException("a call through an interface");
        MemberReference wanted = from.Metadata.GetMemberReference((MemberReferenceHandle)token);
        string name = from.Metadata.GetString(wanted.Name);
        string place = Parent(from, wanted.Parent, context);
        MethodSignature<CilType> signature = wanted.DecodeMethodSignature(from.Types, CilContext.None);
        (CodeAssembly assembly, TypeDefinitionHandle definition) = DefinitionOf(type, from);
        MetadataReader metadata = assembly.Metadata;
        // An object of a class derived from this one may fill the place in its own way.
        if (signature.Header.IsInstance && !CodeTypes.IsStruct(assembly, definition) && (metadata.GetTypeDefinition(definition).Attributes & TypeAttributes.Sealed) == 0)
            throw new NotModeledException($"a call of {name} through an interface");
        foreach (MethodImplementationHandle handle in metadata.GetTypeDefinition(definition).GetMethodImplementations())
        {
            MethodImplementation filled = metadata.GetMethodImplementation(handle);
            if (filled.MethodDeclaration.Kind != HandleKind.MemberReference || filled.MethodBody.Kind != HandleKind.MethodDefinition) continue;
            MemberReference declared = metadata.GetMemberReference((MemberReferenceHandle)filled.MethodDeclaration);
            if (metadata.GetString(declared.Name) == name && Parent(assembly, declared.Parent, new CilContext(type.Arguments, [])) == place
                && SameSignature(declared.DecodeMethodSignature(assembly.Types, CilContext.None), signature))
                return new CilMethod(assembly, (MethodDefinitionHandle)filled.MethodBody, new CilContext(type.Arguments, []));
        }
        // A method that the type has for everybody fills the place, too, when it has the name and the types that the interface asks for.
        MethodSignature<CilType> asked = wanted.DecodeMethodSignature(from.Types, wanted.Parent.Kind == HandleKind.TypeSpecification
            ? new CilContext(TypeAt(from, wanted.Parent, context).Arguments, []) : CilContext.None);
        if (asked.GenericParameterCount == 0 && signature.Header.IsInstance)
        {
            foreach (CilMethod own in OfType(assembly, definition))
            {
                if (own.Name != name || !own.IsVirtual || own.IsOverridable || (own._definition.Attributes & MethodAttributes.MemberAccessMask) != MethodAttributes.Public) continue;
                var filled = new CilMethod(assembly, own.Handle, new CilContext(type.Arguments, []));
                if (SameSignature(filled.Signature, asked)) return filled;
            }
        }
        throw new NotModeledException($"a call of {name} through an interface");

        static string Parent(CodeAssembly assembly, EntityHandle parent, CilContext context)
            => parent.Kind == HandleKind.TypeSpecification
                ? assembly.Metadata.GetTypeSpecification((TypeSpecificationHandle)parent).DecodeSignature(assembly.Types, context).Text : assembly.NameOf(parent);
    }

    /// <summary>Where a type is defined. The numbers and <c>bool</c> have a definition in .NET's own core.</summary>
    private static (CodeAssembly Assembly, TypeDefinitionHandle Type) DefinitionOf(CilType type, CodeAssembly from)
    {
        if (type.Kind == CilTypeKind.Generic) type = type.Element!;
        if (type.Kind == CilTypeKind.Named) return type.Assembly!.Resolve(type.Handle);
        if (type.Kind != CilTypeKind.Primitive) throw new NotModeledException($"a method of {type.Text}");
        CodeAssembly core = from.Library.Load("System.Private.CoreLib");
        return core.TryFindType("System." + type.Primitive, out TypeDefinitionHandle found) ? (core, found) : throw new NotModeledException($"the type {type.Text}");
    }

    public static IEnumerable<CilMethod> OfType(CodeAssembly assembly, TypeDefinitionHandle type)
        => assembly.Metadata.GetTypeDefinition(type).GetMethods().Select(m => new CilMethod(assembly, m));

    private static bool SameSignature(MethodSignature<CilType> a, MethodSignature<CilType> b)
        => a.Header == b.Header && a.GenericParameterCount == b.GenericParameterCount && a.ReturnType.SameAs(b.ReturnType)
            && a.ParameterTypes.Length == b.ParameterTypes.Length
            && a.ParameterTypes.Zip(b.ParameterTypes).All(static p => p.First.SameAs(p.Second));

    public bool Equals(CilMethod? other) => other is not null && other.Assembly == Assembly && other.Handle == Handle
        && CilContext.TextOf(Context.OfType) == CilContext.TextOf(other.Context.OfType) && CilContext.TextOf(TypeArguments) == CilContext.TextOf(other.TypeArguments)
        && Functions.SequenceEqual(other.Functions) && Initializer == other.Initializer;

    public override bool Equals(object? obj) => Equals(obj as CilMethod);

    public override int GetHashCode() => HashCode.Combine(Assembly, Handle, Initializer);
}

/// <summary>Something that a call hands to a method.</summary>
/// <param name="Name">Its name, or null when the assembly has none.</param>
/// <param name="Type">The type of the value. For a reference to a place, that of the value in it.</param>
/// <param name="IsPlace">Whether the method is given the place of a value and not the value, as with <c>this</c>, <c>ref</c>, <c>out</c> and <c>in</c>, and with arrays and objects.</param>
/// <param name="IsOnlyWritten">Whether the method may not read what is there before: <c>out</c>, and <c>this</c> for a constructor.</param>
internal sealed record CodeParameter(string? Name, CilType Type, bool IsPlace, bool IsOnlyWritten)
{
    public bool IsThis { get; init; }

    /// <summary>The delegate that a call hands over here. <see cref="Type"/> is then that of the object it runs its method on.</summary>
    public CodeFunction? Function { get; init; }
}

/// <summary>A delegate that a call hands over.</summary>
/// <param name="Parameter">For which parameter of the signature.</param>
/// <param name="Method">The method that it runs.</param>
/// <param name="Same">If the call hands over the object that it runs it on for another parameter, too: the number of that one, with <c>this</c> as the first.</param>
internal sealed record CodeFunction(int Parameter, CilMethod Method, int? Same);

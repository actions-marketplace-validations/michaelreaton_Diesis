// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;

namespace Diesis.Proving;

/// <summary>
/// What of .NET gives the same answer in every run on the same kind of machine. Whether a test may be left out rests on this list, so it names what is known to be harmless, and everything
/// else counts as a question to the world outside of the program.
/// </summary>
internal static class OutsideWorld
{
    public const string Reflection = "reflection", Clock = "clock", Chance = "chance", Threads = "threads", Files = "files", Network = "network", Processes = "processes", Machine = "machine", Memory = "memory", NativeCode = "native code";

    /// <summary>The words that a person can use for what may be left out all the same. Reflection is not among them: it changes what a test reaches, and not what it depends on.</summary>
    public static IReadOnlyList<string> Kinds { get; } = [Clock, Chance, Threads, Files, Network, Processes, Machine, Memory, NativeCode];

    private static readonly string[] s_harmlessNamespaces =
    [
        "System.Collections", "System.Collections.Generic", "System.Collections.Immutable", "System.Collections.Frozen", "System.Collections.Specialized", "System.Collections.ObjectModel",
        "System.Numerics", "System.Text", "System.Text.RegularExpressions", "System.Buffers", "System.Buffers.Text", "System.Buffers.Binary", "System.Diagnostics.CodeAnalysis",
        "System.Runtime.Intrinsics", "System.Runtime.Intrinsics.X86", "System.Runtime.Intrinsics.Arm", "System.Runtime.Intrinsics.Wasm", "System.Runtime.Versioning", "System.Collections.Concurrent",
    ];

    private static readonly HashSet<string> s_harmless =
    [
        "System.Object", "System.ValueType", "System.Enum", "System.Array", "System.String", "System.Boolean", "System.Char", "System.Byte", "System.SByte", "System.Int16", "System.UInt16", "System.Int32", "System.UInt32",
        "System.Int64", "System.UInt64", "System.Int128", "System.UInt128", "System.IntPtr", "System.UIntPtr", "System.Half", "System.Single", "System.Double", "System.Decimal", "System.Math", "System.MathF",
        "System.BitConverter", "System.Buffer", "System.Convert", "System.Nullable", "System.Index", "System.Range", "System.Tuple", "System.ValueTuple", "System.Span", "System.ReadOnlySpan", "System.Memory", "System.ReadOnlyMemory",
        "System.MemoryExtensions", "System.ArraySegment", "System.HashCode", "System.TimeSpan", "System.DateOnly", "System.TimeOnly", "System.DayOfWeek", "System.Version", "System.Uri", "System.Lazy",
        "System.Attribute", "System.EventArgs", "System.StringComparer", "System.StringNormalizationExtensions", "System.FormattableString", "System.Void", "System.TypedReference",
        "System.IDisposable", "System.IAsyncDisposable", "System.IComparable", "System.IEquatable", "System.IFormattable", "System.ISpanFormattable", "System.IUtf8SpanFormattable", "System.IParsable", "System.ISpanParsable",
        "System.IUtf8SpanParsable", "System.IConvertible", "System.IFormatProvider", "System.ICustomFormatter", "System.ICloneable", "System.IObservable", "System.IObserver", "System.IProgress",
        "System.Action", "System.Func", "System.Predicate", "System.Comparison", "System.Converter", "System.EventHandler", "System.AsyncCallback", "System.IAsyncResult", "System.Base64FormattingOptions",
        "System.Linq.Enumerable", "System.Linq.IOrderedEnumerable", "System.Linq.IGrouping", "System.Linq.ILookup", "System.Linq.Lookup", "System.Linq.ImmutableArrayExtensions",
        "System.Runtime.InteropServices.MemoryMarshal", "System.Runtime.InteropServices.CollectionsMarshal", "System.Runtime.InteropServices.ImmutableCollectionsMarshal", "System.Runtime.InteropServices.InAttribute",
        "System.Runtime.InteropServices.OutAttribute", "System.Runtime.InteropServices.StructLayoutAttribute", "System.Runtime.InteropServices.FieldOffsetAttribute",
        "System.Diagnostics.Debug", "System.Diagnostics.UnreachableException", "System.Diagnostics.ConditionalAttribute", "System.Diagnostics.DebuggerDisplayAttribute", "System.Diagnostics.DebuggerBrowsableAttribute",
        "System.Diagnostics.DebuggerStepThroughAttribute", "System.Diagnostics.DebuggerHiddenAttribute", "System.Diagnostics.DebuggerNonUserCodeAttribute", "System.Diagnostics.DebuggerTypeProxyAttribute", "System.Diagnostics.StackTraceHiddenAttribute",
        "System.IO.Stream", "System.IO.MemoryStream", "System.IO.UnmanagedMemoryStream", "System.IO.BinaryReader", "System.IO.BinaryWriter", "System.IO.TextReader", "System.IO.TextWriter", "System.IO.StringReader", "System.IO.StringWriter",
        "System.IO.SeekOrigin", "System.Threading.Interlocked", "System.Threading.Volatile", "System.Threading.Monitor", "System.Threading.Lock", "System.Threading.CancellationToken", "System.Threading.Tasks.ValueTask",
        "System.Globalization.NumberFormatInfo", "System.Globalization.NumberStyles", "System.Globalization.DateTimeStyles", "System.Globalization.TimeSpanStyles", "System.Globalization.UnicodeCategory", "System.Globalization.CharUnicodeInfo",
        "System.ComponentModel.EditorBrowsableAttribute", "System.ComponentModel.DescriptionAttribute", "System.ComponentModel.DefaultValueAttribute", "System.ComponentModel.BrowsableAttribute", "System.ComponentModel.CategoryAttribute",
        "System.Security.Cryptography.SHA1", "System.Security.Cryptography.SHA256", "System.Security.Cryptography.SHA384", "System.Security.Cryptography.SHA512", "System.Security.Cryptography.MD5", "System.Security.Cryptography.HashAlgorithm",
        "System.Security.Cryptography.IncrementalHash", "System.Security.Cryptography.HashAlgorithmName", "System.Security.Cryptography.CryptographicOperations",
    ];

    /// <summary>The members of these types that are harmless. The others are not.</summary>
    private static readonly Dictionary<string, (string[] Harmless, string Otherwise)> s_some = new()
    {
        ["System.Type"] = (["GetTypeFromHandle", "op_Equality", "op_Inequality", "Equals", "GetHashCode", "ToString", "get_Name", "get_FullName", "get_Namespace", "get_IsValueType", "get_IsEnum", "get_IsPrimitive", "get_IsArray", "get_IsClass",
            "get_IsInterface", "get_IsGenericType", "GetTypeCode", "get_TypeHandle"], Reflection),
        // The others find or call a method by its name.
        ["System.Delegate"] = (["Combine", "Remove", "RemoveAll", "op_Equality", "op_Inequality", "Equals", "GetHashCode", "GetInvocationList", "get_Target"], Reflection),
        ["System.MulticastDelegate"] = (["op_Equality", "op_Inequality", "Equals", "GetHashCode", "GetInvocationList"], Reflection),
        ["System.Reflection.MemberInfo"] = (["get_Name", "Equals", "ToString", "GetHashCode"], Reflection),
        ["System.DateTime"] = (["get_Now", "get_UtcNow", "get_Today", "ToLocalTime", "ToUniversalTime"], Clock),
        ["System.DateTimeOffset"] = (["get_Now", "get_UtcNow", "get_LocalDateTime", "ToLocalTime"], Clock),
        ["System.Guid"] = (["NewGuid", "CreateVersion7"], Chance),
        ["System.GC"] = (["KeepAlive", "SuppressFinalize", "ReRegisterForFinalize", "Collect", "WaitForPendingFinalizers", "AllocateUninitializedArray", "AllocateArray"], Memory),
        ["System.Environment"] = (["get_NewLine", "FailFast", "get_CurrentManagedThreadId"], Machine),
        ["System.Threading.Tasks.Task"] = (["get_CompletedTask", "FromResult", "FromException", "FromCanceled", "get_Result", "get_IsCompleted", "get_IsCompletedSuccessfully", "get_IsFaulted", "get_IsCanceled", "get_Exception", "get_Status",
            "GetAwaiter", "ConfigureAwait", "WhenAll"], Threads),
        ["System.Globalization.CultureInfo"] = (["get_InvariantCulture", "get_NumberFormat", "GetFormat", "Equals"], Machine),
        ["System.Console"] = (["Write", "WriteLine", "get_Out", "get_Error"], Machine),
        ["System.AppContext"] = (["TryGetSwitch"], Files),
        ["System.IO.Path"] = (["Combine", "Join", "GetFileName", "GetExtension", "GetFileNameWithoutExtension", "GetDirectoryName", "ChangeExtension", "HasExtension", "IsPathRooted"], Files),
        ["System.Runtime.InteropServices.Marshal"] = (["SizeOf"], NativeCode),
    };

    /// <summary>For these types, the members named above are the ones that ask, and all others are harmless.</summary>
    private static readonly HashSet<string> s_named = ["System.DateTime", "System.DateTimeOffset", "System.Guid"];

    private static readonly (string Begins, string Kind)[] s_begins =
    [
        ("System.Diagnostics.Stopwatch", Clock), ("System.TimeProvider", Clock), ("System.Threading.Timer", Clock), ("System.Threading.PeriodicTimer", Clock), ("System.Timers.", Clock),
        ("System.Random", Chance), ("System.Security.Cryptography.", Chance),
        ("System.Threading.", Threads), ("System.Linq.Parallel", Threads),
        ("System.Diagnostics.Process", Processes),
        ("System.Net.", Network),
        ("System.IO.", Files),
        ("System.Runtime.InteropServices.", NativeCode),
        ("System.WeakReference", Memory), ("System.TimeZone", Machine), ("System.Globalization.", Machine), ("System.OperatingSystem", Machine),
        ("System.Reflection.", Reflection), ("System.Activator", Reflection), ("System.AppDomain", Reflection), ("System.Runtime.Loader.", Reflection), ("System.Linq.Expressions.", Reflection), ("System.Linq.", Reflection),
        ("System.Runtime.Serialization.", Reflection), ("System.Text.Json.", Reflection), ("System.Xml.", Reflection), ("System.ComponentModel.", Reflection), ("System.Dynamic.", Reflection), ("Microsoft.CSharp.", Reflection),
        ("System.Resources.", Reflection),
    ];

    /// <summary>Of these, only what is named in <see cref="AskedByFramework"/> depends on anything outside.</summary>
    private static readonly string[] s_testFrameworks =
        ["xunit.", "nunit.framework", "Microsoft.VisualStudio.TestPlatform.TestFramework", "MSTest.TestFramework", "FluentAssertions", "AwesomeAssertions", "Shouldly"];

    /// <summary>Whether a type of .NET is one that no type of the project can stand for: numbers, dates and collections of what is named beside them.</summary>
    public static bool IsClosed(string type)
        => type.StartsWith("System.Collections.Generic.", StringComparison.Ordinal) || type.StartsWith("System.Collections.Immutable.", StringComparison.Ordinal) || type.StartsWith("System.Numerics.", StringComparison.Ordinal)
            || type is "System.Decimal" or "System.Guid" or "System.DateTime" or "System.DateTimeOffset" or "System.DateOnly" or "System.TimeOnly" or "System.TimeSpan" or "System.Half" or "System.Int128" or "System.UInt128" or "System.Index" or "System.Range"
                or "System.Nullable`1" or "System.Span`1" or "System.ReadOnlySpan`1" or "System.Memory`1" or "System.ReadOnlyMemory`1";

    /// <summary>Whether a type of .NET makes objects of its type argument by itself, so that nothing in the project names their constructor.</summary>
    public static bool MakesObjects(string type) => type is "System.Lazy`1" or "System.Runtime.CompilerServices.ConditionalWeakTable`2";

    /// <summary>What code that is not the project's asks for, or null when it asks for nothing.</summary>
    /// <param name="assembly">Where it is.</param>
    /// <param name="type">The full name of the type, without type arguments.</param>
    /// <param name="member">The member. A constructor is <c>.ctor</c>.</param>
    /// <param name="parameters">How many parameters it has.</param>
    /// <returns>One of <see cref="Kinds"/>, <see cref="Reflection"/>, or the name of a type of .NET or of a package that this list does not know.</returns>
    public static string? AskedBy(string assembly, string type, string member, int parameters)
    {
        if (IsTestFramework(assembly)) return AskedByFramework(type, member);
        return type.StartsWith("System.", StringComparison.Ordinal) || type.StartsWith("Microsoft.CSharp.", StringComparison.Ordinal) ? AskedByDotnet(type, member, parameters) : assembly;
    }

    public static bool IsTestFramework(string assembly) => Array.Exists(s_testFrameworks, f => assembly.StartsWith(f, StringComparison.OrdinalIgnoreCase));

    private static string? AskedByFramework(string type, string member)
    {
        // These compare what they find in a type, and not what the type says about equality.
        if (Has("Equivalent") || Has("PropertiesComparer") || (Has("Property") && !Has("PropertyChanged"))) return Reflection;
        if (Has("Random")) return Chance;
        if (Has("Timeout") || Has("MaxTime") || Has("CancelAfter") || Has("CompleteWithin") || Has("ExecutionTime") || Has("Stopwatch") || Has("Delayed")) return Clock;
        return Has("Directory") || Has("File") || Has("Deployment") || Has("Approved") ? Files : null;

        bool Has(string word) => type.Contains(word, StringComparison.Ordinal) || member.Contains(word, StringComparison.Ordinal);
    }

    private static string? AskedByDotnet(string type, string member, int parameters)
    {
        int generic = type.IndexOf('`', StringComparison.Ordinal);
        string name = generic < 0 ? type : type[..generic];
        // With a number to begin with, it gives the same numbers each time.
        if (name == "System.Random" && (member != ".ctor" || parameters > 0) && member != "get_Shared") return null;
        if (s_some.TryGetValue(name, out (string[] Members, string Otherwise) some)) return some.Members.Contains(member) == s_named.Contains(name) ? some.Otherwise : null;
        if (s_harmless.Contains(name) || (name.StartsWith("System.", StringComparison.Ordinal) && name.EndsWith("Exception", StringComparison.Ordinal))) return null;
        int nested = type.IndexOf('+', StringComparison.Ordinal);
        if (nested > 0) return AskedByDotnet(type[..nested], member, parameters);
        int dot = name.LastIndexOf('.');
        string space = dot < 0 ? "" : name[..dot];
        // What the compiler calls, for tasks and texts and the like.
        if (space == "System.Runtime.CompilerServices" || s_harmlessNamespaces.Contains(space)) return null;
        return Array.Find(s_begins, b => name.StartsWith(b.Begins, StringComparison.Ordinal)).Kind ?? name;
    }
}

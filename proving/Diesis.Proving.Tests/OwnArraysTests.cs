// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Reflection.Emit;
using System.Runtime.CompilerServices;
using Xunit;
using Xunit.Abstractions;

namespace Diesis.Proving.Tests;

/// <summary>
/// An array that an object made for a private field of its own, and never gives away, is in no other place. The model of a method that writes to it asks for nothing then. <c>samples/Diesis.Samples.Ways</c> has classes
/// for which that is so, and one class for each way in which it is not.
/// </summary>
public sealed class OwnArraysTests(ITestOutputHelper output)
{
    private const string Own = "Diesis.Samples.Ways.Own", NotOwn = "Diesis.Samples.Ways.NotOwn";

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void The_model_asks_for_nothing_about_arrays_that_only_one_object_has(bool optimized)
        => ForEach(optimized, Own, 8, static (models, method, compiled, arguments) =>
        {
            models.Add(method);
            return Differs(models, method, compiled, arguments) is { } problem ? $"the model {problem}" : null;
        });

    /// <summary>Each of these classes is one for which a rule that knows less would leave the condition out. So the call that it gives shows that the model is wrong without.</summary>
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void An_array_that_can_be_in_two_places_is_asked_for(bool optimized)
        => ForEach(optimized, NotOwn, 47, static (models, method, compiled, arguments) =>
        {
            try
            {
                models.Add(method);
                return $"has a model for all calls, and it {Differs(models, method, compiled, arguments) ?? "is right for this one"}";
            }
            catch (NotModeledException problem) when (problem.Construct == MethodTranslator.OnePlace)
            {
                try
                {
                    models.AddWithCondition(method);
                }
                catch (NotModeledException again) when (again.Construct == MethodTranslator.OnePlace)
                {
                    // Nobody can call it with different places.
                    return null;
                }
                return Differs(models, method, compiled, arguments) is null ? "has nothing in two places in this call" : null;
            }
            catch (NotModeledException problem) when (problem.Construct is "a copy of a struct that has an array or object" or "a type with a layout of its own")
            {
                return null;
            }
        });

    /// <summary>These are the methods of .NET that count as handing an array on to nobody. When it had one of them, the array is gone as soon as its variable is.</summary>
    [Theory]
    [InlineData("copy")]
    [InlineData("clear")]
    [InlineData("length")]
    [InlineData("first values")]
    [InlineData("nothing")]
    public void What_NET_is_handed_here_it_does_not_keep(string call)
    {
        WeakReference[] arrays = Used(call);
        GC.Collect();
        GC.WaitForPendingFinalizers();
        GC.Collect();
        Assert.All(arrays, static a => Assert.False(a.IsAlive));
        Assert.Empty(Array.Empty<int>());

        [MethodImpl(MethodImplOptions.NoInlining)]
        static WeakReference[] Used(string call)
        {
            int[] one = [1, 2, 3, 4, 5, 6, 7, 8], other = new int[8];
            if (call == "copy") Array.Copy(one, other, 8);
            if (call == "clear") Array.Clear(one);
            if (call == "length") Assert.Equal(8, ((Array)one).Length);
            // The compiler writes a call of RuntimeHelpers.InitializeArray for this one.
            if (call == "first values") other = [8, 7, 6, 5, 4, 3, 2, 1];
            return [new WeakReference(one), new WeakReference(other)];
        }
    }

    /// <summary>With such a method, code of any assembly has a reference to a private field, and no instruction names the field.</summary>
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_method_that_reaches_private_fields_makes_all_of_them_unknown(bool isThere)
    {
        var written = new PersistedAssemblyBuilder(new AssemblyName("Reached"), typeof(object).Assembly);
        ModuleBuilder module = written.DefineDynamicModule("Reached");
        TypeBuilder type = module.DefineType("Owner", TypeAttributes.Public | TypeAttributes.Sealed);
        FieldBuilder field = type.DefineField("_one", typeof(int[]), FieldAttributes.Private);
        ILGenerator code = type.DefineConstructor(MethodAttributes.Public, CallingConventions.Standard, []).GetILGenerator();
        code.Emit(OpCodes.Ldarg_0);
        code.Emit(OpCodes.Call, typeof(object).GetConstructor([])!);
        code.Emit(OpCodes.Ldarg_0);
        code.Emit(OpCodes.Ldc_I4_2);
        code.Emit(OpCodes.Newarr, typeof(int));
        code.Emit(OpCodes.Stfld, field);
        code.Emit(OpCodes.Ret);
        type.CreateType();
        if (isThere)
        {
            TypeBuilder other = module.DefineType("Other", TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.Abstract);
            MethodBuilder reach = other.DefineMethod("Reach", MethodAttributes.Public | MethodAttributes.Static, typeof(int[]).MakeByRefType(), [type]);
            reach.SetImplementationFlags(MethodImplAttributes.InternalCall);
            reach.SetCustomAttribute(new CustomAttributeBuilder(typeof(UnsafeAccessorAttribute).GetConstructor([typeof(UnsafeAccessorKind)])!, [UnsafeAccessorKind.Field],
                [typeof(UnsafeAccessorAttribute).GetProperty(nameof(UnsafeAccessorAttribute.Name))!], ["_one"]));
            other.CreateType();
        }

        string path = Path.Combine(Directory.CreateTempSubdirectory().FullName, "Reached.dll");
        try
        {
            written.Save(path);
            using CodeLibrary library = CodeLibrary.Beside(path);
            CodeAssembly read = library.Open(path);
            Assert.Equal(!isThere, read.OwnFields.IsOwn(read.Metadata.FieldDefinitions.Single()));
        }
        finally
        {
            Directory.Delete(Path.GetDirectoryName(path)!, recursive: true);
        }
    }

    private void ForEach(bool optimized, string kind, int atLeast, Func<CodeModels, CilMethod, MethodInfo, object[], string?> problemOf)
    {
        string path = Path.Combine(Path.GetDirectoryName(CompiledCodeSupport.Samples(optimized))!, "Diesis.Samples.Ways.dll");
        var context = new System.Runtime.Loader.AssemblyLoadContext("own", isCollectible: true);
        Assembly loaded = context.LoadFromAssemblyPath(path);
        using CodeLibrary library = CodeLibrary.Beside(path);
        CodeAssembly samples = library.Open(path);
        var wrong = new List<string>();
        int count = 0;
        foreach (Type type in loaded.GetTypes().Where(t => t.Namespace == kind && t.GetMethod("Call", BindingFlags.Static | BindingFlags.Public | BindingFlags.DeclaredOnly) is not null && !t.IsGenericType))
        {
            count++;
            CilMethod method = CilMethod.OfType(samples, samples.Metadata.TypeDefinitions.Single(t => samples.NameOf(t) == type.FullName)).Single(static m => m.Name == "Write");
            string? problem;
            try
            {
                problem = problemOf(new CodeModels(), method, type.GetMethod("Write")!, (object[])type.GetMethod("Call")!.Invoke(null, null)!);
            }
            catch (NotModeledException refused)
            {
                problem = $"has no model: {refused.Construct}";
            }
            output.WriteLine($"{type.Name}: {problem ?? "as it should be"}");
            if (problem is not null) wrong.Add($"{type.Name}: {problem}");
        }
        context.Unload();
        Assert.True(wrong.Count == 0, string.Join("\n", wrong));
        Assert.True(count >= atLeast, $"{count} classes");
    }

    /// <summary>What the model says and the compiled method does not do, for one call.</summary>
    private static string? Differs(CodeModels models, CilMethod method, MethodInfo compiled, object[] arguments)
    {
        MethodModel model = models.Methods.Select(static m => m.Model).Single(m => m.Method.Display == method.Display);
        object?[] some = CompiledCodeSupport.Inputs(CompiledCodeSupport.LeavesOf(model, compiled), new Random(1), 1).First();
        int next = 0;
        string? changed = null;
        (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, some, place => changed = place, instead: _ => arguments[next++]);
        if (new ModelRunner(models).Agrees(model, given, result, exception, out string ends)) return changed is null ? null : $"does not say that {changed} changes";
        return $"{ends}, and the method {exception ?? "gives something else"}";
    }
}

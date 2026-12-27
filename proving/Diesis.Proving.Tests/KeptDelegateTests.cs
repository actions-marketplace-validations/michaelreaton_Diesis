// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Reflection.Emit;
using System.Runtime.CompilerServices;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>
/// The compiler keeps a delegate that captures nothing in a hidden field, and makes a hidden object for captured variables. A model leaves both out. Code of a person can look almost the
/// same, and then nothing may be left out. Compilers differ in what they write, so the code is written here instruction by instruction.
/// </summary>
public class KeptDelegateTests
{
    private const MethodAttributes Shared = MethodAttributes.Public | MethodAttributes.Static;
    private static readonly string[] TwoMethods = ["Halve", "Double"];
    private static readonly string[] TwoUses = ["Use", "UseAgain"];

    [Theory]
    [InlineData(true, false, null)]
    // `Kept ??= Halve` was compiled to this up to C# 10.
    [InlineData(false, false, "a static field that can change")]
    [InlineData(true, true, "a static field that can change")]
    public void Only_a_hidden_field_that_is_written_once_is_left_out(bool isHidden, bool isWrittenTwice, string? construct)
        => Check(construct, "Twice_with_Halve x1", module =>
        {
            TypeBuilder holder = Class(module, "Holder", isHidden), user = Class(module, "User", false);
            FieldBuilder kept = holder.DefineField("Kept", typeof(Func<int, int>), FieldAttributes.Assembly | FieldAttributes.Static);
            ILGenerator halve = Method(user, "Halve", out MethodBuilder half);
            halve.Emit(OpCodes.Ldarg_0);
            halve.Emit(OpCodes.Ldc_I4_2);
            halve.Emit(OpCodes.Div);
            halve.Emit(OpCodes.Ret);
            MethodBuilder twice = user.DefineMethod("Twice", Shared, typeof(int), [typeof(int), typeof(Func<int, int>)]);
            ILGenerator code = twice.GetILGenerator();
            code.Emit(OpCodes.Ldarg_1);
            code.Emit(OpCodes.Ldarg_1);
            code.Emit(OpCodes.Ldarg_0);
            code.Emit(OpCodes.Callvirt, typeof(Func<int, int>).GetMethod("Invoke")!);
            code.Emit(OpCodes.Callvirt, typeof(Func<int, int>).GetMethod("Invoke")!);
            code.Emit(OpCodes.Ret);
            code = Method(user, "Use", out _);
            Label isThere = code.DefineLabel();
            code.Emit(OpCodes.Ldarg_0);
            code.Emit(OpCodes.Ldsfld, kept);
            code.Emit(OpCodes.Dup);
            code.Emit(OpCodes.Brtrue_S, isThere);
            code.Emit(OpCodes.Pop);
            code.Emit(OpCodes.Ldnull);
            code.Emit(OpCodes.Ldftn, half);
            code.Emit(OpCodes.Newobj, typeof(Func<int, int>).GetConstructors()[0]);
            code.Emit(OpCodes.Dup);
            code.Emit(OpCodes.Stsfld, kept);
            code.MarkLabel(isThere);
            code.Emit(OpCodes.Call, twice);
            code.Emit(OpCodes.Ret);
            if (isWrittenTwice)
            {
                code = user.DefineMethod("Replace", Shared, typeof(void), [typeof(Func<int, int>)]).GetILGenerator();
                code.Emit(OpCodes.Ldarg_0);
                code.Emit(OpCodes.Stsfld, kept);
                code.Emit(OpCodes.Ret);
            }
            return [holder, user];
        });

    /// <summary>The compiler has one hidden field for a method that is named as a delegate in several places.</summary>
    [Theory]
    [InlineData("same", null)]
    [InlineData("another", "a static field that can change")]
    [InlineData("jumps", "a static field that can change")]
    public void A_hidden_field_that_is_always_given_the_same_method_is_left_out(string second, string? construct)
        => Check(construct, "Halve", module =>
        {
            TypeBuilder holder = Class(module, "Holder", true), user = Class(module, "User", false);
            FieldBuilder kept = holder.DefineField("Kept", typeof(Func<int, int>), FieldAttributes.Assembly | FieldAttributes.Static);
            MethodBuilder[] methods = [.. TwoMethods.Select(name =>
            {
                ILGenerator code = Method(user, name, out MethodBuilder method);
                code.Emit(OpCodes.Ldarg_0);
                code.Emit(OpCodes.Ldc_I4_2);
                code.Emit(name == "Halve" ? OpCodes.Div : OpCodes.Mul);
                code.Emit(OpCodes.Ret);
                return method;
            })];
            foreach (string name in TwoUses)
            {
                ILGenerator code = Method(user, name, out _);
                Label isThere = code.DefineLabel(), isMade = code.DefineLabel();
                code.Emit(OpCodes.Ldsfld, kept);
                code.Emit(OpCodes.Dup);
                code.Emit(OpCodes.Brtrue_S, isThere);
                code.Emit(OpCodes.Pop);
                if (name == "UseAgain" && second == "jumps")
                {
                    code.Emit(OpCodes.Ldnull);
                    code.Emit(OpCodes.Ldarg_0);
                    code.Emit(OpCodes.Brtrue_S, isMade);
                    code.Emit(OpCodes.Pop);
                }
                code.Emit(OpCodes.Ldnull);
                code.Emit(OpCodes.Ldftn, methods[name == "UseAgain" && second == "another" ? 1 : 0]);
                code.Emit(OpCodes.Newobj, typeof(Func<int, int>).GetConstructors()[0]);
                code.MarkLabel(isMade);
                code.Emit(OpCodes.Dup);
                code.Emit(OpCodes.Stsfld, kept);
                code.MarkLabel(isThere);
                code.Emit(OpCodes.Ldarg_0);
                code.Emit(OpCodes.Callvirt, typeof(Func<int, int>).GetMethod("Invoke")!);
                code.Emit(OpCodes.Ret);
            }
            return [holder, user];
        });

    /// <summary>The object for captured variables begins with zeros. One whose constructor puts something there does not.</summary>
    [Theory]
    [InlineData(false, "0#32")]
    [InlineData(true, "5#32")]
    public void The_constructor_of_a_hidden_object_counts_when_it_does_something(bool setsFive, string expected)
        => Check(null, expected, module =>
        {
            TypeBuilder hidden = Class(module, "Holder", true), user = Class(module, "User", false);
            FieldBuilder number = hidden.DefineField("Number", typeof(int), FieldAttributes.Public);
            ConstructorBuilder constructor = hidden.DefineConstructor(MethodAttributes.Public, CallingConventions.HasThis, []);
            ILGenerator code = constructor.GetILGenerator();
            code.Emit(OpCodes.Ldarg_0);
            code.Emit(OpCodes.Call, typeof(object).GetConstructor([])!);
            if (setsFive)
            {
                code.Emit(OpCodes.Ldarg_0);
                code.Emit(OpCodes.Ldc_I4_5);
                code.Emit(OpCodes.Stfld, number);
            }
            code.Emit(OpCodes.Ret);
            code = Method(user, "Use", out _);
            code.Emit(OpCodes.Newobj, constructor);
            code.Emit(OpCodes.Ldfld, number);
            code.Emit(OpCodes.Ret);
            return [hidden, user];
        });

    private static TypeBuilder Class(ModuleBuilder module, string name, bool isHidden)
    {
        TypeBuilder type = module.DefineType("Written." + name, TypeAttributes.Public | TypeAttributes.Class | TypeAttributes.Sealed, typeof(object));
        if (isHidden) type.SetCustomAttribute(new CustomAttributeBuilder(typeof(CompilerGeneratedAttribute).GetConstructor([])!, []));
        return type;
    }

    private static ILGenerator Method(TypeBuilder type, string name, out MethodBuilder method)
    {
        method = type.DefineMethod(name, Shared, typeof(int), [typeof(int)]);
        return method.GetILGenerator();
    }

    private static void Check(string? construct, string expected, Func<ModuleBuilder, TypeBuilder[]> write)
    {
        string folder = Directory.CreateTempSubdirectory("diesis-written-").FullName;
        try
        {
            string path = Path.Combine(folder, "Written.dll");
            var assembly = new PersistedAssemblyBuilder(new AssemblyName("Written"), typeof(object).Assembly);
            foreach (TypeBuilder type in write(assembly.DefineDynamicModule("Written"))) type.CreateType();
            assembly.Save(path);
            if (construct is not null)
            {
                Assert.Equal(construct, Assert.Throws<NotModeledException>(() => TextOf(path)).Construct);
                return;
            }
            string text = TextOf(path);
            Assert.True(text.Contains(expected, StringComparison.Ordinal), text);
        }
        finally
        {
            Directory.Delete(folder, recursive: true);
        }
    }

    private static string TextOf(string path)
    {
        using CodeLibrary library = CodeLibrary.Beside(path);
        var models = new CodeModels();
        foreach (CilMethod method in CodeModels.Find(library.Open(path), "Written.User.Use")) models.Add(method);
        return models.Write();
    }
}

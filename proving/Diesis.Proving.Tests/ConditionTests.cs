// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Reflection;
using System.Reflection.Emit;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>A condition behind <c>catch</c>, and <c>throw;</c>. That the models of ordinary ones agree with .NET is in <see cref="CompiledCodeTests"/>. Here is what has no model.</summary>
public sealed class ConditionTests
{
    /// <summary>.NET asks all conditions up to the block that catches before it runs any <c>finally</c>. A model runs one after the other, so it is refused where that can be seen.</summary>
    [Theory]
    [InlineData("AskedBeforeAFinally", "a condition of a catch block that is asked before a finally block runs")]
    [InlineData("AskedAgainBeforeAFinally", "a condition of a catch block that is asked before a finally block runs")]
    [InlineData("AnyLength", "a new array of any length where the end of the memory is caught")]
    [InlineData("AnyLengthInTheCondition", "a new array of any length where the end of the memory is caught")]
    [InlineData("Message", "a reference that is not known")]
    [InlineData("OtherType", "a test of an exception for a type that is no exception")]
    public void What_a_model_cannot_say_about_a_condition_behind_catch_is_refused_by_name(string method, string construct)
    {
        foreach (bool optimized in new[] { true, false })
        {
            string got = Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsOf(CompiledCodeSupport.Samples(optimized), "Diesis.Samples.RefusedConditions." + method)).Construct;
            Assert.True(construct == got, got);
        }
    }

    /// <summary>A condition ends with 0 or 1. What .NET does with another number, or with a way out of a condition, is written nowhere, and C# writes no such code.</summary>
    [Theory]
    [InlineData("as C# writes it", null)]
    [InlineData("two", "a damaged condition of a catch block")]
    [InlineData("the number itself", "a damaged condition of a catch block")]
    [InlineData("a jump to the end with a number", "a damaged condition of a catch block")]
    [InlineData("a choice of jumps to the end", "a damaged condition of a catch block")]
    [InlineData("the exception below the answer", "a damaged condition of a catch block")]
    [InlineData("the exception below the answer where nothing fails", "a damaged condition of a catch block")]
    [InlineData("nothing below an instruction that takes two", "a damaged condition of a catch block")]
    [InlineData("nothing below an instruction that takes two where nothing fails", "a damaged condition of a catch block")]
    [InlineData("a variable that is not there, where nothing fails", "a variable that does not exist")]
    [InlineData("an argument that is not there, where nothing fails", "a variable that does not exist")]
    [InlineData("an interface", "a catch block for an interface")]
    public void A_condition_that_is_not_as_a_compiler_writes_it_is_refused(string way, string? construct)
        => KeptDelegateTests.Check(construct, "Use", module =>
        {
            TypeBuilder user = KeptDelegateTests.Class(module, "User", false);
            ILGenerator code = user.DefineMethod("Use", MethodAttributes.Public | MethodAttributes.Static, typeof(int), [typeof(int)]).GetILGenerator();
            LocalBuilder result = code.DeclareLocal(typeof(int));
            code.BeginExceptionBlock();
            code.Emit(OpCodes.Ldc_I4_5);
            if (!way.EndsWith("where nothing fails", StringComparison.Ordinal))
            {
                code.Emit(OpCodes.Ldarg_0);
                code.Emit(OpCodes.Div);
            }
            code.Emit(OpCodes.Stloc, result);
            code.BeginExceptFilterBlock();
            Label end = code.DefineLabel(), other = code.DefineLabel();
            if (way != "an interface" && !way.StartsWith("the exception", StringComparison.Ordinal)) code.Emit(OpCodes.Pop);
            switch (way)
            {
                case "the exception below the answer" or "the exception below the answer where nothing fails":
                    code.Emit(OpCodes.Ldc_I4_1);
                    break;
                case "nothing below an instruction that takes two" or "nothing below an instruction that takes two where nothing fails":
                    code.Emit(OpCodes.Ldarg_0);
                    code.Emit(OpCodes.Cgt_Un);
                    break;
                case "a variable that is not there, where nothing fails" or "an argument that is not there, where nothing fails":
                    code.Emit(way.StartsWith("a variable", StringComparison.Ordinal) ? OpCodes.Ldloc : OpCodes.Ldarg, (short)99);
                    code.Emit(OpCodes.Ldc_I4_0);
                    code.Emit(OpCodes.Ceq);
                    break;
                case "an interface":
                    // Every exception is of this one, and its base classes do not say so.
                    code.Emit(OpCodes.Isinst, typeof(System.Runtime.Serialization.ISerializable));
                    code.Emit(OpCodes.Dup);
                    code.Emit(OpCodes.Brtrue, other);
                    code.Emit(OpCodes.Pop);
                    code.Emit(OpCodes.Ldc_I4_0);
                    code.Emit(OpCodes.Br, end);
                    code.MarkLabel(other);
                    code.Emit(OpCodes.Pop);
                    code.Emit(OpCodes.Ldc_I4_1);
                    break;
                case "as C# writes it":
                    code.Emit(OpCodes.Ldarg_0);
                    code.Emit(OpCodes.Ldc_I4_0);
                    code.Emit(OpCodes.Cgt_Un);
                    break;
                case "two":
                    code.Emit(OpCodes.Ldc_I4_2);
                    break;
                case "the number itself":
                    code.Emit(OpCodes.Ldarg_0);
                    break;
                case "a jump to the end with a number":
                    code.Emit(OpCodes.Ldarg_0);
                    code.Emit(OpCodes.Ldc_I4_0);
                    code.Emit(OpCodes.Bge, other);
                    code.Emit(OpCodes.Ldarg_0);
                    code.Emit(OpCodes.Br, end);
                    code.MarkLabel(other);
                    code.Emit(OpCodes.Ldc_I4_1);
                    break;
                default:
                    code.Emit(OpCodes.Ldc_I4_1);
                    code.Emit(OpCodes.Ldarg_0);
                    code.Emit(OpCodes.Brtrue, end);
                    code.Emit(OpCodes.Pop);
                    code.Emit(OpCodes.Ldc_I4_0);
                    break;
            }
            code.MarkLabel(end);
            code.BeginCatchBlock(null!);
            code.Emit(OpCodes.Pop);
            code.Emit(OpCodes.Ldc_I4_7);
            code.Emit(OpCodes.Stloc, result);
            code.EndExceptionBlock();
            code.Emit(OpCodes.Ldloc, result);
            code.Emit(OpCodes.Ret);
            return [user];
        });

    /// <summary>.NET reads a block that handles an exception before the method runs, also when nothing in the method can fail. It runs nothing of a method with such a block as here.</summary>
    [Theory]
    [InlineData("as C# writes it", null)]
    [InlineData("nothing left to take", "a damaged block for an exception")]
    [InlineData("two depths at one place", "a damaged block for an exception")]
    [InlineData("a variable that is not there", "a variable that does not exist")]
    [InlineData("an argument that is not there", "a variable that does not exist")]
    public void A_block_for_an_exception_that_never_comes_is_read_too(string way, string? construct)
    {
        foreach (bool isLast in (bool[])[false, true])
        {
            KeptDelegateTests.Check(construct, "Use", module =>
            {
                TypeBuilder user = KeptDelegateTests.Class(module, "User", false);
                ILGenerator code = user.DefineMethod("Use", MethodAttributes.Public | MethodAttributes.Static, typeof(int), [typeof(int)]).GetILGenerator();
                LocalBuilder result = code.DeclareLocal(typeof(int));
                code.BeginExceptionBlock();
                code.Emit(OpCodes.Ldc_I4_5);
                code.Emit(OpCodes.Stloc, result);
                if (isLast) code.BeginFinallyBlock();
                else code.BeginCatchBlock(typeof(Exception));
                if (!isLast) code.Emit(OpCodes.Pop);
                Label other = code.DefineLabel();
                switch (way)
                {
                    case "nothing left to take":
                        code.Emit(OpCodes.Pop);
                        break;
                    case "two depths at one place":
                        code.Emit(OpCodes.Ldarg_0);
                        code.Emit(OpCodes.Brtrue, other);
                        code.Emit(OpCodes.Ldc_I4_1);
                        code.MarkLabel(other);
                        break;
                    case "a variable that is not there" or "an argument that is not there":
                        code.Emit(way.StartsWith("a variable", StringComparison.Ordinal) ? OpCodes.Ldloc : OpCodes.Ldarg, (short)99);
                        code.Emit(OpCodes.Pop);
                        break;
                    default:
                        code.Emit(OpCodes.Ldarg_0);
                        code.Emit(OpCodes.Brtrue, other);
                        code.Emit(OpCodes.Nop);
                        code.MarkLabel(other);
                        break;
                }
                code.EndExceptionBlock();
                code.Emit(OpCodes.Ldloc, result);
                code.Emit(OpCodes.Ret);
                return [user];
            }, runs: construct is null);
        }
    }

    /// <summary>The first piece of the block that catches has nothing in it that looks at the exception.</summary>
    [Fact]
    public void A_catch_block_can_begin_with_an_instruction_that_does_nothing()
        => KeptDelegateTests.Check(null, "Use", static module =>
        {
            TypeBuilder user = KeptDelegateTests.Class(module, "User", false);
            ILGenerator code = user.DefineMethod("Use", MethodAttributes.Public | MethodAttributes.Static, typeof(int), [typeof(int)]).GetILGenerator();
            LocalBuilder result = code.DeclareLocal(typeof(int));
            Label again = code.DefineLabel(), end = code.DefineLabel();
            code.BeginExceptionBlock();
            code.Emit(OpCodes.Ldc_I4_5);
            code.Emit(OpCodes.Ldarg_0);
            code.Emit(OpCodes.Div);
            code.Emit(OpCodes.Stloc, result);
            code.BeginCatchBlock(typeof(DivideByZeroException));
            code.Emit(OpCodes.Nop);
            code.MarkLabel(again);
            code.Emit(OpCodes.Pop);
            code.Emit(OpCodes.Ldc_I4_7);
            code.Emit(OpCodes.Stloc, result);
            code.Emit(OpCodes.Leave, end);
            // Nobody comes here, and yet the place that it goes to begins a new piece.
            code.Emit(OpCodes.Ldnull);
            code.Emit(OpCodes.Br, again);
            code.EndExceptionBlock();
            code.MarkLabel(end);
            code.Emit(OpCodes.Ldloc, result);
            code.Emit(OpCodes.Ret);
            return [user];
        }, runs: true);
}

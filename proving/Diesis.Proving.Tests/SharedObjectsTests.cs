// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Threading;
using System.Threading.Tasks;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>
/// Objects that a container has together with a caller or with another container. <c>samples/Diesis.Samples.Ways</c> has a method for each way of them into a container, each way out of it, each that may have
/// the same object, and each method that writes to the object. Not one kind of copy is named here or in the translator: a way that is forgotten in both would be one that nobody sees.
/// </summary>
public sealed class SharedObjectsTests
{
    private const string OnePlace = "two references that may be to one place";

    /// <summary>
    /// A model gets the same for two objects with equal fields as for one that is given twice. So .NET may not give something else for them, unless the model has the condition that they are two.
    /// </summary>
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void An_object_that_two_have_is_seen_on_every_way_into_a_container_and_out_of_it(bool optimized)
    {
        var tried = new Ways(optimized);
        Assert.True(tried.Wrong.Count == 0, string.Join("\n", tried.Wrong.Order().Take(40)));
        Assert.True(tried.Methods > 8000 && tried.Differ > 5000, $"{tried.Methods} methods, and for {tried.Differ} of them it matters who has an object");
        // What was made here is still known to be new, wherever it is put. Each of these has nine ways out with a model.
        Assert.Equal(["ANestedNewList", "ANestedNewOne", "ANewList", "ANewOne", "ANewOneEach", "Added", "BesideACopy", "HeldNew", "LoopAdds", "LoopAddsNested", "MaybeNew", "NestedNewByCall", "NewByCall"],
            tried.Modeled.Select(static m => m.Split('.')[0]).Distinct().Order(StringComparer.Ordinal));
        Assert.Equal(["Again", "AgainArray", "AgainNested", "EachCall", "InALoop", "Index", "IntoAField", "Last", "LastIndex"], tried.Modeled.Select(static m => m.Split('.', '_')[1]).Distinct().Order(StringComparer.Ordinal));
        Assert.True(tried.Modeled.Count >= 117, $"{tried.Modeled.Count} models");
    }

    /// <summary>A copy of a list in a list, an array, a dictionary, an object or a round of a loop. The first four are the ones that had a model without a condition.</summary>
    [Theory]
    [InlineData("NestedListOne")]
    [InlineData("NestedAddLater")]
    [InlineData("NestedArray")]
    [InlineData("HolderInAList")]
    [InlineData("NestedThreeLater")]
    [InlineData("NestedSecond")]
    [InlineData("NestedCopied")]
    [InlineData("NestedByCall")]
    [InlineData("NestedAddByCall")]
    [InlineData("HolderMovesInto")]
    [InlineData("HolderInAHolder")]
    [InlineData("BranchAdds")]
    [InlineData("BranchThenCopy")]
    [InlineData("LoopOnce")]
    [InlineData("LoopAddsNestedOnceACopy")]
    [InlineData("DeepThree")]
    [InlineData("DeepLoop")]
    [InlineData("HeldInsideNested")]
    [InlineData("NewList")]
    [InlineData("ToArray")]
    public void A_copy_has_the_objects_of_others_wherever_it_is_put(string into)
    {
        foreach (bool optimized in (bool[])[true, false])
        {
            using CodeLibrary library = CodeLibrary.Beside(Ways.PathOf(optimized));
            CilMethod method = Assert.Single(CodeModels.Find(library.Open(Ways.PathOf(optimized)), $"Diesis.Samples.Ways.In{into}.Index_b_PutBackTurned"));
            Assert.Equal(OnePlace, Assert.Throws<NotModeledException>(() => CodeModels.ModelOf(method)).Construct);
        }
    }

    /// <summary>All methods of the project, each looked at once.</summary>
    private sealed class Ways
    {
        private readonly Assembly _assembly;
        private readonly Type _thing, _holder;
        private readonly Lock _lock = new();

        public int Methods { get; private set; }

        /// <summary>For how many of them .NET gives something else when one object has two names.</summary>
        public int Differ { get; private set; }

        public List<string> Modeled { get; } = [];

        public List<string> Wrong { get; } = [];

        public static string PathOf(bool optimized) => Path.Combine(Path.GetDirectoryName(CompiledCodeSupport.Samples(optimized))!, "Diesis.Samples.Ways.dll");

        public Ways(bool optimized)
        {
            string path = PathOf(optimized);
            var context = new System.Runtime.Loader.AssemblyLoadContext("ways", isCollectible: true);
            _assembly = context.LoadFromAssemblyPath(path);
            _thing = _assembly.GetType("Diesis.Samples.Ways.Thing")!;
            _holder = _assembly.GetType("Diesis.Samples.Ways.Holder")!;
            Parallel.ForEach(_assembly.GetTypes().Where(static t => t.Name.StartsWith("In", StringComparison.Ordinal)), type =>
            {
                using CodeLibrary library = CodeLibrary.Beside(path);
                CodeAssembly samples = library.Open(path);
                foreach (CilMethod method in CilMethod.OfType(samples, samples.Metadata.TypeDefinitions.Single(t => samples.NameOf(t) == type.FullName)).Where(static m => m.IsStatic && !m.IsMadeByCompiler)) Try(method);
            });
            context.Unload();
        }

        private void Try(CilMethod method)
        {
            MethodBase compiled = CompiledCodeSupport.Loaded(_assembly, method);
            MethodModel? model = null;
            var models = new CodeModels();
            try
            {
                models.AddWithCondition(method);
                model = CodeModels.ModelOf(method);
            }
            catch (NotModeledException)
            {
            }

            string name = method.TypeName["Diesis.Samples.Ways.In".Length..] + "." + method.Name;
            string? differs = null, wrong = null;
            foreach ((string who, Func<bool, object[]> make) in compiled.GetParameters()[0].Name == "deep" ? DeepOnes() : PlainOnes())
            {
                object[] shared = make(true);
                string one = Answer(compiled, shared), two = Answer(compiled, make(false));
                if (one == two) continue;
                differs = who;
                bool isExcluded = model is not null && model.DifferentPlaces().Any(p => IsOneParameter(compiled, shared, p.First, p.Second));
                if (model is not null && !isExcluded) wrong ??= $"{name} gives {one} and not {two} when {who}, and the model does not say so";
            }
            if (model is not null) wrong ??= Compared(method, compiled, model, models);
            lock (_lock)
            {
                Methods++;
                if (differs is not null) Differ++;
                if (model is not null) Modeled.Add(name);
                if (wrong is not null) Wrong.Add(wrong);
            }
        }

        private static bool IsOneParameter(MethodBase method, object[] given, string first, string second)
        {
            string[] names = [.. method.GetParameters().Select(static p => p.Name!)];
            return Array.IndexOf(names, first) is >= 0 and int a && Array.IndexOf(names, second) is >= 0 and int b && ReferenceEquals(given[a], given[b]);
        }

        /// <summary>The model beside the method, for objects of which none is given twice.</summary>
        private static string? Compared(CilMethod method, MethodBase compiled, MethodModel model, CodeModels models)
        {
            string? wrong = null;
            var runner = new ModelRunner(models);
            foreach (object?[] input in CompiledCodeSupport.Inputs(CompiledCodeSupport.LeavesOf(model, compiled), new Random(8), 20))
            {
                (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, input, place => wrong = $"{method.Display} changes {place}");
                if (!runner.Agrees(model, given, result, exception, out string ends)) wrong = $"{method.Display} on ({string.Join(", ", input)}): the model {ends}, the method {exception ?? "does not"}";
            }
            return wrong;
        }

        private static string Answer(MethodBase method, object[] given)
        {
            try
            {
                return method.Invoke(null, given)!.ToString()!;
            }
            catch (TargetInvocationException problem)
            {
                return problem.InnerException!.GetType().Name;
            }
        }

        // Each of these is made twice: with one object in two places, and with two objects that have the same number.
        private IEnumerable<(string Who, Func<bool, object[]> Make)> PlainOnes()
        {
            yield return ("b is in src", one => { object b = Thing(1); return [Things(one ? b : Thing(1)), Things(Thing(2)), b]; });
            yield return ("b is the second in src", one => { object b = Thing(1); return [Things(Thing(3), one ? b : Thing(1)), Things(Thing(2)), b]; });
            yield return ("b is in src twice", one => { object b = Thing(1); return [Things(one ? b : Thing(1), one ? b : Thing(1)), Things(Thing(2)), b]; });
            yield return ("b is in other", one => { object b = Thing(1); return [Things(Thing(3)), Things(one ? b : Thing(1)), b]; });
            yield return ("src is other", one => { object src = Things(Thing(1), Thing(4)); return [src, one ? src : Things(Thing(1), Thing(4)), Thing(2)]; });
            yield return ("src and other have one object", one => { object it = Thing(1); return [Things(it), Things(one ? it : Thing(1)), Thing(2)]; });
            yield return ("other has the second of src", one => { object it = Thing(1); return [Things(Thing(3), it), Things(one ? it : Thing(1)), Thing(2)]; });
            yield return ("src has one object twice", one => { object it = Thing(1); return [Things(it, one ? it : Thing(1)), Things(Thing(5)), Thing(2)]; });
            yield return ("all have one object", one => { object it = Thing(1); return [Things(it, one ? it : Thing(1)), Things(one ? it : Thing(1)), one ? it : Thing(1)]; });
        }

        private IEnumerable<(string Who, Func<bool, object[]> Make)> DeepOnes()
        {
            Type things = typeof(List<>).MakeGenericType(_thing);
            yield return ("b is in deep", one => { object b = Thing(1); return [List(things, Things(one ? b : Thing(1)), Things(Thing(6))), Held(Things(Thing(2))), Records(Things(Thing(3))), b]; });
            yield return ("b is in the second of deep", one => { object b = Thing(1); return [List(things, Things(Thing(6)), Things(one ? b : Thing(1))), Held(Things(Thing(2))), Records(Things(Thing(3))), b]; });
            yield return ("b is in held", one => { object b = Thing(1); return [List(things, Things(Thing(6))), Held(Things(one ? b : Thing(1))), Records(Things(Thing(3))), b]; });
            yield return ("b is in recs", one => { object b = Thing(1); return [List(things, Things(Thing(6))), Held(Things(Thing(2))), Records(Things(one ? b : Thing(1))), b]; });
            yield return ("deep and held have one object", one => { object it = Thing(1); return [List(things, Things(it)), Held(Things(one ? it : Thing(1))), Records(Things(Thing(3))), Thing(2)]; });
            yield return ("deep and held have one list", one => { object all = Things(Thing(1)); return [List(things, all), Held(one ? all : Things(Thing(1))), Records(Things(Thing(3))), Thing(2)]; });
            yield return ("deep and recs have one list", one => { object all = Things(Thing(1)); return [List(things, all), Held(Things(Thing(3))), Records(one ? all : Things(Thing(1))), Thing(2)]; });
            yield return ("held and recs have one list", one => { object all = Things(Thing(1)); return [List(things, Things(Thing(3))), Held(all), Records(one ? all : Things(Thing(1))), Thing(2)]; });
            yield return ("deep has one list twice", one => { object all = Things(Thing(1)); return [List(things, all, one ? all : Things(Thing(1))), Held(Things(Thing(3))), Records(Things(Thing(3))), Thing(2)]; });
            yield return ("all have one object", one =>
            {
                object it = Thing(1);
                object Another() => one ? it : Thing(1);
                return [List(things, Things(it), Things(Another())), Held(Things(Another())), Records(Things(Another())), Another()];
            });
        }

        private object Records(object things)
        {
            Type record = _assembly.GetType("Diesis.Samples.Ways.Rec")!;
            return List(record, Activator.CreateInstance(record, things, 1)!);
        }

        private object Thing(int number)
        {
            object made = Activator.CreateInstance(_thing)!;
            _thing.GetField("X")!.SetValue(made, number);
            return made;
        }

        private object Things(params object[] all) => List(_thing, all);

        private object Held(object things)
        {
            object made = Activator.CreateInstance(_holder)!;
            _holder.GetField("All")!.SetValue(made, things);
            return List(_holder, made);
        }

        private static object List(Type of, params object[] all)
        {
            var made = (IList)Activator.CreateInstance(typeof(List<>).MakeGenericType(of))!;
            foreach (object one in all) made.Add(one);
            return made;
        }
    }
}

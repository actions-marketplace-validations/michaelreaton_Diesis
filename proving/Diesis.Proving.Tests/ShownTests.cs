// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>
/// A span or memory is no array of its own. It can show a field of an object, a field of an element, or the bytes of other numbers. A model has two values for one place then, so it is right only for calls with different places,
/// and says so. The calls themselves are made by <see cref="SameObjects"/>, for every sample whose model has no condition.
/// </summary>
public sealed class ShownTests
{
    private const string Shown = "Diesis.Samples.Shown.";

    /// <summary>Each method with the two that have to be different places.</summary>
    [Theory]
    [InlineData("Field", "box", "shown")]
    [InlineData("ReadOfAField", "box", "shown")]
    [InlineData("WriteToASpanOnly", "box", "shown")]
    [InlineData("FieldOfAStruct", "box", "shown")]
    [InlineData("FieldOfAnInnerObject", "box.Inner", "shown")]
    [InlineData("BytesOfAField", "box", "shown")]
    [InlineData("WholeStruct", "box", "shown")]
    [InlineData("FieldByMemory", "box", "shown")]
    [InlineData("FieldByReadOnlyMemory", "box", "shown")]
    [InlineData("FieldOfAnElement", "all", "shown")]
    [InlineData("FieldOfAnElementOfASpan", "all", "shown")]
    [InlineData("BytesOfAnArray", "all", "shown")]
    [InlineData("BytesToRead", "all", "shown")]
    [InlineData("BytesOfASpan", "all", "shown")]
    [InlineData("BytesOfStructs", "all", "shown")]
    [InlineData("BytesOfAList", "all", "shown")]
    [InlineData("NumbersOfBytes", "all", "shown")]
    [InlineData("NumbersOfDays", "all", "shown")]
    [InlineData("NumbersOfCharacters", "all", "shown")]
    [InlineData("BytesOfTruth", "all", "shown")]
    [InlineData("BytesOfDoubles", "all", "shown")]
    [InlineData("BytesOfFloats", "all", "shown")]
    [InlineData("NumbersOfFloats", "all", "shown")]
    [InlineData("FloatsOfDoubles", "all", "shown")]
    [InlineData("BytesOfHiddenFields", "all", "shown")]
    [InlineData("BytesInAnObject", "all", "shown.Some")]
    [InlineData("MemoryInAnObject", "all", "shown.Some")]
    [InlineData("InParameter", "pair", "shown")]
    [InlineData("Numbers", "box", "shown")]
    [InlineData("BytesByReference", "all", "shown")]
    [InlineData("TwoReferences", "large", "small")]
    [InlineData("LengthInTheText", "text", "length")]
    [InlineData("ByACall", "box", "shown")]
    [InlineData("BytesByACall", "all", "shown")]
    public void What_a_span_can_show_is_asked_for(string name, string one, string other)
    {
        foreach (bool optimized in (bool[])[true, false]) Assert.Contains((one, other), Conditions(Shown + name, optimized));
    }

    [Fact]
    public void A_span_over_a_field_of_the_struct_itself_is_asked_for() => Assert.Contains(("self", "shown"), Conditions("Diesis.Samples.ShownPair.WithASpan", true));

    [Fact]
    public void A_memory_over_a_field_of_the_object_that_has_it_is_asked_for() => Assert.Contains(("self", "self.Some"), Conditions("Diesis.Samples.ShownByObject.Write", true));

    /// <summary>Nothing is written, or no span can show what is there.</summary>
    [Theory]
    [InlineData(Shown + "ReadBoth")]
    [InlineData(Shown + "ReadBytes")]
    [InlineData(Shown + "MadeHere")]
    [InlineData(Shown + "MadeHereOnTheStack")]
    [InlineData(Shown + "TextsAndNumbers")]
    [InlineData("Diesis.Samples.ShownHidden.Write")]
    public void Nothing_is_asked_for_where_no_two_can_be_one(string name)
    {
        foreach (bool optimized in (bool[])[true, false]) Assert.Empty(Conditions(name, optimized));
    }

    [Fact]
    public void An_object_in_an_array_of_which_a_span_can_show_a_field_is_refused()
        => Assert.Equal(MethodTranslator.OnePlace, Assert.Throws<NotModeledException>(() => Conditions(Shown + "FieldOfAnObjectInAnArray", true)).Construct);

    /// <summary>What has a span or a reference in a field shows other things too. It has no model, so nothing can be said about it that is wrong.</summary>
    [Theory]
    [InlineData("InAStruct", "the field Some (a span in a field)")]
    [InlineData("InAStructAsReference", "the field One (a reference, a pointer or a type parameter)")]
    [InlineData("MemoryInAStruct", "a change in a struct that has an array or object")]
    [InlineData("Row", "a type with a layout of its own")]
    public void What_shows_other_things_by_a_field_is_refused(string name, string why)
    {
        foreach (bool optimized in (bool[])[true, false]) Assert.Equal(why, Assert.Throws<NotModeledException>(() => Conditions(Shown + name, optimized)).Construct);
    }

    /// <summary>In .NET each of these calls gives something else than two different places would.</summary>
    [Fact]
    public void In_dotnet_a_span_shows_what_is_somewhere_else()
    {
        var box = new Box();
        Assert.Equal(2, Write(ref box.Count, new Span<int>(ref box.Count)));
        var pairs = new (int First, int Second)[1];
        Assert.Equal(2, Write(ref pairs[0].First, new Span<int>(ref pairs[0].First)));
        int[] numbers = [0];
        System.Runtime.InteropServices.MemoryMarshal.AsBytes(numbers.AsSpan())[0] = 2;
        Assert.Equal(BitConverter.IsLittleEndian ? 2 : 2 << 24, numbers[0]);

        static int Write(ref int place, Span<int> shown)
        {
            place = 1;
            shown[0] = 2;
            return place;
        }
    }

    private sealed class Box
    {
        public int Count;
    }

    private static List<(string, string)> Conditions(string name, bool optimized)
    {
        using CodeLibrary library = CodeLibrary.Beside(CompiledCodeSupport.Samples(optimized));
        CilMethod method = CodeModels.Find(library.Open(CompiledCodeSupport.Samples(optimized)), name).Single();
        var models = new CodeModels();
        models.AddWithCondition(method);
        List<(string, string)> places = [.. models.Methods.Select(static m => m.Model).Single(m => m.Method.Display == method.Display).DifferentPlaces()];
        // Without a condition there is a model for all calls, and with one there is none.
        if (places.Count == 0) new CodeModels().Add(method);
        else Assert.Equal(MethodTranslator.OnePlace, Assert.Throws<NotModeledException>(() => new CodeModels().Add(method)).Construct);
        return places;
    }
}

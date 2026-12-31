// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Diagnostics.CodeAnalysis;
using System.Runtime.CompilerServices;

namespace Diesis.Samples;

/// <summary>
/// Every way in which C# says, or does not say, that a field may be null. Each class has one array <c>Items</c>, and where C# lets somebody put null there without a warning, <c>Null</c> makes such an
/// object. A test compares what the models say about the array with .NET.
/// </summary>
internal static class NullMarks
{
    // ---- fields ----
    internal sealed class Plain { public int[] Items = [1]; public static bool IsNull(Plain a) => a.Items is null; public static int Length(Plain a) => a.Items.Length; }
    internal sealed class WithAMark { public int[]? Items = [1]; public static bool IsNull(WithAMark a) => a.Items is null; public static int Length(WithAMark a) => a.Items is null ? -1 : a.Items.Length; public static WithAMark Null() => new() { Items = null }; }
    internal sealed class AllowNullField { [AllowNull] public int[] Items = [1]; public static bool IsNull(AllowNullField a) => a.Items is null; public static int Length(AllowNullField a) => a.Items is null ? -1 : a.Items.Length; public static AllowNullField Null() => new() { Items = null }; }
    internal sealed class MaybeNullField { [MaybeNull] public int[] Items; public void Put(int[] items) => Items = items; public static bool IsNull(MaybeNullField a) => a.Items is null; public static int Length(MaybeNullField a) => a.Items is null ? -1 : a.Items.Length; public static MaybeNullField Null() => new(); }
    internal sealed class DisallowNullField { [DisallowNull] public int[]? Items; public void Put(int[] items) => Items = items; public static bool IsNull(DisallowNullField a) => a.Items is null; public static int Length(DisallowNullField a) => a.Items is null ? -1 : a.Items.Length; public static DisallowNullField Null() => new(); }
    internal sealed class NotNullField { [NotNull] public int[]? Items = [1]; public static bool IsNull(NotNullField a) => a.Items is null; }

    // ---- properties with a field that the compiler makes ----
    internal sealed class PlainProperty { public int[] Items { get; set; } = [1]; public static bool IsNull(PlainProperty a) => a.Items is null; public static int Length(PlainProperty a) => a.Items.Length; }
    internal sealed class PropertyWithAMark { public int[]? Items { get; set; } public static bool IsNull(PropertyWithAMark a) => a.Items is null; public static PropertyWithAMark Null() => new(); }
    internal sealed class AllowNullProperty { [AllowNull] public int[] Items { get; set; } = [1]; public static bool IsNull(AllowNullProperty a) => a.Items is null; public static int Length(AllowNullProperty a) => a.Items is null ? -1 : a.Items.Length; public static AllowNullProperty Null() => new() { Items = null }; }
    internal sealed class MaybeNullProperty { [MaybeNull] public int[] Items { get; set; } public static bool IsNull(MaybeNullProperty a) => a.Items is null; public static int Length(MaybeNullProperty a) => a.Items is null ? -1 : a.Items.Length; public static MaybeNullProperty Null() => new(); }
    internal sealed class BothProperty { [AllowNull, MaybeNull] public int[] Items { get; set; } public static bool IsNull(BothProperty a) => a.Items is null; public static BothProperty Null() => new() { Items = null }; }
    internal sealed class AllowNullOnTheField { [field: AllowNull] public int[] Items { get; set; } = [1]; public static bool IsNull(AllowNullOnTheField a) => a.Items is null; }
    internal sealed class MaybeNullOnTheField { [field: MaybeNull] public int[] Items { get; set; } = [1]; public static bool IsNull(MaybeNullOnTheField a) => a.Items is null; }
    internal sealed class MaybeNullOnTheResult { public int[] Items { [return: MaybeNull] get; set; } = [1]; public static bool IsNull(MaybeNullOnTheResult a) => a.Items is null; }
    internal sealed class AllowNullOnTheValue { public int[] Items { get; [param: AllowNull] set; } = [1]; public static bool IsNull(AllowNullOnTheValue a) => a.Items is null; }
    internal sealed class AllowNullInit { [AllowNull] public int[] Items { get; init; } = [1]; public static bool IsNull(AllowNullInit a) => a.Items is null; public static AllowNullInit Null() => new() { Items = null }; }
    internal sealed class AllowNullWithoutASetter { public AllowNullWithoutASetter(int[]? items) { Items = items; } [AllowNull] public int[] Items { get; } public static bool IsNull(AllowNullWithoutASetter a) => a.Items is null; public static AllowNullWithoutASetter Null() => new(null); }
    internal sealed class AllowNullRequired { [AllowNull] public required int[] Items { get; set; } public static bool IsNull(AllowNullRequired a) => a.Items is null; public static AllowNullRequired Null() => new() { Items = null }; }
    internal sealed class DisallowNullProperty { [DisallowNull] public int[]? Items { get; set; } public static bool IsNull(DisallowNullProperty a) => a.Items is null; public static DisallowNullProperty Null() => new(); }
    internal class AllowNullBelow { [AllowNull] public int[] Items { get; set; } = [1]; }
    internal sealed class AllowNullInTheBase : AllowNullBelow { public static bool IsNull(AllowNullInTheBase a) => a.Items is null; public static AllowNullInTheBase Null() => new() { Items = null }; }
    internal interface IHasItems { [AllowNull] int[] Items { get; set; } }
    internal sealed class ExplicitProperty : IHasItems { [AllowNull] int[] IHasItems.Items { get; set; } = [1]; public static bool IsNull(ExplicitProperty a) => ((IHasItems)a).Items is null; public static ExplicitProperty Null() { var made = new ExplicitProperty(); ((IHasItems)made).Items = null; return made; } }

    // ---- accessors with the word `field` ----
    internal sealed class SetterThatReplacesNull { [AllowNull] public int[] Items { get; set => field = value ?? [1]; } = [1]; public static bool IsNull(SetterThatReplacesNull a) => a.Items is null; public static SetterThatReplacesNull GivenNull() => new() { Items = null }; }
    internal sealed class SetterThatPassesOverNull { public SetterThatPassesOverNull() => Items = null; [AllowNull] public int[] Items { get; set { if (value is not null) field = value; } } public static bool IsNull(SetterThatPassesOverNull a) => a.Items is null; public static int Length(SetterThatPassesOverNull a) => a.Items is null ? -1 : a.Items.Length; public static SetterThatPassesOverNull Null() => new(); }
    internal sealed class SetterThatPutsSometimes { public SetterThatPutsSometimes() => Items = [1]; public int[] Items { get; set { if (value.Length > 1) field = value; } } public static bool IsNull(SetterThatPutsSometimes a) => a.Items is null; public static SetterThatPutsSometimes Null() => new(); }
    // Anybody can write the mark of the compiler, and then C# still says nothing.
    internal sealed class MarkedSetterThatPutsSometimes { public MarkedSetterThatPutsSometimes() => Items = [1]; public int[] Items { get; [CompilerGenerated] set { if (value.Length > 1) field = value; } } public static bool IsNull(MarkedSetterThatPutsSometimes a) => a.Items is null; public static MarkedSetterThatPutsSometimes Null() => new(); }
    internal sealed class MarkedGetterThatKnowsNull { public int[] Items { [CompilerGenerated] get => field ?? []; set; } public static bool HasNone(MarkedGetterThatKnowsNull a) => a.Items.Length == 0; public static MarkedGetterThatKnowsNull Null() => new(); }
    internal sealed class SetterThatPutsAnObjectSometimes { public SetterThatPutsAnObjectSometimes() => Item = new One(5); public One Item { get; set { if (value.Number > 7) field = value; } } public static bool IsNull(SetterThatPutsAnObjectSometimes a) => a.Item is null; public static SetterThatPutsAnObjectSometimes Null() => new(); }
    internal sealed class SetterThatPutsOneOfTwo { public One Item { get; set { if (value.Number > 5) field = new One(5); else field = value; } } = new(5); public static bool IsNull(SetterThatPutsOneOfTwo a) => a.Item is null; public static int Number(SetterThatPutsOneOfTwo a) => a.Item.Number; }
    internal sealed class SetterThatThrows { public One Item { get; set => field = value.Number > 5 ? throw new ArgumentException("large") : value; } = new(5); public static bool IsNull(SetterThatThrows a) => a.Item is null; public static int Number(SetterThatThrows a) => a.Item.Number; }
    internal sealed class SetterThatPutsWhatWasThere { public SetterThatPutsWhatWasThere() => Items = []; public int[] Items { get; set => field = value.Length > 0 ? value : field; } public static bool IsNull(SetterThatPutsWhatWasThere a) => a.Items is null; public static int Length(SetterThatPutsWhatWasThere a) => a.Items is null ? -1 : a.Items.Length; public static SetterThatPutsWhatWasThere Null() => new(); }
    internal sealed class SetterThatReplacesNullByWhatWasThere { public SetterThatReplacesNullByWhatWasThere() => Items = null; [AllowNull] public int[] Items { get; set => field = value ?? field; } public static bool IsNull(SetterThatReplacesNullByWhatWasThere a) => a.Items is null; public static int Length(SetterThatReplacesNullByWhatWasThere a) => a.Items is null ? -1 : a.Items.Length; public static SetterThatReplacesNullByWhatWasThere Null() => new(); }
    internal sealed class SetterThatPutsItBack { public SetterThatPutsItBack() => Items = []; public int[] Items { get; set { int[] before = field; field = value; if (value.Length == 0) field = before; } } public static bool IsNull(SetterThatPutsItBack a) => a.Items is null; public static int Length(SetterThatPutsItBack a) => a.Items is null ? -1 : a.Items.Length; public static SetterThatPutsItBack Null() => new(); }
    internal sealed class SetterThatAsksTheGetter { public SetterThatAsksTheGetter() => Items = []; public int[] Items { get; set => field = value.Length > 0 ? value : Items; } public static bool IsNull(SetterThatAsksTheGetter a) => a.Items is null; public static int Length(SetterThatAsksTheGetter a) => a.Items is null ? -1 : a.Items.Length; public static SetterThatAsksTheGetter Null() => new(); }
    internal sealed class SetterThatAsksAMethod { public SetterThatAsksAMethod() => Items = []; private int[] Before() => Items; public int[] Items { get; set => field = value.Length > 0 ? value : Before(); } public static bool IsNull(SetterThatAsksAMethod a) => a.Items is null; public static int Length(SetterThatAsksAMethod a) => a.Items is null ? -1 : a.Items.Length; public static SetterThatAsksAMethod Null() => new(); }
    internal sealed class SetterThatHandsItOn { public SetterThatHandsItOn() => Items = []; private static int[] Of(SetterThatHandsItOn a) => a.Items; public int[] Items { get; set => field = value.Length > 0 ? value : Of(this); } public static bool IsNull(SetterThatHandsItOn a) => a.Items is null; public static int Length(SetterThatHandsItOn a) => a.Items is null ? -1 : a.Items.Length; public static SetterThatHandsItOn Null() => new(); }
    internal sealed class SetterThatPutsAnotherField { public SetterThatPutsAnotherField() => (Items, _other) = (Array.Empty<int>(), [1]); private readonly int[] _other; public int[] Items { get; set => field = value.Length > 0 ? value : _other; } public static bool IsNull(SetterThatPutsAnotherField a) => a.Items is null; public static int Length(SetterThatPutsAnotherField a) => a.Items is null ? -1 : a.Items.Length; public static SetterThatPutsAnotherField Null() => new(); }
    internal sealed class SetterThatAsksANumber { private int _least; public One Item { get; set { if (value.Number < _least) throw new ArgumentException("small"); field = value; _least++; } } = new(5); public static bool IsNull(SetterThatAsksANumber a) => a.Item is null; public static int Number(SetterThatAsksANumber a) => a.Item.Number; }
    internal sealed class SetterWithoutNullable
    {
        public SetterWithoutNullable() => Items = null;

        [AllowNull]
        public int[] Items
        {
            get;
#nullable disable
            set { field = value; }
#nullable enable
        }

        public static bool IsNull(SetterWithoutNullable a) => a.Items is null;

        public static int Length(SetterWithoutNullable a) => a.Items is null ? -1 : a.Items.Length;

        public static SetterWithoutNullable Null() => new();
    }

    internal sealed class SetterWithALineWithoutNullable
    {
        public SetterWithALineWithoutNullable() => Items = null;

        [AllowNull]
        public int[] Items
        {
            get;
            set
            {
#nullable disable
                field = value;
#nullable enable
            }
        }

        public static bool IsNull(SetterWithALineWithoutNullable a) => a.Items is null;

        public static int Length(SetterWithALineWithoutNullable a) => a.Items is null ? -1 : a.Items.Length;

        public static SetterWithALineWithoutNullable Null() => new();
    }

    internal sealed class GetterThatReplacesNull { [AllowNull] public One Item { get => field ?? new One(5); set; } public static bool IsNull(GetterThatReplacesNull a) => a.Item is null; public static int Number(GetterThatReplacesNull a) => a.Item.Number; public static GetterThatReplacesNull Null() => new() { Item = null }; }
    internal sealed class GetterThatFillsIn { public One Item => field ??= new One(5); public static bool IsNull(GetterThatFillsIn a) => a.Item is null; public static int Number(GetterThatFillsIn a) => a.Item.Number; public static GetterThatFillsIn Null() => new(); }
    internal sealed class GetterThatAsks { public One Item { get { if (field is null) return new One(5); return field; } set; } public static bool IsNull(GetterThatAsks a) => a.Item is null; public static int Number(GetterThatAsks a) => a.Item.Number; public static GetterThatAsks Null() => new(); }
    internal sealed class GetterThatCountsNull { public One Item { get => field is null ? new One(5) : field; set; } public static int Number(GetterThatCountsNull a) => a.Item.Number; public static GetterThatCountsNull Null() => new(); }
    internal sealed class GetterWithoutAQuestion { public One Item { get => field; set; } = new(5); public static bool IsNull(GetterWithoutAQuestion a) => a.Item is null; public static int Number(GetterWithoutAQuestion a) => a.Item.Number; }
    internal sealed class GetterThatCounts { public int[] Items { get => field; set; } = [1]; public int Asked => Items.Length; public static bool IsNull(GetterThatCounts a) => a.Items is null; public static int Length(GetterThatCounts a) => a.Asked; }

    // ---- objects that nothing can change, which are values in a model ----
    internal sealed record One(int Number);
    internal sealed class Object { public One Item = new(5); public static bool IsNull(Object a) => a.Item is null; public static int Number(Object a) => a.Item.Number; }
    internal sealed class ObjectProperty { public One Item { get; set; } = new(5); public static bool IsNull(ObjectProperty a) => a.Item is null; public static int Number(ObjectProperty a) => a.Item.Number; }
    internal sealed class ObjectAllowNull { [AllowNull] public One Item { get; set; } = new(5); public static bool IsNull(ObjectAllowNull a) => a.Item is null; public static int Number(ObjectAllowNull a) => a.Item is null ? -1 : a.Item.Number; public static ObjectAllowNull Null() => new() { Item = null }; }
    internal sealed class ObjectMaybeNull { [MaybeNull] public One Item { get; set; } public static bool IsNull(ObjectMaybeNull a) => a.Item is null; public static int Number(ObjectMaybeNull a) => a.Item is null ? -1 : a.Item.Number; public static ObjectMaybeNull Null() => new(); }
    internal sealed record ObjectOfARecord([property: MaybeNull, AllowNull] One Item) { public static bool IsNull(ObjectOfARecord a) => a.Item is null; public static ObjectOfARecord Null() => new(new One(5)) { Item = null }; }

    // ---- constructors ----
    internal sealed class OfAParameter(int[]? items) { public int[]? Get() => items; public static bool IsNull(OfAParameter a) => a.Get() is null; public static OfAParameter Null() => new(null); }
    internal sealed class OfAnAllowNullParameter([AllowNull] int[] items) { public bool Is() => items is null; public static bool IsNull(OfAnAllowNullParameter a) => a.Is(); public static OfAnAllowNullParameter Null() => new(null); }
    internal sealed record OfARecord(int[]? Items) { public static bool IsNull(OfARecord a) => a.Items is null; public static OfARecord Null() => new((int[]?)null); }
    internal sealed record AllowNullPropertyOfARecord([property: AllowNull] int[] Items) { public static bool IsNull(AllowNullPropertyOfARecord a) => a.Items is null; public static AllowNullPropertyOfARecord Null() => new([1]) { Items = null }; }
    internal sealed record MaybeNullPropertyOfARecord([property: MaybeNull] int[] Items) { public static bool IsNull(MaybeNullPropertyOfARecord a) => a.Items is null; }
    internal sealed class FilledByAMethod { public int[] Items; public FilledByAMethod() { Fill(); } [MemberNotNull(nameof(Items))] private void Fill() { Items = [1]; } public static bool IsNull(FilledByAMethod a) => a.Items is null; }
    internal sealed class FilledWhen { public int[]? Items; public void Put(int[]? items) => Items = items; [MemberNotNullWhen(true, nameof(Items))] public bool HasItems => Items is not null; public static bool IsNull(FilledWhen a) => a.Items is null; public static int Length(FilledWhen a) => a.HasItems ? a.Items.Length : -1; public static FilledWhen Null() => new(); }
    [method: SetsRequiredMembers]
    internal sealed class RequiredIsPromised() { public required int[] Items { get; set; } = [1]; public static bool IsNull(RequiredIsPromised a) => a.Items is null; }

    // ---- type parameters ----
    internal sealed class Of<T>(T items) { public readonly T Items = items; }
    internal sealed class OfOrNull<T>(T? items) { public readonly T? Items = items; }
    internal sealed class OfClass<T>(T items) where T : class? { public readonly T Items = items; }
    internal sealed class OfAllowNull<T>(T items) { [AllowNull] public T Items { get; set; } = items; }
    internal sealed class OfMaybeNull<T> { [MaybeNull] public T Items { get; set; } }
    internal sealed class OfArrays<T>(T[]? items) { public readonly T[]? Items = items; }
    internal static class Generic { public static bool IsNull(Of<int[]?> a) => a.Items is null; public static Of<int[]?> Null() => new(null); }
    internal static class GenericOrNull { public static bool IsNull(OfOrNull<int[]> a) => a.Items is null; public static OfOrNull<int[]> Null() => new(null); }
    internal static class GenericClass { public static bool IsNull(OfClass<int[]?> a) => a.Items is null; public static OfClass<int[]?> Null() => new(null); }
    internal static class GenericAllowNull { public static bool IsNull(OfAllowNull<int[]> a) => a.Items is null; public static OfAllowNull<int[]> Null() => new([1]) { Items = null }; }
    internal static class GenericMaybeNull { public static bool IsNull(OfMaybeNull<int[]> a) => a.Items is null; public static OfMaybeNull<int[]> Null() => new(); }
    internal static class GenericArrays { public static bool IsNull(OfArrays<int> a) => a.Items is null; public static OfArrays<int> Null() => new(null); }
    internal static class Pair { public static bool IsNull((int[]? Items, int) a) => a.Items is null; public static (int[]?, int) Null() => (null, 1); }

    // ---- places in which nothing is said ----
#nullable disable
    internal sealed class SaysNothing { public int[] Items; public void Put(int[] items) => Items = items; public static bool IsNull(SaysNothing a) => a.Items is null; public static SaysNothing Null() => new(); }
    internal sealed class SaysNothingAtAProperty { public int[] Items { get; set; } public static bool IsNull(SaysNothingAtAProperty a) => a.Items is null; public static SaysNothingAtAProperty Null() => new(); }
#nullable restore
    internal sealed class SaysNothingAtOneField { public int[] Others = [1]; public int[] More = [2];
#nullable disable
        public int[] Items;
        public void Put(int[] items) => Items = items;
#nullable restore
        public static bool IsNull(SaysNothingAtOneField a) => a.Items is null; public static SaysNothingAtOneField Null() => new(); }
#nullable disable
    internal static class Quiet {
#nullable restore
        internal sealed class Inside { public int[] Items = [1]; public int[]? Other = [2]; public static bool IsNull(Inside a) => a.Items is null; }
#nullable disable
        internal sealed class InsideToo { public int[] Items; public void Put(int[] items) => Items = items; public static bool IsNull(InsideToo a) => a.Items is null; public static InsideToo Null() => new(); }
    }
#nullable restore

    /// <summary>What is said about null at a parameter, at a result and at an <c>out</c>.</summary>
    internal static class Answers
    {
        public static int AlsoNull(Crate crate) => crate.Perhaps is null ? 0 : 1;
        public static int LengthOfAlsoNull(Crate crate) => crate.Perhaps!.Length;
        public static int OfAnAllowNullParameter([AllowNull] int[] a) => a is null ? -1 : a.Length;
        public static int OfADisallowNullParameter([DisallowNull] int[]? a) => a is null ? -1 : a.Length;
        public static int OfANotNullParameter([NotNull] One? a) { ArgumentNullException.ThrowIfNull(a); return a.Number; }
        public static bool OfAnAllowNullTypeParameter<T>([AllowNull] T a) => a is null;
        public static bool OfATypeParameterThatIsGivenNull() => OfAnAllowNullTypeParameter<One>(null);
        public static bool OfAnyTypeParameter<T>(T a) => a is null;
        public static bool OfAnyTypeParameterThatIsGivenNull() => OfAnyTypeParameter<One?>(null);
        public static bool Try(bool way, [MaybeNullWhen(false)] out One found) { found = way ? new One(5) : null; return way; }
        public static int AfterTry(bool way) => Try(way, out One? found) ? found.Number : -1;
        public static bool AfterTryWithoutAQuestion(bool way) { Try(way, out One? found); return found is null; }
        public static bool TryArray(bool way, [MaybeNullWhen(false)] out int[] found) { found = way ? [1] : null; return way; }
        public static bool AfterTryArray(bool way) { TryArray(way, out int[]? found); return found is null; }
        public static bool TryAny<T>(bool way, T a, [MaybeNullWhen(false)] out T found) { found = way ? a : default; return way; }
        public static bool AfterTryAny(bool way) { TryAny(way, new One(3), out One? found); return found is null; }
        public static bool TryNot(bool way, [NotNullWhen(true)] out One? found) { found = way ? new One(5) : null; return way; }
        public static int AfterTryNot(bool way) => TryNot(way, out One? found) ? found.Number : -1;
        [return: MaybeNull] public static One Perhaps(bool way) => way ? new One(5) : null;
        public static bool PerhapsIsNull(bool way) => Perhaps(way) is null;
        [return: MaybeNull] public static T PerhapsAny<T>(bool way, T a) => way ? a : default;
        public static bool PerhapsAnyIsNull(bool way) => PerhapsAny(way, new One(3)) is null;
        public static T? OrNull<T>(bool way, T a) => way ? a : default;
        public static bool OrNullIsNull(bool way) => OrNull(way, new One(3)) is null;
        [return: NotNullIfNotNull(nameof(a))] public static One? Same(One? a) => a;
        public static bool SameIsNull(One? a) => Same(a) is null;
        public static bool SameOfNull() => Same(null) is null;
        public static bool GivenNull() => SetterThatReplacesNull.GivenNull().Items is null;
        public static int MadeWithNull() => new ObjectAllowNull { Item = null }.Item is null ? 1 : 2;
        public static int MadeWithoutAValue() => new ObjectMaybeNull().Item is null ? 1 : 2;
        public static int FilledIn() => new GetterThatFillsIn().Item.Number;
        public static int Replaced() => GetterThatReplacesNull.Number(new GetterThatReplacesNull { Item = null });
        public static void PutNull(ObjectAllowNull a) => a.Item = null;
        public static void PutNullInAnArray(AllowNullProperty a) => a.Items = null;
        public static void PutNullOrNot(ObjectAllowNull a, One? b) => a.Item = b;
        public static bool AfterNullWasPut(ObjectAllowNull a) { a.Item = null; return a.Item is null; }
    }
}

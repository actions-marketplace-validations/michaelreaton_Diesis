// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Buffers;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using System.Reflection;
using System.Reflection.Emit;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;

namespace Diesis.Proving.Tests;

/// <summary>
/// Makes calls of a method in which two references are to one object, in which two <c>ref</c> parameters are to one place, or in which a span or memory shows a field of an object, a field of an element, or the bytes of
/// an array. A model that states no condition has to be right for such a call too.
/// </summary>
/// <param name="mayBeReferredTo">Whether some code can make a reference to a field. Reflection can do so for each.</param>
internal sealed class SameObjects(Random random, Func<FieldInfo, bool> mayBeReferredTo)
{
    /// <summary>Somewhere a reference is: a parameter, a field of an object or an element of an array.</summary>
    /// <param name="Name">How one gets there: the number of the parameter, then fields and elements.</param>
    /// <param name="Type">What can be put there.</param>
    /// <param name="Owner">The object that has the field or the element. Null for a parameter.</param>
    /// <param name="Member">The field or the element. The same one has another name when the way there is another.</param>
    /// <param name="Get">Gives the reference.</param>
    /// <param name="Set">Puts another one there.</param>
    private sealed record Slot(string Name, Type Type, object? Owner, string Member, Func<object?> Get, Action<object> Set);

    /// <summary>What a <c>ref</c> parameter refers to, when it is no variable of its own.</summary>
    /// <param name="Same">The other parameter, or the one with the object that has the field or the element.</param>
    /// <param name="Field">The field of the object, or of the first element when the other one is an array. Null for another parameter, for the first element itself and for a span over the bytes of the array.</param>
    private sealed record Place(int Same, FieldInfo? Field);

    /// <summary>A memory over a field or over the bytes of an array. .NET lets everybody write such a class.</summary>
    private sealed class Over<T>(SpanOf<T> span, object owner) : MemoryManager<T>
    {
        public override Span<T> GetSpan() => span(owner);

        public override MemoryHandle Pin(int elementIndex = 0) => throw new NotSupportedException();

        public override void Unpin() => throw new NotSupportedException();

        protected override void Dispose(bool disposing)
        {
        }
    }

    private delegate Span<T> SpanOf<T>(object owner);

    private readonly Dictionary<int, Place> _places = [];

    /// <summary>What a parameter that is a span shows, when it is not an array.</summary>
    private readonly Dictionary<int, (Place Place, Type Element)> _shown = [];

    /// <summary>The written calls of a method, by the places that its parameters refer to.</summary>
    private readonly Dictionary<string, Func<object?[], object?>> _callers = [];
    private bool _hasPlaces;

    /// <summary>What was where before the call.</summary>
    private readonly List<(object? Owner, string Member, object There)> _before = [];

    /// <summary>Whether something was shared in the last call.</summary>
    public bool HasShared { get; private set; }

    /// <summary>
    /// Where the caller of the last call still has the array or object that it got as the result, or one inside of that. Null when nowhere. A model that says nothing about it lets a caller write to
    /// the result as if nobody else had it.
    /// </summary>
    public string? ResultIsAlso { get; private set; }

    /// <summary>A place that got another array or object in the last call, and a second place that has the same one. Null when there are no two.</summary>
    public string? FieldIsAlso { get; private set; }

    /// <param name="given">What the method is given, <c>this</c> first. Objects in it are put into others.</param>
    /// <param name="types">The type of each, as the method declares it.</param>
    public void Share(object?[] given, Type[] types)
    {
        _places.Clear();
        _shown.Clear();
        (_hasPlaces, HasShared) = (false, false);
        List<Slot> slots = SlotsOf(given, types);
        for (int tries = 0, wanted = random.Next(1, 4); tries < 20 && wanted > 0; tries++)
        {
            if (slots.Count < 2) break;
            Slot from = slots[random.Next(slots.Count)], to = slots[random.Next(slots.Count)];
            if (from.Get() is not { } shared || to.Get() == shared) continue;
            object? fitting = Fitting(shared, to.Type);
            // An object that leads back to itself has no value in a model.
            if (fitting is null || (to.Owner is { } owner && Reaches(shared, owner))) continue;
            to.Set(fitting);
            HasShared = true;
            wanted--;
            slots = SlotsOf(given, types);
        }
        for (int i = 0; i < types.Length; i++)
        {
            _hasPlaces |= IsSpan(types[i]);
            if (!types[i].IsByRef) continue;
            _hasPlaces = true;
            // The value in the box is one of many calls.
            if (given[i] is { } value && types[i].GetElementType()!.IsValueType) given[i] = RuntimeHelpers.GetObjectValue(value);
        }
        for (int i = 0; i < types.Length; i++)
        {
            if (!types[i].IsByRef || random.Next(4) == 0) continue;
            Type element = types[i].GetElementType()!;
            Place[] places = [.. PlacesFor(i, element, given, types)];
            if (places.Length == 0) continue;
            Place place = places[random.Next(places.Length)];
            _places.Add(i, place);
            given[i] = ValueAt(place, given);
            HasShared = true;
        }
        for (int i = 0; i < types.Length; i++)
        {
            if (!(IsSpan(types[i]) || IsMemory(types[i])) || _places.Values.Any(p => p.Same == i) || random.Next(3) == 0) continue;
            Type element = types[i].GetGenericArguments()[0];
            Place[] places = [.. PlacesToShow(i, element, given, types)];
            if (places.Length == 0) continue;
            Place place = places[random.Next(places.Length)];
            if (IsSpan(types[i]))
            {
                _shown.Add(i, (place, element));
                given[i] = Now(place, element, given);
            }
            else
            {
                Delegate span = place.Field is { } field ? SpanOver(field) : Bytes(nameof(Cast), given[place.Same]!, element).CreateDelegate(typeof(SpanOf<>).MakeGenericType(element));
                given[i] = Helper(types[i].GetGenericTypeDefinition() == typeof(Memory<>) ? nameof(MemoryOver) : nameof(ReadOnlyMemoryOver), element).Invoke(null, [span, given[place.Same]]);
            }
            HasShared = true;
        }
        _before.Clear();
        foreach (Slot slot in SlotsOf(given, types))
            if (slot.Get() is { } there) _before.Add((slot.Owner, slot.Member, there));
    }

    private IEnumerable<Place> PlacesFor(int parameter, Type element, object?[] given, Type[] types)
    {
        for (int k = 0; k < types.Length; k++)
        {
            if (k == parameter) continue;
            if (types[k].IsByRef)
            {
                if (types[k].GetElementType() == element && element.IsValueType && !_places.ContainsKey(k) && !_places.Values.Any(p => p.Same == parameter)) yield return new Place(k, null);
                continue;
            }
            if (types[k].IsValueType || given[k] is not { } owner) continue;
            if (owner is Array { Length: > 0, Rank: 1 } && owner.GetType().GetElementType() == element) yield return new Place(k, null);
            else if (owner is not Array)
                foreach (FieldInfo field in FieldsOf(owner.GetType()))
                    if (field.FieldType == element && !field.IsInitOnly && mayBeReferredTo(field)) yield return new Place(k, field);
        }
    }

    /// <summary>What a span can show of the other things that a method is given.</summary>
    private IEnumerable<Place> PlacesToShow(int parameter, Type element, object?[] given, Type[] types)
    {
        for (int k = 0; k < types.Length; k++)
        {
            if (k == parameter || types[k].IsByRef || (types[k].IsValueType && !IsSpan(types[k])) || _shown.ContainsKey(k) || _shown.Values.Any(s => s.Place.Same == parameter) || given[k] is not { } owner) continue;
            Type? inside = owner is Array { Length: > 0, Rank: 1 } ? owner.GetType().GetElementType() : null;
            if (owner is Array && inside is null) continue;
            if (inside is null || inside is { IsValueType: true, IsPrimitive: false, IsEnum: false })
                foreach (FieldInfo field in FieldsOf(inside ?? owner.GetType()))
                    if (field.FieldType == element && !field.IsInitOnly && mayBeReferredTo(field)) yield return new Place(k, field);
            if (inside is not null && inside != element && IsWhole(inside) && IsWhole(element)) yield return new Place(k, null);
        }

        // Other bytes than these can be no value of the type.
        static bool IsWhole(Type type) => type.IsEnum || (type.IsPrimitive && type != typeof(bool) && type != typeof(float) && type != typeof(double) && type != typeof(nint) && type != typeof(nuint));
    }

    /// <summary>What a span shows now.</summary>
    private static object Now(Place place, Type element, object?[] given)
    {
        object owner = given[place.Same]!;
        if (place.Field is not { } field) return Bytes(nameof(Read), owner, element).Invoke(null, [owner])!;
        Array one = Array.CreateInstance(element, 1);
        one.SetValue(field.GetValue(owner is Array all ? all.GetValue(0) : owner), 0);
        return one;
    }

    private static MethodInfo Helper(string name, params Type[] types) => typeof(SameObjects).GetMethod(name, BindingFlags.Static | BindingFlags.NonPublic)!.MakeGenericMethod(types);

    private static MethodInfo Bytes(string name, object owner, Type element) => Helper(name, owner.GetType().GetElementType()!, element);

    private static Span<T> Cast<TFrom, T>(object owner) where TFrom : struct where T : struct => MemoryMarshal.Cast<TFrom, T>(((TFrom[])owner).AsSpan());

    private static T[] Read<TFrom, T>(object owner) where TFrom : struct where T : struct => Cast<TFrom, T>(owner).ToArray();

    private static Memory<T> MemoryOver<T>(SpanOf<T> span, object owner) => new Over<T>(span, owner).Memory;

    private static ReadOnlyMemory<T> ReadOnlyMemoryOver<T>(SpanOf<T> span, object owner) => new Over<T>(span, owner).Memory;

    private static Delegate SpanOver(FieldInfo field)
    {
        Type span = typeof(Span<>).MakeGenericType(field.FieldType);
        var over = new DynamicMethod("over", span, [typeof(object)], typeof(SameObjects).Module, skipVisibility: true);
        ILGenerator il = over.GetILGenerator();
        il.Emit(OpCodes.Ldarg_0);
        Address(il, field);
        il.Emit(OpCodes.Newobj, span.GetConstructor([field.FieldType.MakeByRefType()])!);
        il.Emit(OpCodes.Ret);
        return over.CreateDelegate(typeof(SpanOf<>).MakeGenericType(field.FieldType));
    }

    /// <summary>From an object to the address of its field, or from an array to that of a field of its first element.</summary>
    private static void Address(ILGenerator il, FieldInfo field)
    {
        Type owner = field.DeclaringType!;
        il.Emit(OpCodes.Castclass, owner.IsValueType ? owner.MakeArrayType() : owner);
        if (owner.IsValueType)
        {
            il.Emit(OpCodes.Ldc_I4_0);
            il.Emit(OpCodes.Ldelema, owner);
        }
        il.Emit(OpCodes.Ldflda, field);
    }

    /// <summary>What is in the places that <c>ref</c> parameters refer to and that spans show, after the call.</summary>
    public void ReadBack(object?[] given)
    {
        foreach ((int parameter, Place place) in _places) given[parameter] = ValueAt(place, given);
        foreach ((int parameter, (Place place, Type element)) in _shown) given[parameter] = Now(place, element, given);
    }

    /// <summary>Looks for arrays and objects that are in two places now.</summary>
    private void LookAtWhatIsShared(object?[] given, Type[] types, object? result)
    {
        (ResultIsAlso, FieldIsAlso) = (null, null);
        (Slot At, object There)[] places = [.. SlotsOf(given, types).Where(static s => s.Get() is { } there && CanChange(there)).Select(static s => (s, s.Get()!))];
        foreach (IGrouping<object, (Slot At, object There)> same in places.GroupBy(static p => p.There, ReferenceEqualityComparer.Instance))
            if (same.Count() > 1 && same.Any(p => !_before.Exists(b => b.Owner == p.At.Owner && b.Member == p.At.Member && b.There == p.There))) FieldIsAlso = string.Join(" and ", same.Select(static p => p.At.Name));
        if (result is null) return;
        foreach (Slot slot in SlotsOf([result], [result.GetType()]))
            if (slot.Get() is { } inside && CanChange(inside) && places.FirstOrDefault(p => p.There == inside) is { At: { } at }) ResultIsAlso = at.Name;
    }

    private static bool CanChange(object there)
        => there is Array array ? array.Length > 0 : there.GetType().Assembly == typeof(object).Assembly ? there is System.Collections.ICollection : FieldsOf(there.GetType()).Any(static f => !f.IsInitOnly);

    private static object? ValueAt(Place place, object?[] given)
        => place.Field is { } field ? field.GetValue(given[place.Same]) : given[place.Same] is Array array ? array.GetValue(0) : given[place.Same];

    /// <summary>Runs the method. Reflection gives each <c>ref</c> parameter a variable of its own, so a call with such parameters is written here.</summary>
    /// <param name="compiled">The method, which is the same each time.</param>
    /// <param name="given">What it is given, <c>this</c> first. Afterwards it has what the method has left there.</param>
    /// <param name="types">The type of each, as the method declares it.</param>
    public object? Invoke(MethodBase compiled, object?[] given, Type[] types)
    {
        if (!_hasPlaces || compiled is not MethodInfo method)
        {
            object?[] arguments = [.. given.Skip(compiled.IsStatic ? 0 : 1)];
            object? result = compiled.Invoke(compiled.IsStatic ? null : given[0], arguments);
            for (int i = 0; i < arguments.Length; i++)
                if (types[i + given.Length - arguments.Length].IsByRef) given[i + given.Length - arguments.Length] = arguments[i];
            LookAtWhatIsShared(given, types, result);
            return result;
        }
        string which = string.Join(' ', _places.OrderBy(static p => p.Key)) + string.Join(' ', _shown.OrderBy(static p => p.Key));
        if (!_callers.TryGetValue(which, out Func<object?[], object?>? call)) _callers.Add(which, call = CallOf(method, types, given));
        try
        {
            object? result = call(given);
            LookAtWhatIsShared(given, types, result);
            return result;
        }
        catch (Exception thrown)
        {
            throw new TargetInvocationException(thrown);
        }
    }

    private Func<object?[], object?> CallOf(MethodInfo method, Type[] types, object?[] given)
    {
        var caller = new DynamicMethod("call", typeof(object), [typeof(object?[])], typeof(SameObjects).Module, skipVisibility: true);
        ILGenerator il = caller.GetILGenerator();
        var locals = new LocalBuilder?[types.Length];
        for (int i = 0; i < types.Length; i++)
        {
            // A reference has no box in which a method can change it.
            if (!types[i].IsByRef || types[i].GetElementType() is not { IsValueType: false } element) continue;
            locals[i] = il.DeclareLocal(element);
            Load(i);
            il.Emit(OpCodes.Castclass, element);
            il.Emit(OpCodes.Stloc, locals[i]!);
        }
        for (int i = 0; i < types.Length; i++)
        {
            Type type = types[i];
            if (!type.IsByRef)
            {
                if (_shown.TryGetValue(i, out (Place Place, Type Element) shown))
                {
                    Load(shown.Place.Same);
                    if (shown.Place.Field is { } inside)
                    {
                        Address(il, inside);
                        il.Emit(OpCodes.Newobj, type.GetConstructor([shown.Element.MakeByRefType()])!);
                        continue;
                    }
                    Type span = typeof(Span<>).MakeGenericType(shown.Element);
                    il.Emit(OpCodes.Call, Bytes(nameof(Cast), given[shown.Place.Same]!, shown.Element));
                    if (type != span) il.Emit(OpCodes.Call, span.GetMethod("op_Implicit", [span])!);
                    continue;
                }
                Load(i);
                if (IsSpan(type))
                {
                    Type array = type.GetGenericArguments()[0].MakeArrayType();
                    il.Emit(OpCodes.Castclass, array);
                    il.Emit(OpCodes.Newobj, type.GetConstructor([array])!);
                    continue;
                }
                il.Emit(OpCodes.Unbox_Any, type);
                continue;
            }
            Type element = type.GetElementType()!;
            if (_places.TryGetValue(i, out Place? place) && place.Field is { } field)
            {
                Load(place.Same);
                il.Emit(OpCodes.Castclass, field.DeclaringType!);
                il.Emit(OpCodes.Ldflda, field);
            }
            else if (place is not null && !types[place.Same].IsByRef)
            {
                Load(place.Same);
                il.Emit(OpCodes.Castclass, element.MakeArrayType());
                il.Emit(OpCodes.Ldc_I4_0);
                il.Emit(OpCodes.Ldelema, element);
            }
            else if (locals[i] is { } local)
            {
                il.Emit(OpCodes.Ldloca, local);
            }
            else
            {
                Load(place?.Same ?? i);
                il.Emit(OpCodes.Unbox, element);
            }
        }
        il.Emit(method.IsStatic || method.DeclaringType!.IsValueType ? OpCodes.Call : OpCodes.Callvirt, method);
        LocalBuilder? given0 = null;
        if (method.ReturnType == typeof(void))
        {
            il.Emit(OpCodes.Ldnull);
        }
        else
        {
            given0 = il.DeclareLocal(method.ReturnType);
            il.Emit(OpCodes.Stloc, given0);
        }
        for (int i = 0; i < types.Length; i++)
        {
            if (locals[i] is not { } local) continue;
            il.Emit(OpCodes.Ldarg_0);
            il.Emit(OpCodes.Ldc_I4, i);
            il.Emit(OpCodes.Ldloc, local);
            il.Emit(OpCodes.Stelem_Ref);
        }
        if (given0 is not null)
        {
            il.Emit(OpCodes.Ldloc, given0);
            il.Emit(OpCodes.Box, method.ReturnType);
        }
        il.Emit(OpCodes.Ret);
        return caller.CreateDelegate<Func<object?[], object?>>();

        void Load(int number)
        {
            il.Emit(OpCodes.Ldarg_0);
            il.Emit(OpCodes.Ldc_I4, number);
            il.Emit(OpCodes.Ldelem_Ref);
        }
    }

    /// <summary>The object itself, or a <c>Memory</c> of the same array.</summary>
    private static object? Fitting(object shared, Type type)
        => type.IsInstanceOfType(shared) || (IsSpan(type) && shared.GetType() == type.GetGenericArguments()[0].MakeArrayType()) ? shared
            : IsMemory(type) && shared.GetType() is { IsArray: true } array && array.GetElementType() == type.GetGenericArguments()[0] ? Activator.CreateInstance(type, shared) : null;

    private static bool IsMemory(Type type) => type.IsGenericType && (type.GetGenericTypeDefinition() == typeof(Memory<>) || type.GetGenericTypeDefinition() == typeof(ReadOnlyMemory<>));

    /// <summary>A span is given as an array, since reflection cannot hand one over.</summary>
    public static bool IsSpan(Type type) => type.IsGenericType && (type.GetGenericTypeDefinition() == typeof(Span<>) || type.GetGenericTypeDefinition() == typeof(ReadOnlySpan<>));

    private static bool HasReference(Type type) => IsSpan(type) || (!type.IsValueType && type != typeof(string) && !type.IsPointer && !typeof(Delegate).IsAssignableFrom(type)) || IsMemory(type);

    private static List<Slot> SlotsOf(object?[] given, Type[] types)
    {
        var slots = new List<Slot>();
        var seen = new HashSet<object>(ReferenceEqualityComparer.Instance);
        for (int i = 0; i < given.Length; i++)
        {
            int number = i;
            if (types[i].IsByRef || !HasReference(types[i])) continue;
            slots.Add(new Slot(i.ToString(CultureInfo.InvariantCulture), types[i], null, i.ToString(CultureInfo.InvariantCulture), () => given[number], v => given[number] = v));
            Within(given[i], i.ToString(CultureInfo.InvariantCulture));
        }
        return slots;

        void Within(object? owner, string name)
        {
            if (owner is null || owner is string || owner is Delegate || owner.GetType().IsValueType || !seen.Add(owner)) return;
            if (owner is Array { Rank: 1 } array)
            {
                Type element = array.GetType().GetElementType()!;
                if (!HasReference(element)) return;
                for (int i = 0; i < Math.Min(array.Length, 4); i++)
                {
                    int number = i;
                    slots.Add(new Slot($"{name}[{i}]", element, owner, $"[{i}]", () => array.GetValue(number), v => array.SetValue(v, number)));
                    Within(array.GetValue(i), $"{name}[{i}]");
                }
                return;
            }
            // What .NET's own classes have inside is theirs.
            if (owner.GetType().Assembly == typeof(object).Assembly) return;
            foreach (FieldInfo field in FieldsOf(owner.GetType()))
            {
                if (!HasReference(field.FieldType)) continue;
                slots.Add(new Slot($"{name}.{field.DeclaringType!.Name}.{field.Name}", field.FieldType, owner, $"{field.DeclaringType.Name}.{field.Name}", () => field.GetValue(owner), v => field.SetValue(owner, v)));
                Within(field.GetValue(owner), $"{name}.{field.DeclaringType.Name}.{field.Name}");
            }
        }
    }

    private static bool Reaches(object from, object to)
        => ReferenceEquals(from, to) || SlotsOf([from], [from.GetType()]).Skip(1).Any(s => ReferenceEquals(s.Get(), to));

    private static IEnumerable<FieldInfo> FieldsOf(Type type)
    {
        for (Type? of = type; of is not null; of = of.BaseType)
            foreach (FieldInfo field in of.GetFields(BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.DeclaredOnly)) yield return field;
    }
}

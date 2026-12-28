// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using System.Reflection;

namespace Diesis.Proving.Agreement;

/// <summary>
/// What was in the objects and arrays that a method is given, in every field and also in those that no model speaks of. A model names each parameter that a method writes to, so afterwards all others must
/// be as they were.
/// </summary>
internal sealed class UnseenWrites
{
    private const int MostObjects = 2000;

    private const BindingFlags OwnFields = BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.DeclaredOnly;

    private readonly List<(string Place, Func<object?> Get, object? Was, bool CanBeReplaced)> _places = [];

    /// <param name="given">What the method is given.</param>
    /// <param name="written">The numbers of the parameters that the model says are written to.</param>
    /// <param name="replaced">
    /// The numbers of the parameters in which the method writes and leaves the same values. It can put a copy where an array was. The model gives nothing back for that, and says to each caller that it was written.
    /// </param>
    public UnseenWrites(object?[] given, IReadOnlyList<int> written, IReadOnlyCollection<int> replaced)
    {
        var seen = new HashSet<object>(ReferenceEqualityComparer.Instance);
        // What can be reached from one of these may change.
        foreach (int number in written) Look(given[number], "", seen, keeps: false, canBeReplaced: false);
        for (int i = 0; i < given.Length; i++)
            if (!written.Contains(i)) Look(given[i], i.ToString(CultureInfo.InvariantCulture), seen, keeps: true, replaced.Contains(i));
    }

    /// <summary>A place that has something else now, or null.</summary>
    public string? Find()
    {
        foreach ((string place, Func<object?> get, object? was, bool canBeReplaced) in _places)
        {
            object? now = get();
            if (!IsSame(was, now) && !(canBeReplaced && IsAnother(was, now))) return place;
        }
        return null;
    }

    /// <summary>Whether there is another object of the same class now. That it has the same content is asked where the parameters are compared.</summary>
    private static bool IsAnother(object? was, object? now) => was is not (null or ValueType) && now is not null && was.GetType() == now.GetType();

    /// <summary>Whether two values are the same, bit by bit, and the same objects. Nothing of the library runs for it: a struct can have an <c>Equals</c> of its own.</summary>
    private static bool IsSame(object? was, object? now)
    {
        if (was is not ValueType || now is not ValueType) return ReferenceEquals(was, now);
        if (was is double number) return now is double other && BitConverter.DoubleToInt64Bits(number) == BitConverter.DoubleToInt64Bits(other);
        if (was is float small) return now is float another && BitConverter.SingleToInt32Bits(small) == BitConverter.SingleToInt32Bits(another);
        Type type = was.GetType();
        if (type != now.GetType()) return false;
        if (type.IsPrimitive || type.IsEnum) return was.Equals(now);
        return type.GetFields(OwnFields).Where(static f => !f.FieldType.IsPointer && !f.FieldType.IsFunctionPointer).All(f => IsSame(f.GetValue(was), f.GetValue(now)));
    }

    private void Look(object? root, string name, HashSet<object> seen, bool keeps, bool canBeReplaced)
    {
        var open = new Queue<(object Owner, string Name)>();
        Meet(root, name);
        while (open.TryDequeue(out (object Owner, string Name) next))
        {
            if (next.Owner is Array array)
            {
                if (array.Rank != 1 || array.GetType().GetElementType() is { IsPointer: true }) continue;
                for (int i = 0; i < Math.Min(array.Length, 64); i++)
                {
                    int number = i;
                    Keep($"{next.Name}[{i}]", () => array.GetValue(number));
                }
                continue;
            }
            for (Type? type = next.Owner.GetType(); type is not null; type = type.BaseType)
            {
                foreach (FieldInfo field in type.GetFields(OwnFields))
                {
                    if (field.FieldType.IsPointer || field.FieldType.IsFunctionPointer || field.FieldType.IsByRefLike) continue;
                    object owner = next.Owner;
                    Keep($"{next.Name}.{field.Name}", () => field.GetValue(owner));
                }
            }
        }

        void Keep(string place, Func<object?> get)
        {
            object? there = get();
            if (keeps) _places.Add((place, get, there, canBeReplaced));
            Meet(there, place);
        }

        void Meet(object? there, string place)
        {
            // What .NET's own classes have inside is theirs, but for arrays. A list or a dictionary is compared by what the model says is in it.
            if (there is null or string or Delegate or Type || seen.Count >= MostObjects || (there is not Array && there.GetType() is { IsPrimitive: true } or { IsEnum: true })) return;
            if (there is not Array && there.GetType().Assembly == typeof(object).Assembly) return;
            if (there is ValueType)
            {
                foreach (FieldInfo field in there.GetType().GetFields(OwnFields).Where(static f => !f.FieldType.IsPrimitive && !f.FieldType.IsPointer && !f.FieldType.IsFunctionPointer)) Meet(field.GetValue(there), $"{place}.{field.Name}");
                return;
            }
            if (seen.Add(there)) open.Enqueue((there, place));
        }
    }
}

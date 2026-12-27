// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;

namespace Diesis.Samples.Ways.Own;

// Each class here has arrays or objects of its own: no two of its fields can have the same one, and no caller has any of them. `Write` puts a number into one and reads another, and its model asks for nothing.
// `Call` gives what a call of `Write` is handed, made in the way in which the class makes it.

/// <summary>Two arrays that the constructor makes, one of them in a method of its own.</summary>
public sealed class Made
{
    private readonly int[] _one;
    private readonly int[] _two = [1, 2, 3];

    public Made(int length)
    {
        _one = Filled(length, 5);
    }

    public static object[] Call() => [new Made(3), 7];

    public int Write(int value)
    {
        _one[0] = value;
        return _two[0];
    }

    private static int[] Filled(int length, int with)
    {
        var made = new int[length];
        for (int i = 0; i < made.Length; i++) made[i] = with;
        return made;
    }
}

/// <summary>Arrays that begin without an element and grow.</summary>
public sealed class Growing
{
    private int[] _one = [];
    private int[] _two = Array.Empty<int>();
    private int _count;

    public static object[] Call()
    {
        var made = new Growing();
        for (int i = 0; i < 5; i++) made.Add(i);
        return [made, 7];
    }

    public void Add(int value)
    {
        if (_count == _one.Length)
        {
            var larger = new int[(2 * _count) + 1];
            Array.Copy(_one, larger, _count);
            _one = larger;
            larger = new int[_one.Length];
            for (int i = 0; i < _count; i++) larger[i] = _two[i];
            _two = larger;
        }
        _one[_count] = value;
        _two[_count++] = -value;
    }

    public int Write(int value)
    {
        _one[1] = value;
        return _two[1];
    }
}

/// <summary>Its arrays go through methods, also through one that calls itself, and none of them keeps one.</summary>
public sealed class Handed
{
    private readonly int[] _one = new int[4];
    private readonly int[] _two = new int[4];

    public Handed()
    {
        Fill(_one, 0, 3);
        Fill(_two, 0, 4);
        int[] either = _one[1] > 2 ? _one : _two;
        either[2] = Sum(either) + either.Length;
        if (Same(_one, _two) || _one == null) throw new InvalidOperationException();
    }

    public static object[] Call() => [new Handed(), 7];

    public int Write(int value)
    {
        Put(_one, value);
        return _two[0];
    }

    private static void Put(int[] into, int value) => into[0] = value;

    private static void Fill(int[] into, int from, int value)
    {
        if (from == into.Length) return;
        into[from] = value;
        Fill(into, from + 1, value);
    }

    private static int Sum(int[] of)
    {
        int sum = 0;
        foreach (int one in of) sum += one;
        return sum;
    }

    private static bool Same(int[] one, int[] other) => ReferenceEquals(one, other) || one == other;
}

/// <summary>The caller has an array of its own.</summary>
public sealed class BesideOneOfTheCaller
{
    private readonly int[] _one = new int[2];

    public static object[] Call() => [new BesideOneOfTheCaller(), new[] { 5 }, 7];

    public int Write(int[] theirs, int value)
    {
        _one[0] = value;
        theirs[0] += 1;
        return theirs[0] + _one[0];
    }
}

/// <summary>What is in an object that this one made for itself.</summary>
public sealed class WithParts
{
    private readonly Cells _left = new(3);
    private readonly Cells _right = Cells.Of(4);
    private readonly int[] _one = new int[3];

    public static object[] Call()
    {
        var made = new WithParts();
        made._left.Put(1);
        return [made, new Cells(5), 7];
    }

    public int Write(Cells theirs, int value)
    {
        _left.Put(value);
        _one[0] = value + 1;
        return _right.First + theirs.First;
    }
}

/// <summary>An object with an array of its own.</summary>
public sealed class Cells
{
    private readonly int[] _cells;

    public Cells(int length)
    {
        _cells = new int[length];
        Put(9);
    }

    public int First => _cells[0];

    public static Cells Of(int length)
    {
        var made = new Cells(length);
        made.Put(length);
        return made;
    }

    public void Put(int value) => _cells[0] = value;
}

/// <summary>Arrays that are made in a loop, in a block that may fail, and on each of several ways.</summary>
public sealed class OnManyWays
{
    private int[] _one = new int[1];
    private int[] _two = new int[1];

    public static object[] Call()
    {
        var made = new OnManyWays();
        made.Renew(3);
        made.Renew(0);
        return [made, 7];
    }

    public void Renew(int times)
    {
        for (int i = 0; i < times; i++)
        {
            int[] next = i % 2 == 0 ? new int[i + 1] : [i, i];
            if (i == 1) _one = next;
            else _two = next;
        }
        try
        {
            _one = new int[3 / times];
        }
        catch (DivideByZeroException)
        {
            _two = new int[2];
        }
        finally
        {
            _one = new int[1];
        }
        switch (times)
        {
            case 0: _two[0] = 1; break;
            case 1: _two[0] = 2; break;
            default: _two = null!; _two = new int[4]; break;
        }
    }

    public int Write(int value)
    {
        _one[0] = value;
        return _two[0];
    }
}

/// <summary>Arrays in a generic class.</summary>
public sealed class OfAnyType<T>
{
    private T[] _one = new T[2];
    private T[] _two = new T[2];

    public void Add(T value)
    {
        _one[0] = value;
        _two[1] = value;
        T[] larger = new T[3];
        Array.Copy(_one, larger, 2);
        _one = larger;
        _two = [value, value];
    }

    public T Write(T value)
    {
        _one[0] = value;
        return _two[0];
    }
}

/// <summary>It has <see cref="OfAnyType{T}"/> for numbers.</summary>
public static class OfNumbers
{
    public static object[] Call()
    {
        var made = new OfAnyType<int>();
        made.Add(4);
        return [made, 7];
    }

    public static int Write(OfAnyType<int> all, int value) => all.Write(value);
}

/// <summary>Others can derive classes from this one, and it has a base class. Neither can name its fields.</summary>
public class NotSealed : Base
{
    private readonly int[] _one = new int[2];
    private readonly Cells _part = new(1);

    public static object[] Call() => [new NotSealed(), new Cells(1), 7];

    public int Write(Cells theirs, int value)
    {
        _one[0] = value;
        _part.Put(value);
        return theirs.First + Number;
    }

    /// <summary>A copy has the same array, but an object that is copied like this is not known to be the only one.</summary>
    public NotSealed Copy() => (NotSealed)MemberwiseClone();
}

/// <summary>It has nothing but a number.</summary>
public abstract class Base
{
    public int Number { get; set; }
}

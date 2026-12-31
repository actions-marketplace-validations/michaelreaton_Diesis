// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Reflection;

namespace Diesis.Samples.Ways.NotOwn;

// In each class here two places can have the same array or object, for a reason that is easy to overlook. `Call` gives what `Write` is handed when that is so, and `Write` then reads what it has just written. So the
// model of `Write` has to ask for different places, and what it says for this call is wrong.

/// <summary>One new array goes into two fields.</summary>
public sealed class InTwoFields
{
    private readonly int[] _one;
    private readonly int[] _two;

    public InTwoFields()
    {
        var made = new int[2];
        int[] again = made;
        _one = made;
        _two = again;
    }

    public static object[] Call() => [new InTwoFields(), 7];

    public int Write(int value) { _one[0] = value; return _two[0]; }
}

/// <summary>One new array goes into two objects.</summary>
public sealed class InTwoObjects
{
    private int[] _one = [];
    private int[] _two = [];

    public static object[] Call()
    {
        var made = new int[2];
        return [new InTwoObjects { _one = made }, new InTwoObjects { _two = made }, 7];
    }

    public static int Write(InTwoObjects one, InTwoObjects other, int value) { one._one[0] = value; return other._two[0]; }
}

/// <summary>An array goes into one field in one round of a loop, and into the other in the next.</summary>
public sealed class InALoop
{
    private readonly int[] _one = [];
    private readonly int[] _two = [];

    public InALoop(int times)
    {
        var made = new int[2];
        for (int i = 0; i < times; i++)
        {
            if (i % 2 == 0) _one = made;
            else _two = made;
        }
    }

    public static object[] Call() => [new InALoop(2), 7];

    public int Write(int value) { _one[0] = value; return _two[0]; }
}

/// <summary>What is in one field is copied to the other on one of two ways.</summary>
public sealed class FromTheOtherField
{
    private readonly int[] _one = new int[2];
    private readonly int[] _two;

    public FromTheOtherField(bool isNew) => _two = isNew ? new int[2] : _one;

    public static object[] Call() => [new FromTheOtherField(false), 7];

    public int Write(int value) { _one[0] = value; return _two[0]; }
}

/// <summary>After a failure the array is taken a second time.</summary>
public sealed class AfterAFailure
{
    private readonly int[] _one = [];
    private readonly int[] _two = [];

    public AfterAFailure(int by)
    {
        var made = new int[2];
        try
        {
            _one = made;
            made[0] = 1 / by;
        }
        catch (DivideByZeroException)
        {
            _two = made;
        }
    }

    public static object[] Call() => [new AfterAFailure(0), 7];

    public int Write(int value) { _one[0] = value; return _two[0]; }
}

/// <summary>The array is taken a second time when the block ends.</summary>
public sealed class AtTheEndOfABlock
{
    private readonly int[] _one = [];
    private readonly int[] _two = [];

    public AtTheEndOfABlock(int by)
    {
        int[] made = [];
        int[] also = new int[2];
        try
        {
            _one = also;
            if (by == 0) return;
            also = new int[by];
        }
        finally
        {
            made = also;
            _two = made;
        }
    }

    public static object[] Call() => [new AtTheEndOfABlock(0), 7];

    public int Write(int value) { _one[0] = value; return _two[0]; }
}

/// <summary>The end of a block changes which array a variable has, and what comes behind the block takes it.</summary>
public sealed class BehindTheEndOfABlock
{
    private readonly int[] _one = new int[2];
    private readonly int[] _two;

    public BehindTheEndOfABlock()
    {
        int[] made = new int[2];
        try
        {
            made[0] = 1;
        }
        finally
        {
            made = _one;
        }
        _two = made;
    }

    public static object[] Call() => [new BehindTheEndOfABlock(), 7];

    public int Write(int value) { _one[0] = value; return _two[0]; }
}

/// <summary>A condition behind <c>catch</c> takes the array and says no. The next block that catches has it.</summary>
public sealed class InAConditionThatSaysNo
{
    private readonly int[] _one;
    private readonly int[] _two;

    public InAConditionThatSaysNo(int divisor)
    {
        var made = new int[2];
        int[] next = new int[2];
        try
        {
            next = new int[2 / divisor];
        }
        catch (DivideByZeroException) when ((next = made).Length == 3)
        {
            next = new int[2];
        }
        catch (ArithmeticException)
        {
            divisor = 1;
        }
        _one = made;
        _two = next;
    }

    public static object[] Call() => [new InAConditionThatSaysNo(0), 7];

    public int Write(int value) { _one[0] = value; return _two[0]; }
}

/// <summary>.NET asks the condition of the outer <c>catch</c> before it runs the inner <c>finally</c>, which has the array then.</summary>
public sealed class InAConditionBeforeAFinally
{
    private readonly int[] _one;
    private readonly int[] _two = [];

    public InAConditionBeforeAFinally(int divisor)
    {
        var made = new int[2];
        int[] next = new int[2];
        try
        {
            try
            {
                next[0] = 1 / divisor;
            }
            finally
            {
                _two = next;
            }
        }
        catch (DivideByZeroException) when ((next = made).Length == 2)
        {
            next = new int[2];
        }
        _one = made;
    }

    public static object[] Call() => [new InAConditionBeforeAFinally(0), 7];

    public int Write(int value) { _one[0] = value; return _two[0]; }
}

/// <summary>The same when that condition says no.</summary>
public sealed class InAConditionThatSaysNoBeforeAFinally
{
    private readonly int[] _one;
    private readonly int[] _two = [];

    public InAConditionThatSaysNoBeforeAFinally(int divisor)
    {
        var made = new int[2];
        int[] next = new int[2];
        try
        {
            try
            {
                next[0] = 1 / divisor;
            }
            finally
            {
                _two = next;
            }
        }
        catch (DivideByZeroException) when ((next = made).Length == 3)
        {
            next = new int[2];
        }
        catch (ArithmeticException)
        {
            divisor = 1;
        }
        _one = made;
    }

    public static object[] Call() => [new InAConditionThatSaysNoBeforeAFinally(0), 7];

    public int Write(int value) { _one[0] = value; return _two[0]; }
}

/// <summary>The same when that condition fails.</summary>
public sealed class InAConditionThatFailsBeforeAFinally
{
    private readonly int[] _one;
    private readonly int[] _two = [];

    public InAConditionThatFailsBeforeAFinally(int divisor)
    {
        var made = new int[2];
        int[] next = new int[2];
        try
        {
            try
            {
                next[0] = 1 / divisor;
            }
            finally
            {
                _two = next;
            }
        }
        catch (DivideByZeroException) when ((next = made)[divisor + 2] == 0)
        {
            next = new int[2];
        }
        catch (ArithmeticException)
        {
            divisor = 1;
        }
        _one = made;
    }

    public static object[] Call() => [new InAConditionThatFailsBeforeAFinally(0), 7];

    public int Write(int value) { _one[0] = value; return _two[0]; }
}

/// <summary>Two conditions are asked, the second one hands on what the first one took, and only then the inner <c>finally</c> runs.</summary>
public sealed class InTwoConditionsBeforeAFinally
{
    private readonly int[] _one;
    private readonly int[] _two = [];

    public InTwoConditionsBeforeAFinally(int divisor)
    {
        var made = new int[2];
        int[] first = new int[2], second = new int[2];
        try
        {
            try
            {
                try
                {
                    first[0] = 1 / divisor;
                }
                finally
                {
                    _two = second;
                }
            }
            catch (DivideByZeroException) when ((first = made).Length == 3)
            {
                first = new int[2];
            }
        }
        catch (ArithmeticException) when ((second = first).Length == 2)
        {
            second = new int[2];
        }
        _one = made;
    }

    public static object[] Call() => [new InTwoConditionsBeforeAFinally(0), 7];

    public int Write(int value) { _one[0] = value; return _two[0]; }
}

/// <summary>A condition that says no takes the array, a <c>finally</c> gives it away, and the exception leaves the method.</summary>
public sealed class InAConditionThatLetsTheExceptionGo
{
    private readonly int[] _one = new int[2];

    public static object[] Call()
    {
        var made = new InAConditionThatLetsTheExceptionGo();
        var box = new Box();
        try { made.Give(0, box); }
        catch (DivideByZeroException) { }
        return [made, box.Content, 7];
    }

    public void Give(int divisor, Box box)
    {
        int[] next = new int[2];
        try
        {
            try
            {
                next[0] = 1 / divisor;
            }
            finally
            {
                box.Content = next;
            }
        }
        catch (DivideByZeroException) when ((next = _one).Length == 3)
        {
        }
    }

    public int Write(int[] theirs, int value) { _one[0] = value; return theirs[0]; }
}

/// <summary>A condition behind <c>catch</c> takes the array and fails, which counts as no.</summary>
public sealed class InAConditionThatFails
{
    private readonly int[] _one;
    private readonly int[] _two;

    public InAConditionThatFails(int divisor)
    {
        var made = new int[2];
        int[] next = new int[2];
        try
        {
            next = new int[2 / divisor];
        }
        catch (DivideByZeroException) when ((next = made)[divisor + 2] == 0)
        {
            next = new int[2];
        }
        catch (ArithmeticException)
        {
            divisor = 1;
        }
        _one = made;
        _two = next;
    }

    public static object[] Call() => [new InAConditionThatFails(0), 7];

    public int Write(int value) { _one[0] = value; return _two[0]; }
}

/// <summary>A condition behind <c>catch</c> takes the array.</summary>
public sealed class InAConditionOfACatch
{
    private readonly int[] _one = [];
    private readonly int[] _two = [];

    public InAConditionOfACatch(int by)
    {
        int[] made = new int[2], next = new int[2];
        try
        {
            _one = made;
            next[0] = 1 / by;
        }
        catch (DivideByZeroException) when ((next = made).Length == 2)
        {
            _two = next;
        }
    }

    public static object[] Call() => [new InAConditionOfACatch(0), 7];

    public int Write(int value) { _one[0] = value; return _two[0]; }
}

/// <summary>A method gives the array back.</summary>
public sealed class Returned
{
    private readonly int[] _one = new int[2];

    public static object[] Call()
    {
        var made = new Returned();
        return [made, made.All(), 7];
    }

    public int[] All() => _one;

    public int Write(int[] theirs, int value) { _one[0] = value; return theirs[0]; }
}

/// <summary>A property gives the array.</summary>
public sealed class InAProperty
{
    private readonly int[] _one = new int[2];

    public int[] All => _one;

    public static object[] Call()
    {
        var made = new InAProperty();
        return [made, made.All, 7];
    }

    public int Write(int[] theirs, int value) { _one[0] = value; return theirs[0]; }
}

/// <summary>Something with numbers.</summary>
public interface INumbers
{
    IReadOnlyList<int> All { get; }
}

/// <summary>An interface gives the array, and there it is a list that nobody writes to.</summary>
public sealed class ThroughAnInterface : INumbers
{
    private readonly int[] _one = new int[2];

    IReadOnlyList<int> INumbers.All => _one;

    public static object[] Call()
    {
        var made = new ThroughAnInterface();
        return [made, (int[])((INumbers)made).All, 7];
    }

    public int Write(int[] theirs, int value) { _one[0] = value; return theirs[0]; }
}

/// <summary>A lambda gives the array.</summary>
public sealed class ThroughALambda
{
    private readonly int[] _one = new int[2];

    public static object[] Call()
    {
        var made = new ThroughALambda();
        return [made, made.Giver()(), 7];
    }

    public Func<int[]> Giver() => () => _one;

    public int Write(int[] theirs, int value) { _one[0] = value; return theirs[0]; }
}

/// <summary>A lambda has a local variable with the array.</summary>
public sealed class CapturedByALambda
{
    private readonly int[] _one;

    public CapturedByALambda(List<Func<int[]>> givers)
    {
        var made = new int[2];
        givers.Add(() => made);
        _one = made;
    }

    public static object[] Call()
    {
        var givers = new List<Func<int[]>>();
        var made = new CapturedByALambda(givers);
        return [made, givers[0](), 7];
    }

    public int Write(int[] theirs, int value) { _one[0] = value; return theirs[0]; }
}

/// <summary>The array comes out of an iterator.</summary>
public sealed class ThroughAnIterator
{
    private readonly int[] _one = new int[2];

    public static object[] Call()
    {
        var made = new ThroughAnIterator();
        foreach (int[] row in made.Rows()) return [made, row, 7];
        return [];
    }

    public IEnumerable<int[]> Rows() { yield return _one; }

    public int Write(int[] theirs, int value) { _one[0] = value; return theirs[0]; }
}

/// <summary>Another object gets the array.</summary>
public sealed class InAnotherObject
{
    private readonly int[] _one = new int[2];

    public static object[] Call()
    {
        var made = new InAnotherObject();
        var box = new Box();
        made.PutInto(box);
        return [made, box, 7];
    }

    public void PutInto(Box box) => box.Content = _one;

    public int Write(Box box, int value) { _one[0] = value; return box.Content[0]; }
}

/// <summary>Something with an array that everybody can put there.</summary>
public sealed class Box
{
    public int[] Content { get; set; } = [];
}

/// <summary>An array of arrays gets the array.</summary>
public sealed class InAnArray
{
    private readonly int[] _one = new int[2];

    public static object[] Call()
    {
        var made = new InAnArray();
        var rows = new int[1][];
        made.PutInto(rows);
        return [made, rows[0], 7];
    }

    public void PutInto(int[][] rows) => rows[0] = _one;

    public int Write(int[] theirs, int value) { _one[0] = value; return theirs[0]; }
}

/// <summary>A static field gets the array.</summary>
public sealed class InAStaticField
{
    private static int[] s_last = [];
    private readonly int[] _one = new int[2];

    public InAStaticField() => s_last = _one;

    public static object[] Call()
    {
        var made = new InAStaticField();
        return [made, s_last, 7];
    }

    public int Write(int[] theirs, int value) { _one[0] = value; return theirs[0]; }
}

/// <summary>A struct gets the array.</summary>
public sealed class InAStruct
{
    private readonly int[] _one = new int[2];

    public static object[] Call()
    {
        var made = new InAStruct();
        return [made, made.Pair().Row, 7];
    }

    public (int Length, int[] Row) Pair() => (_one.Length, _one);

    public int Write(int[] theirs, int value) { _one[0] = value; return theirs[0]; }
}

/// <summary><c>Memory</c> gets the array, and gives it back.</summary>
public sealed class InMemory
{
    private readonly int[] _one = new int[2];

    public static object[] Call()
    {
        var made = new InMemory();
        return [made, System.Runtime.InteropServices.MemoryMarshal.TryGetArray(made.All(), out ArraySegment<int> all) ? all.Array! : [], 7];
    }

    public ReadOnlyMemory<int> All() => _one;

    public int Write(int[] theirs, int value) { _one[0] = value; return theirs[0]; }
}

/// <summary>A list of .NET gets the array.</summary>
public sealed class InAList
{
    private readonly int[] _one = new int[2];

    public static object[] Call()
    {
        var made = new InAList();
        var rows = new List<int[]>();
        made.PutInto(rows);
        return [made, rows[0], 7];
    }

    public void PutInto(List<int[]> rows) => rows.Add(_one);

    public int Write(int[] theirs, int value) { _one[0] = value; return theirs[0]; }
}

/// <summary>A method that is handed the array keeps it, two calls away.</summary>
public sealed class KeptByAMethod
{
    private readonly int[] _one = new int[2];

    public static object[] Call()
    {
        var made = new KeptByAMethod();
        var box = new Box();
        made.PutInto(box);
        return [made, box.Content, 7];
    }

    public void PutInto(Box box) => Pass(box, _one);

    public int Write(int[] theirs, int value) { _one[0] = value; return theirs[0]; }

    private static void Pass(Box box, int[] row) => Keep(row, box);

    private static void Keep(int[] row, Box box) => box.Content = row;
}

/// <summary>A method that is handed the array gives a reference to its variable on, and the array is taken out there.</summary>
public sealed class TakenOutOfAVariable
{
    private readonly int[] _one = new int[2];

    public static object[] Call()
    {
        var made = new TakenOutOfAVariable();
        var box = new Box();
        made.PutInto(box);
        return [made, box.Content, 7];
    }

    public void PutInto(Box box) => Pass(box, _one);

    public int Write(int[] theirs, int value) { _one[0] = value; return theirs[0]; }

    private static void Pass(Box box, int[] row) => Take(ref row, box);

    private static void Take(ref int[] row, Box box) => box.Content = row;
}

/// <summary>The same with a reference that only reads, of which the array comes back.</summary>
public sealed class ReadOutOfAVariable
{
    private readonly int[] _one = new int[2];
    private readonly int[] _two;

    public ReadOutOfAVariable() => _two = Longer(_one);

    public static object[] Call() => [new ReadOutOfAVariable(), 7];

    public int Write(int value) { _one[0] = value; return _two[0]; }

    private static int[] Longer(int[] one)
    {
        ref readonly int[] place = ref Itself(in one);
        return place.Length > 1 ? place : [];
    }

    private static ref readonly int[] Itself(in int[] row) => ref row;
}

/// <summary>Generic code calls a method of an object of its own through the place of its variable, and the object gives itself away there.</summary>
public sealed class CalledThroughAVariable
{
    private readonly Leaving _one = new();

    public static object[] Call()
    {
        var made = new CalledThroughAVariable();
        var all = new Leaving[1];
        made.PutInto(all);
        return [made, all[0], 7];
    }

    public void PutInto(Leaving[] all) => Pass(_one, all);

    public int Write(Leaving theirs, int value) { _one.Number = value; return theirs.Number; }

    private static void Pass<T>(T one, Leaving[] all) where T : ILeaves => one.PutInto(all);
}

public interface ILeaves
{
    void PutInto(Leaving[] all);
}

public sealed class Leaving : ILeaves
{
    public int Number { get; set; }

    public void PutInto(Leaving[] all) => all[0] = this;
}

/// <summary>A method gives back what it is handed.</summary>
public sealed class ReturnedByAMethod
{
    private readonly int[] _one = new int[2];
    private readonly int[] _two;

    public ReturnedByAMethod() => _two = Longer(_one, []);

    public static object[] Call() => [new ReturnedByAMethod(), 7];

    public int Write(int value) { _one[0] = value; return _two[0]; }

    private static int[] Longer(int[] one, int[] other) => one.Length > other.Length ? one : other;
}

/// <summary>The method that makes the array keeps it as well.</summary>
public sealed class KeptByItsMaker
{
    private int[] _one = [];
    private int[] _two = [];

    public static object[] Call()
    {
        var made = new KeptByItsMaker();
        made._two = made.New();
        return [made, 7];
    }

    public int Write(int value) { _one[0] = value; return _two[0]; }

    private int[] New()
    {
        var made = new int[2];
        _one = made;
        return made;
    }
}

/// <summary>A method that is handed the array of a field writes to it and reads the field.</summary>
public sealed class HandedToItsOwnMethod
{
    private readonly int[] _one = new int[2];

    public static object[] Call()
    {
        var made = new HandedToItsOwnMethod();
        return [made, ByName.In(made, nameof(_one)), 7];
    }

    public int Both(int value) => Step(_one, value);

    public int Write(int[] row, int value) { _one[0] = value; return row[0]; }

    private int Step(int[] row, int value) => Write(row, value);
}

/// <summary>A virtual method gets the array, and that of a derived class keeps it.</summary>
public sealed class HandedToAVirtualMethod
{
    private readonly int[] _one = new int[2];

    public static object[] Call()
    {
        var made = new HandedToAVirtualMethod();
        var keeping = new Keeping();
        made.Show(keeping);
        return [made, keeping.Seen, 7];
    }

    public void Show(Seeing to) => to.See(_one);

    public int Write(int[] theirs, int value) { _one[0] = value; return theirs[0]; }
}

/// <summary>It does nothing with an array.</summary>
public class Seeing
{
    public virtual void See(int[] row)
    {
    }
}

/// <summary>It keeps the last array that it was shown.</summary>
public sealed class Keeping : Seeing
{
    public int[] Seen { get; private set; } = [];

    public override void See(int[] row) => Seen = row;
}

/// <summary>A method of an interface gets the array.</summary>
public sealed class HandedToAnInterface
{
    private readonly int[] _one = new int[2];

    public static object[] Call()
    {
        var made = new HandedToAnInterface();
        var keeper = new Keeper();
        made.Show(keeper);
        return [made, keeper.Seen, 7];
    }

    internal void Show(ISees to) => to.See(_one);

    public int Write(int[] theirs, int value) { _one[0] = value; return theirs[0]; }
}

/// <summary>Something that can be shown an array. If a class does not say otherwise, nothing happens.</summary>
internal interface ISees
{
    void See(int[] row)
    {
    }
}

/// <summary>It keeps what it is shown.</summary>
internal sealed class Keeper : ISees
{
    public int[] Seen { get; private set; } = [];

    public void See(int[] row) => Seen = row;
}

/// <summary>A delegate gets the array.</summary>
public sealed class ADelegateGetsIt
{
    private readonly int[] _one = new int[2];

    public static object[] Call()
    {
        var made = new ADelegateGetsIt();
        int[] seen = [];
        made.Show(row => seen = row);
        return [made, seen, 7];
    }

    public void Show(Action<int[]> to) => to(_one);

    public int Write(int[] theirs, int value) { _one[0] = value; return theirs[0]; }
}

/// <summary>A reference to the field goes to a method, which puts another array there.</summary>
public sealed class ByReference
{
    private int[] _one = new int[2];

    public static object[] Call()
    {
        var made = new ByReference();
        int[] theirs = [1, 2];
        made.Exchange(theirs);
        return [made, theirs, 7];
    }

    public void Exchange(int[] theirs) => Set(out _one, theirs);

    public int Write(int[] theirs, int value) { _one[0] = value; return theirs[0]; }

    private static void Set(out int[] place, int[] row) => place = row;
}

/// <summary><c>Array.Resize</c> gets a reference to one field, and leaves the array there when it is long enough. The other field got it from the first one.</summary>
public sealed class Resized
{
    private int[] _one = new int[2];
    private int[] _two = new int[2];

    public static object[] Call()
    {
        var made = new Resized();
        made.Shorten();
        return [made, 7];
    }

    public void Shorten()
    {
        ref int[] place = ref _two;
        place = _one;
        Array.Resize(ref _two, 2);
    }

    public int Write(int value) { _one[0] = value; return _two[0]; }
}

/// <summary>A local variable gets the array by a reference to it, and is read twice.</summary>
public sealed class InAReferredVariable
{
    private readonly int[] _one;
    private readonly int[] _two;

    public InAReferredVariable()
    {
        Make(out int[] made);
        _one = made;
        _two = made;
    }

    public static object[] Call() => [new InAReferredVariable(), 7];

    public int Write(int value) { _one[0] = value; return _two[0]; }

    private static void Make(out int[] made) => made = new int[2];
}

/// <summary>A copy takes the array of the object that it copies.</summary>
public sealed class CopiedFromAnother
{
    private readonly CopiedCells _left = new();
    private readonly CopiedCells _right;

    public CopiedFromAnother() => _right = new CopiedCells(_left);

    public static object[] Call() => [new CopiedFromAnother(), 7];

    public int Write(int value) { _left.Put(value); return _right.First; }
}

/// <summary>An object with an array that it gives to its copies.</summary>
public sealed class CopiedCells
{
    private readonly int[] _cells;

    public CopiedCells() => _cells = new int[1];

    public CopiedCells(CopiedCells other) => _cells = other._cells;

    public int First => _cells[0];

    public void Put(int value) => _cells[0] = value;
}

/// <summary>.NET copies an object with all that is in its fields.</summary>
public sealed class CopiedAsItIs
{
    private readonly CellsWithClone _left = new();
    private readonly CellsWithClone _right;

    public CopiedAsItIs() => _right = _left.Copy();

    public static object[] Call() => [new CopiedAsItIs(), 7];

    public int Write(int value) { _left.Put(value); return _right.First; }
}

/// <summary>An object with an array, and a copy that has the same one.</summary>
public sealed class CellsWithClone
{
    private readonly int[] _cells = new int[1];

    public int First => _cells[0];

    public void Put(int value) => _cells[0] = value;

    public CellsWithClone Copy() => (CellsWithClone)MemberwiseClone();
}

/// <summary>A record copies itself with <c>with</c>.</summary>
public sealed class CopiedByWith
{
    private readonly RecordOfCells _left = new(1);
    private readonly RecordOfCells _right;

    public CopiedByWith() => _right = _left with { Number = 2 };

    public static object[] Call() => [new CopiedByWith(), 7];

    public int Write(int value) { _left.Put(value); return _right.First; }
}

/// <summary>A record with an array that is no part of its value for C#, but of its copies.</summary>
public sealed record RecordOfCells(int Number)
{
    private readonly int[] _cells = new int[1];

    public int First => _cells[0];

    public void Put(int value) => _cells[0] = value;
}

/// <summary>A copy of a struct has the same array.</summary>
public struct InACopiedStruct
{
    private readonly int[] _one;

    public InACopiedStruct(int length) => _one = new int[length];

    public static object[] Call()
    {
        var made = new InACopiedStruct(2);
        return [made, made, 7];
    }

    public static int Write(InACopiedStruct one, InACopiedStruct other, int value) { one._one[0] = value; return other._one[0]; }
}

/// <summary>The field is there for all, also for code that is not here.</summary>
internal sealed class NotPrivate
{
    private readonly int[] _two = new int[2];

    public int[] One = new int[2];

    public static object[] Call()
    {
        int[] theirs = [1, 2];
        var made = new NotPrivate();
        // As code of another assembly does.
        typeof(NotPrivate).GetField(nameof(One))!.SetValue(made, theirs);
        return [made, theirs, 7];
    }

    public int Write(int[] theirs, int value) { One[0] = value + _two[0]; return theirs[0]; }
}

/// <summary>A type in this one can name the field.</summary>
public sealed class ReachedFromWithin
{
    private int[] _one = new int[2];

    public static object[] Call()
    {
        var made = new ReachedFromWithin();
        int[] theirs = [1, 2];
        Within.Put(made, theirs);
        return [made, theirs, 7];
    }

    public int Write(int[] theirs, int value) { _one[0] = value; return theirs[0]; }

    private static class Within
    {
        public static void Put(ReachedFromWithin into, int[] row) => into._one = row;
    }
}

/// <summary>A class that is derived from the one with the array copies it.</summary>
public sealed class CopiedByADerivedClass
{
    private readonly DerivedCells _left = new();
    private readonly DerivedCells _right;

    public CopiedByADerivedClass() => _right = _left.Copy();

    public static object[] Call() => [new CopiedByADerivedClass(), 7];

    public int Write(int value) { _left.Put(value); return _right.First; }
}

/// <summary>An object with an array. Others can derive classes from this one.</summary>
public class OpenCells
{
    private readonly int[] _cells = new int[1];

    public int First => _cells[0];

    public void Put(int value) => _cells[0] = value;
}

/// <summary>It has the array of its base class, and a copy that has the same one.</summary>
public sealed class DerivedCells : OpenCells
{
    public DerivedCells Copy() => (DerivedCells)MemberwiseClone();
}

/// <summary>The base class of the one with the array copies it.</summary>
public sealed class CopiedByItsBaseClass
{
    private readonly CellsWithABase _left = new();
    private readonly CellsWithABase _right;

    public CopiedByItsBaseClass() => _right = (CellsWithABase)_left.Copy();

    public static object[] Call() => [new CopiedByItsBaseClass(), 7];

    public int Write(int value) { _left.Put(value); return _right.First; }
}

/// <summary>It copies what is derived from it.</summary>
public abstract class Copying
{
    public Copying Copy() => (Copying)MemberwiseClone();
}

/// <summary>An object with an array and a base class.</summary>
public sealed class CellsWithABase : Copying
{
    private readonly int[] _cells = new int[1];

    public int First => _cells[0];

    public void Put(int value) => _cells[0] = value;
}

/// <summary>Two fields are one place.</summary>
[System.Runtime.InteropServices.StructLayout(System.Runtime.InteropServices.LayoutKind.Explicit)]
public sealed class AtOnePlace
{
    [System.Runtime.InteropServices.FieldOffset(0)]
    private readonly int[] _one = new int[2];

    [System.Runtime.InteropServices.FieldOffset(0)]
    private readonly int[] _two = new int[2];

    public static object[] Call() => [new AtOnePlace(), 7];

    public int Write(int value) { _one[0] = value; return _two[0]; }
}

/// <summary>The object in the field has itself put into a list.</summary>
public sealed class GivesItselfAway
{
    private readonly Listed _one = new();

    public static object[] Call()
    {
        var made = new GivesItselfAway();
        return [made, Listed.All[^1], 7];
    }

    public int Write(Listed theirs, int value) { _one.Value = value; return theirs.Value; }
}

/// <summary>Everybody can have each of these.</summary>
public sealed class Listed
{
    public Listed() => All.Add(this);

    public static List<Listed> All { get; } = [];

    public int Value { get; set; }
}

/// <summary>The object in the field gives itself away when it is asked something.</summary>
public sealed class GivesItselfAwayLater
{
    private readonly Chained _one = new();

    public static object[] Call()
    {
        var made = new GivesItselfAwayLater();
        return [made, made.Set(3), 7];
    }

    public Chained Set(int value) => _one.With(value);

    public int Write(Chained theirs, int value) { _one.Value = value; return theirs.Value; }
}

/// <summary>Its method gives the object back, to go on with it.</summary>
public sealed class Chained
{
    public int Value { get; set; }

    public Chained With(int value)
    {
        Value = value;
        return this;
    }
}

/// <summary>When nobody has the object any more, .NET still hands it to its finalizer, and that one keeps it. The object around it can come back in the same way.</summary>
public sealed class KeptByAFinalizer
{
    private readonly Lasting _one = new();

    public static object[] Call()
    {
        var made = new KeptByAFinalizer();
        // .NET does this at a time of its own choice.
        typeof(Lasting).GetMethod("Finalize", BindingFlags.Instance | BindingFlags.NonPublic)!.Invoke(ByName.In(made, nameof(_one)), null);
        return [made, Lasting.Last!, 7];
    }

    public int Write(Lasting theirs, int value) { _one.Value = value; return theirs.Value; }
}

/// <summary>What is in a private field, for a call that only code of the class itself can make.</summary>
internal static class ByName
{
    public static object In(object of, string field) => of.GetType().GetField(field, BindingFlags.Instance | BindingFlags.NonPublic)!.GetValue(of)!;
}

/// <summary>It has a finalizer.</summary>
public sealed class Lasting
{
    ~Lasting() => Last = this;

    public static Lasting? Last { get; private set; }

    public int Value { get; set; }
}

/// <summary>The same field of two objects, which may be one.</summary>
public sealed class OneObjectTwice
{
    private readonly int[] _one = new int[2];

    public static object[] Call()
    {
        var made = new OneObjectTwice();
        return [made, made, 7];
    }

    public static int Write(OneObjectTwice one, OneObjectTwice other, int value) { one._one[0] = value; return other._one[0]; }
}

/// <summary>The caller has the object in the field, and with it the array in that.</summary>
public sealed class WithAPartOfTheCaller
{
    private readonly Cell _part;

    public WithAPartOfTheCaller(Cell part) => _part = part;

    public static object[] Call()
    {
        var part = new Cell();
        return [new WithAPartOfTheCaller(part), part, 7];
    }

    public int Write(Cell theirs, int value) { _part.Put(value); return theirs.First; }
}

/// <summary>An object with an array of its own.</summary>
public sealed class Cell
{
    private readonly int[] _cells = new int[1];

    public int First => _cells[0];

    public void Put(int value) => _cells[0] = value;
}

/// <summary>A generic class gives its array back.</summary>
public sealed class OfAnyTypeReturned<T>
{
    private readonly T[] _one = new T[2];

    public T[] All() => _one;

    public T Write(T[] theirs, T value) { _one[0] = value; return theirs[0]; }
}

/// <summary>It has <see cref="OfAnyTypeReturned{T}"/> for numbers.</summary>
public static class OfNumbersReturned
{
    public static object[] Call()
    {
        var made = new OfAnyTypeReturned<int>();
        return [made, made.All(), 7];
    }

    public static int Write(OfAnyTypeReturned<int> all, int[] theirs, int value) => all.Write(theirs, value);
}

/// <summary>Another object has the array before the field gets it.</summary>
public sealed class GivenAwayBefore
{
    private readonly int[] _one;

    public GivenAwayBefore(Box box)
    {
        var made = new int[2];
        box.Content = made;
        _one = made;
    }

    public static object[] Call()
    {
        var box = new Box();
        return [new GivenAwayBefore(box), box, 7];
    }

    public int Write(Box box, int value) { _one[0] = value; return box.Content[0]; }
}

/// <summary>A method gets a reference to an element of the array, and the array as well.</summary>
public sealed class ReferenceToAnElement
{
    private readonly int[] _one = new int[2];

    public static object[] Call() => [new ReferenceToAnElement(), 7];

    public int Write(int value) => Step(ref _one[0], value);

    private int Step(ref int place, int value) { _one[0] = value; return place; }
}

/// <summary>What a type has to have that is asked for something without an object. The methods here do no harm, and those of a type can do any.</summary>
public interface IRowTaker
{
    static virtual void Take(int[] row) { }

    static virtual int[] Make() => new int[2];

    static virtual void Take(Cell part) { }
}

/// <summary>Its methods keep what they are given, and give the same array each time.</summary>
public sealed class RowKeeper : IRowTaker
{
    private static readonly int[] Shared = new int[2];

    public static int[] Row { get; private set; } = [];

    public static Cell? Part { get; private set; }

    public static void Take(int[] row) => Row = row;

    public static int[] Make() => Shared;

    public static void Take(Cell part) => Part = part;
}

/// <summary>A static method of an interface is called for a type parameter. The one of the type that stands for it keeps the array.</summary>
public sealed class ThroughATypeParameter
{
    private readonly int[] _one = new int[2];

    public static object[] Call()
    {
        var made = new ThroughATypeParameter();
        made.Show<RowKeeper>();
        return [made, RowKeeper.Row, 7];
    }

    public void Show<T>() where T : IRowTaker => T.Take(_one);

    public int Write(int[] theirs, int value) { _one[0] = value; return theirs[0]; }
}

/// <summary>The same with an object of its own.</summary>
public sealed class ThroughATypeParameterWithAnObject
{
    private readonly Cell _part = new();

    public static object[] Call()
    {
        var made = new ThroughATypeParameterWithAnObject();
        made.Show<RowKeeper>();
        return [made, RowKeeper.Part!, 7];
    }

    public void Show<T>() where T : IRowTaker => T.Take(_part);

    public int Write(Cell theirs, int value) { _part.Put(value); return theirs.First; }
}

/// <summary>The method of the interface makes a new array each time, and that of the type gives one array twice.</summary>
public sealed class FromATypeParameter
{
    private readonly int[] _one = Made<RowKeeper>();
    private readonly int[] _two = Made<RowKeeper>();

    private static int[] Made<T>() where T : IRowTaker => T.Make();

    public static object[] Call() => [new FromATypeParameter(), 7];

    public int Write(int value) { _one[0] = value; return _two[0]; }
}

/// <summary>The attribute lets a serializer reach private fields, and what it reads can say that both have one object.</summary>
public sealed class FilledByASerializer
{
    [System.Text.Json.Serialization.JsonInclude]
    private Cell _left = new();

    [System.Text.Json.Serialization.JsonInclude]
    private Cell _right = new();

    public static object[] Call()
    {
        var options = new System.Text.Json.JsonSerializerOptions { ReferenceHandler = System.Text.Json.Serialization.ReferenceHandler.Preserve };
        return [System.Text.Json.JsonSerializer.Deserialize<FilledByASerializer>("""{"$id":"1","_left":{"$id":"2"},"_right":{"$ref":"2"}}""", options)!, 7];
    }

    public void Renew() => (_left, _right) = (new Cell(), new Cell());

    public int Write(int value) { _left.Put(value); return _right.First; }
}

/// <summary>The mark on the class lets a serializer reach all of its fields.</summary>
[Serializable]
public sealed class FilledByASerializerOfFields
{
    private int[] _one = new int[2];
    private int[] _two = new int[2];

    public static object[] Call()
    {
        const string Text = """
            <FilledByASerializerOfFields z:Id="1" xmlns="http://schemas.datacontract.org/2004/07/Diesis.Samples.Ways.NotOwn" xmlns:i="http://www.w3.org/2001/XMLSchema-instance" xmlns:z="http://schemas.microsoft.com/2003/10/Serialization/">
              <_one z:Id="2" z:Size="2" xmlns:a="http://schemas.microsoft.com/2003/10/Serialization/Arrays"><a:int>0</a:int><a:int>0</a:int></_one>
              <_two z:Ref="2" i:nil="true" />
            </FilledByASerializerOfFields>
            """;
        var serializer = new System.Runtime.Serialization.DataContractSerializer(typeof(FilledByASerializerOfFields), new System.Runtime.Serialization.DataContractSerializerSettings { PreserveObjectReferences = true });
        using var text = new System.IO.MemoryStream(System.Text.Encoding.UTF8.GetBytes(Text));
        return [serializer.ReadObject(text)!, 7];
    }

    public void Renew() => (_one, _two) = (new int[2], new int[2]);

    public int Write(int value) { _one[0] = value; return _two[0]; }
}

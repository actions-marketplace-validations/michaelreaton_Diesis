// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;

namespace Diesis.Largo;

public enum Verdict
{
    Accepted,
    Rejected,
    Declined,
}

/// <summary>Gives the declarations of a file to a <see cref="Machine"/>, one after the other. Nothing is proved about this class. It says "accepted" only with an <see cref="Acceptance"/> for all declarations of the file, and that comes from the machine.</summary>
/// <param name="folder">Where <c>prelude.trees</c> is: what comes before every file, and the values that some checks compare with. It is checked like any other data.</param>
public sealed class Checker(string folder)
{
    /// <summary>A file that needs more facts in all is declined, and so is one that has more values.</summary>
    public long MostFacts { get; init; } = long.MaxValue;

    public int MostDeclarations { get; init; } = int.MaxValue;

    /// <summary>How many declarations the file has. The basic ones that come before every file are not counted.</summary>
    public int Declarations { get; private set; }

    /// <summary>How many declarations the check has accepted, with the basic ones. An accepted <c>sorryAx</c> is counted here, but the machine does not store it.</summary>
    public int Accepted { get; private set; }

    /// <summary>How many facts the machine has made. If it has refused a step, those for the last declaration are missing, because it is not asked anything after that.</summary>
    public long Facts { get; private set; }

    public string Reason { get; private set; } = "";

    /// <summary>Is there only for an accepted file.</summary>
    public Acceptance? Acceptance { get; private set; }

    /// <summary>Checks one file. Every file gets a machine and counts of its own.</summary>
    public Verdict Check(string path, bool holdsTrees = false)
    {
        (Declarations, Accepted, Facts, Reason, Acceptance) = (0, 0, 0, "", null);
        Verdict refusal = Verdict.Declined;
        try
        {
            Acceptance = CheckAll(path, holdsTrees);
            if (Declarations == 0) Reason = "The file has no declaration.";
        }
        catch (RejectedException error)
        {
            (refusal, Reason) = (Verdict.Rejected, error.Message);
        }
        catch (Exception error) when (error is DeclinedException or NoRuleException or InvalidOperationException or OutOfMemoryException or ArgumentException or OverflowException)
        {
            Reason = error.Message;
        }
        // The one place that says "accepted".
        return Acceptance?.Declarations == Declarations ? Verdict.Accepted : refusal;
    }

    /// <summary>What the machine says about the declarations of the file. Every other answer is an exception.</summary>
    private Acceptance CheckAll(string path, bool holdsTrees)
    {
        Machine machine = Machine.Checked();
        var trees = new Trees(machine) { MostValues = MostFacts };
        var search = new Interpreter(machine) { MostFacts = MostFacts };
        var order = new DeclarationOrder(trees);
        (int? pins, List<int> declarations) = TreeFile.Read(trees, holdsTrees ? path : Path.Combine(folder, "prelude.trees"));
        // These, as they were read, are what the answer is about. The order is only for the check.
        int[] file = holdsTrees ? [.. declarations] : [.. ExportFile.Read(trees, path)];
        Declarations = file.Length;
        if (!holdsTrees) declarations = order.Prepare(declarations, file);
        // The first function reads the pins, and it gives them back as they are.
        int read = Evaluate(Locals(machine, pins ?? trees.List([])), 1);
        Count(machine);
        machine.UsePins(read);
        Forget(search);
        for (int i = 0; i < declarations.Count; i++)
        {
            if (Accepted >= MostDeclarations) throw new DeclinedException("stopped after as many declarations as asked for");
            int fact;
            try
            {
                fact = Evaluate(Locals(machine, machine.Pins(), machine.Environment(), declarations[i]), 0);
            }
            catch (NoRuleException stop)
            {
                // The one function of con-leche without a program. It asks whether a term with an unknown constant has a text in it.
                Count(machine);
                throw Refused($"an unknown constant in declaration {i + 1} of {declarations.Count}, with the basic ones", order.IsUnknownDeclined(stop.Locals));
            }
            Count(machine);
            int answer = machine.Fact(fact).Value;
            if (trees.Tag(answer) != 1)
            {
                throw Refused($"declaration {i + 1} of {declarations.Count}, with the basic ones", trees.Tag(trees.Part(answer, 0)) != 1);
            }
            machine.Declare(fact);
            Accepted++;
            Forget(search);

            Exception Refused(string reason, bool isDeclined) => isDeclined && !order.UsesUndeclaredSorry(declarations, i) ? new DeclinedException(reason) : new RejectedException(reason);
        }
        int[] stored = new int[file.Length];
        for (int i = 0; i < file.Length; i++)
        {
            stored[i] = Evaluate(Locals(machine, machine.Environment(), file[i]), 2);
            if (trees.Tag(machine.Fact(stored[i]).Value) != 1) throw new DeclinedException($"declaration {i + 1} of the file is not stored as the file has it");
        }
        Count(machine);
        return Acceptance.Of(machine, file, stored);

        int Evaluate(int locals, int function)
        {
            try
            {
                return search.Evaluate(locals, machine.Function(function));
            }
            catch (DeclinedException)
            {
                Facts += machine.FactCount();
                throw;
            }
        }
    }

    /// <summary>Adds the facts for one declaration. The search stops soon after the limit, and this makes the limit exact.</summary>
    private void Count(Machine machine)
    {
        Facts += machine.FactCount();
        if (Facts > MostFacts) throw new DeclinedException(Interpreter.TooManyFacts);
    }

    private void Forget(Interpreter search)
    {
        search.MostFacts = MostFacts - Facts;
        search.Forget();
    }

    private static int Locals(Machine machine, params int[] values)
    {
        int list = machine.Nothing();
        for (int i = values.Length - 1; i >= 0; i--) list = machine.Listed(values[i], list);
        return list;
    }
}

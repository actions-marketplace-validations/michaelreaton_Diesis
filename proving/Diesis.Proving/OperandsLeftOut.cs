// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;

namespace Diesis.Proving;

/// <summary>Where a method asks for the larger or the smaller of two numbers, and one of them is the result of something that can throw, write or go on without end.</summary>
/// <remarks>
/// When .NET compiles such a call and finds that the other number is no number, it leaves out the operand with all that it does: https://github.com/dotnet/runtime/issues/133718. It can find that out for a constant, for
/// what is calculated from constants, and for what a caller hands over, when it puts the method in the place of a call. So these ways are followed here, and with each value goes which kinds of number .NET might know it
/// to be. A value that it cannot know has none. Part of a calculation can be enough: .NET knows <c>n &amp; 0</c> and <c>0 * n</c>, and <c>double.PositiveInfinity * (n &amp; 0)</c> is no number.
/// .NET asks while it reads the code, before it follows what is in a variable. So a value that has come from two ways or from round to round is not known to it, whatever it is. The result of a method is no such value when
/// its code runs straight from the calculation into a single <c>ret</c>. A model can follow this code more than once, and has a result for each time then.
/// </remarks>
/// <param name="Beside">The numbers that stand beside such an operand.</param>
/// <param name="Sources">For each variable of a round or of joined ways, every value that it is given.</param>
/// <param name="Calls">The calls, with the variable for the result of each.</param>
internal sealed record OperandsLeftOut(IReadOnlyList<ModelValue> Beside, IReadOnlyDictionary<ModelValue, List<ModelValue>> Sources, IReadOnlyList<CallStep> Calls)
{
    /// <summary>What has to be known about a method to follow it.</summary>
    internal sealed record Followed(CilMethod Method, IReadOnlyList<ModelValue> Inputs, StepPlace Root, OperandsLeftOut? LeftOut);

    /// <summary>Whether .NET may leave out an operand that does something, in a method or in what it calls. Nothing is known about what the method itself is given.</summary>
    /// <param name="method">The method.</param>
    /// <param name="methods">Gives each method that is called, this one included.</param>
    public static bool MayHappen(Followed method, Func<CilMethod, Followed> methods) => new Search(methods).MayHappen(method, new Knowledge[method.Inputs.Count]);

    /// <summary>Which kinds of value .NET may know that a value is, while it compiles. Nothing when it cannot know the value.</summary>
    [Flags]
    private enum Knowledge
    {
        Nothing = 0,

        /// <summary>The whole number 0, or <c>false</c>.</summary>
        Nil = 1,

        /// <summary>Any other whole number, or <c>true</c>.</summary>
        OtherWhole = 1 << 1,

        /// <summary>A text, an array or an object, with its length and with whether it is there.</summary>
        Thing = 1 << 2,

        Zero = 1 << 3,
        Positive = 1 << 4,
        Negative = 1 << 5,
        PositiveInfinity = 1 << 6,
        NegativeInfinity = 1 << 7,
        IsNoNumber = 1 << 8,

        AnyWhole = Nil | OtherWhole,
        Finite = Zero | Positive | Negative,
        Infinity = PositiveInfinity | NegativeInfinity,
        AnyNumber = Finite | Infinity | IsNoNumber,
        All = AnyWhole | Thing | AnyNumber,
    }

    private sealed class Search(Func<CilMethod, Followed> methods)
    {
        /// <summary>The methods that were asked, each with what is known about what it is given.</summary>
        private readonly HashSet<(CilMethod, string)> _asked = [];

        /// <summary>What is known about the results of methods.</summary>
        private readonly Dictionary<(CilMethod, string), Knowledge> _results = [];

        /// <summary>The methods that are followed at the moment, with what is known about their results so far.</summary>
        private readonly Dictionary<(CilMethod, string), Knowledge> _open = [];

        /// <summary>Those of them on which the answer about another one rests.</summary>
        private readonly HashSet<(CilMethod, string)> _needed = [];

        public bool MayHappen(Followed method, Knowledge[] given)
        {
            if (method.LeftOut is not { } own || !_asked.Add((method.Method, Key(given)))) return false;
            Func<ModelValue, Knowledge> known = Follow(method.Inputs, given, own.Sources, own.Calls);
            return own.Beside.Any(value => (known(value) & Knowledge.IsNoNumber) != 0)
                || own.Calls.Any(call => call.Method is { } callee && MayHappen(methods(callee), [.. call.Arguments.Select(known)]));
        }

        private static string Key(Knowledge[] given) => string.Join(",", given.Select(static k => (int)k));

        /// <summary>What is known about the result of a method.</summary>
        private Knowledge OfResult(CilMethod called, Knowledge[] given)
        {
            (CilMethod, string) here = (called, Key(given));
            if (_results.TryGetValue(here, out Knowledge result)) return result;
            if (_open.TryGetValue(here, out result))
            {
                _needed.Add(here);
                return result;
            }
            Followed method = methods(called);
            List<StepPlace> places = [.. MethodTranslator.EveryPlace(method.Root)];
            Dictionary<ModelValue, List<ModelValue>> sources = MethodTranslator.SourcesOf(places);
            CallStep[] calls = [.. places.Select(static p => p.Step).OfType<CallStep>()];
            ModelValue[] ends = [.. places.Select(static p => p.Step).OfType<ReturnStep>().Select(static end => end.Result).OfType<ModelValue>()];
            // They come together in a variable, where the method is put in the place of a call.
            if (!called.ReturnsCalculation && IsFromSeveral(ends)) ends = [];
            // A method that calls itself is followed until its result says no more than before.
            Knowledge before;
            do
            {
                _open[here] = before = result;
                Func<ModelValue, Knowledge> known = Follow(method.Inputs, given, sources, calls, called.ReturnsCalculation);
                foreach (ModelValue end in ends) result |= known(end);
            }
            while (result != before && _needed.Contains(here));
            _open.Remove(here);
            _needed.Remove(here);
            if (_needed.Count == 0) _results.Add(here, result);
            return result;
        }

        /// <summary>What is known about each value of a method.</summary>
        /// <param name="inputs">The parameters.</param>
        /// <param name="given">What is known about what they are given.</param>
        /// <param name="sources">For each variable, every value that it is given.</param>
        /// <param name="calls">The calls.</param>
        /// <param name="isOneOfAll">Whether a choice between two numbers can be one calculation in the code, which was followed twice.</param>
        private Func<ModelValue, Knowledge> Follow(IReadOnlyList<ModelValue> inputs, Knowledge[] given, IReadOnlyDictionary<ModelValue, List<ModelValue>> sources, IReadOnlyList<CallStep> calls, bool isOneOfAll = false)
        {
            var variables = new Dictionary<ModelValue, Knowledge>();
            for (int i = 0; i < inputs.Count; i++) variables[inputs[i]] = given[i];
            foreach (ModelValue variable in sources.Keys) variables.TryAdd(variable, Knowledge.Nothing);
            foreach (CallStep call in calls) variables.TryAdd(call.Result, Knowledge.Nothing);
            var values = new Dictionary<ModelValue, Knowledge>();
            bool hasChanged = true;
            while (hasChanged)
            {
                hasChanged = false;
                values.Clear();
                foreach ((ModelValue variable, List<ModelValue> from) in sources)
                    if (!IsFromSeveral(from.Where(value => value != variable))) Learn(variable, from.Aggregate(Knowledge.Nothing, (all, value) => all | Of(value)));
                foreach (CallStep call in calls)
                {
                    Knowledge[] handed = [.. call.Arguments.Select(Of)];
                    Learn(call.Result, call.Method is { } callee ? OfResult(callee, handed) : OfCalculation(call.Function!, call.Arguments, handed));
                }
            }
            return Of;

            void Learn(ModelValue variable, Knowledge more)
            {
                if ((variables[variable] | more) == variables[variable]) return;
                variables[variable] |= more;
                hasChanged = true;
            }

            Knowledge Of(ModelValue value)
            {
                if (values.TryGetValue(value, out Knowledge known)) return known;
                Knowledge[] parts = [.. value.Arguments.Select(Of)];
                known = value.Operation switch
                {
                    // One that comes from nowhere stands for something that the model says nothing about.
                    ModelOperation.Variable => variables.GetValueOrDefault(value, Knowledge.All),
                    ModelOperation.Literal => value.Literal == 0 ? Knowledge.Nil : Knowledge.OtherWhole,
                    ModelOperation.False => Knowledge.Nil,
                    ModelOperation.True => Knowledge.OtherWhole,
                    ModelOperation.Real => value.Type.IsFloating ? KindOf(value.Type, value.Arguments[0]) : Knowledge.All,
                    ModelOperation.Constant => value.Content is { } content ? Of(content) : Knowledge.All,
                    ModelOperation.Calculate => OfCalculation(RealFunction.All[(int)value.Literal], value.Arguments, parts),
                    // Two ways through the code have come together there. For whole numbers, Math.Max and Math.Abs give one, too, and .NET can calculate these.
                    ModelOperation.Select => value.Type.IsFloating && !isOneOfAll ? Knowledge.Nothing : parts[1] | parts[2],
                    // Their last argument is there for what no code asks for.
                    ModelOperation.Element or ModelOperation.Content => parts[0],
                    ModelOperation.SetElement => parts[0] | parts[2],
                    // It is full of zeros.
                    ModelOperation.NewArray => (parts[0] == Knowledge.Nothing ? Knowledge.Nothing : Knowledge.Thing) | Knowledge.Nil | Knowledge.Zero,
                    ModelOperation.Length or ModelOperation.IsNull or ModelOperation.IsNone => (parts[0] & Knowledge.Thing) != 0 ? Knowledge.AnyWhole : Knowledge.Nothing,
                    _ when value.Type.IsBits || value.Type == ModelType.Bool => OfWhole(value, parts),
                    // What has no parts and is none of these is known, such as null or a text in the code.
                    _ => parts.Aggregate(parts.Length == 0 ? Knowledge.All : value.Operation is ModelOperation.Some or ModelOperation.Elements ? Knowledge.Thing : Knowledge.Nothing, static (all, part) => all | part),
                };
                // What is in an array does not say how long it is, and the length nothing about what is in it.
                if (value.Type.IsFloating) known &= Knowledge.AnyNumber;
                else if (value.Type.IsBits || value.Type == ModelType.Bool) known &= Knowledge.AnyWhole;
                values.Add(value, known);
                return known;
            }
        }

        private static bool IsFromSeveral(IEnumerable<ModelValue> sources) => sources.Distinct().Skip(1).Any();

        /// <summary>A calculation with whole numbers. .NET can know its result without all of its parts, and then one part that it knows decides it, or both parts are the same.</summary>
        private static Knowledge OfWhole(ModelValue value, Knowledge[] parts)
        {
            if (value.Operation is ModelOperation.SignExtend or ModelOperation.ZeroExtend or ModelOperation.BoolNot) return parts[0] == Knowledge.Nothing ? Knowledge.Nothing : value.Operation == ModelOperation.BoolNot ? Knowledge.AnyWhole : parts[0];
            if (parts.All(static p => p != Knowledge.Nothing)) return Knowledge.AnyWhole;
            bool isNil = parts.Any(static p => (p & Knowledge.Nil) != 0), isSame = value.Arguments.Count == 2 && value.Arguments[0] == value.Arguments[1];
            return value.Operation switch
            {
                // Whatever the other part is, there is one for each result.
                ModelOperation.Add or ModelOperation.Subtract or ModelOperation.Xor => isSame ? Knowledge.AnyWhole : Knowledge.Nothing,
                ModelOperation.Negate or ModelOperation.Complement or ModelOperation.Truncate => Knowledge.Nothing,
                ModelOperation.Multiply or ModelOperation.And => isNil || isSame ? Knowledge.Nil : Knowledge.Nothing,
                ModelOperation.ShiftLeft or ModelOperation.SignedShiftRight or ModelOperation.UnsignedShiftRight => (parts[0] & Knowledge.Nil) != 0 ? Knowledge.Nil : Knowledge.Nothing,
                _ => isSame || parts.Any(static p => p != Knowledge.Nothing) ? Knowledge.AnyWhole : Knowledge.Nothing,
            };
        }

        private static Knowledge OfCalculation(RealFunction function, IReadOnlyList<ModelValue> arguments, Knowledge[] given)
        {
            if (!function.Result.IsFloating) return given.Length == 0 || given.Any(static k => k != Knowledge.Nothing) ? Knowledge.All : Knowledge.Nothing;
            string name = function.Name[(function.Name.LastIndexOf('.') + 1)..];
            if (name is "ofInt64" or "ofUInt64")
                return ((given[0] & Knowledge.Nil) != 0 ? Knowledge.Zero : Knowledge.Nothing) | ((given[0] & Knowledge.OtherWhole) == 0 ? Knowledge.Nothing : name == "ofUInt64" ? Knowledge.Positive : Knowledge.Positive | Knowledge.Negative);
            if (name == "ofBits") return arguments[0].IsLiteral ? KindOf(function.Result, arguments[0]) : given[0] == Knowledge.Nothing ? Knowledge.Nothing : Knowledge.AnyNumber;
            // With one part that is no number, the result is none either, and .NET need not know the others for that.
            Knowledge result = given.Aggregate(Knowledge.Nothing, static (all, k) => all | (k & Knowledge.IsNoNumber));
            if (given.Contains(Knowledge.Nothing)) return result;
            foreach (Knowledge a in KindsIn(given[0]))
            {
                if (given.Length == 1) result |= OfOne(name, a);
                else if (!function.Arguments[1].IsFloating) result |= name == "roundTo" ? a | Knowledge.Zero : Knowledge.AnyNumber;
                else foreach (Knowledge b in KindsIn(given[1])) result |= OfTwo(name, a, b);
            }
            return result;
        }

        private static IEnumerable<Knowledge> KindsIn(Knowledge all)
        {
            for (int kind = (int)Knowledge.Zero; kind < (int)Knowledge.IsNoNumber; kind <<= 1)
                if (((int)all & kind) != 0) yield return (Knowledge)kind;
        }

        /// <summary>What a function can give for a number of one kind.</summary>
        private static Knowledge OfOne(string name, Knowledge a) => name switch
        {
            "neg" => Opposite(a),
            "ofSingle" => a,
            // A float has fewer numbers: what is too large for it is infinite there, and what is too small is zero.
            "ofDouble" => a | (a switch { Knowledge.Positive => Knowledge.PositiveInfinity, Knowledge.Negative => Knowledge.NegativeInfinity, _ => Knowledge.Nothing }) | ((a & Knowledge.Infinity) == 0 ? Knowledge.Zero : Knowledge.Nothing),
            "abs" => (a & (Knowledge.Negative | Knowledge.NegativeInfinity)) != 0 ? Opposite(a) : a,
            "sqrt" => (a & (Knowledge.Negative | Knowledge.NegativeInfinity)) != 0 ? Knowledge.IsNoNumber : a,
            "floor" or "ceiling" or "truncate" or "round" or "cbrt" => a | Knowledge.Zero,
            "atan" or "tanh" => Knowledge.Finite,
            "sin" or "cos" or "tan" when (a & Knowledge.Infinity) == 0 => Knowledge.Finite,
            "exp" or "cosh" => Knowledge.Zero | Knowledge.Positive | Knowledge.PositiveInfinity,
            "sinh" => Knowledge.Finite | Knowledge.Infinity,
            "log" or "log10" or "log2" when (a & (Knowledge.Zero | Knowledge.Positive | Knowledge.PositiveInfinity)) != 0 => Knowledge.Finite | Knowledge.Infinity,
            _ => Knowledge.AnyNumber,
        };

        /// <summary>The same for two numbers. A result can be too large for a <c>double</c> or a <c>float</c>, or so small that it is zero.</summary>
        private static Knowledge OfTwo(string name, Knowledge a, Knowledge b)
        {
            const Knowledge isBelow = Knowledge.Negative | Knowledge.NegativeInfinity;
            bool isInfinite = (a & Knowledge.Infinity) != 0, isOtherInfinite = (b & Knowledge.Infinity) != 0;
            // Which zero it is, that below or that above, is left open.
            Knowledge sign = a == Knowledge.Zero || b == Knowledge.Zero ? Knowledge.Infinity : ((a & isBelow) != 0) == ((b & isBelow) != 0) ? Knowledge.PositiveInfinity : Knowledge.NegativeInfinity;
            Knowledge anyOfSign = Knowledge.Zero | sign | (sign == Knowledge.PositiveInfinity ? Knowledge.Positive : Knowledge.Negative);
            switch (name)
            {
                case "sub":
                    return OfTwo("add", a, Opposite(b));
                case "add":
                    if (isInfinite || isOtherInfinite) return isInfinite && isOtherInfinite && a != b ? Knowledge.IsNoNumber : isInfinite ? a : b;
                    return a == Knowledge.Zero ? b : b == Knowledge.Zero ? a : a != b ? Knowledge.Finite : a | (a == Knowledge.Positive ? Knowledge.PositiveInfinity : Knowledge.NegativeInfinity);
                case "mul":
                    if (a == Knowledge.Zero || b == Knowledge.Zero) return isInfinite || isOtherInfinite ? Knowledge.IsNoNumber : Knowledge.Zero;
                    return isInfinite || isOtherInfinite ? sign : anyOfSign;
                case "div":
                    if ((a == Knowledge.Zero && b == Knowledge.Zero) || (isInfinite && isOtherInfinite)) return Knowledge.IsNoNumber;
                    return a == Knowledge.Zero || isOtherInfinite ? Knowledge.Zero : isInfinite || b == Knowledge.Zero ? sign : anyOfSign;
                case "rem":
                    return isInfinite || b == Knowledge.Zero ? Knowledge.IsNoNumber : a | Knowledge.Zero;
                case "max" or "min":
                    return a | b;
                case "atan2":
                    return Knowledge.Finite;
                case "pow" when a != Knowledge.Negative || isOtherInfinite:
                    return Knowledge.Finite | Knowledge.Infinity;
                default:
                    return Knowledge.AnyNumber;
            }
        }

        private static Knowledge Opposite(Knowledge a) => a switch
        {
            Knowledge.Positive => Knowledge.Negative,
            Knowledge.Negative => Knowledge.Positive,
            Knowledge.PositiveInfinity => Knowledge.NegativeInfinity,
            Knowledge.NegativeInfinity => Knowledge.PositiveInfinity,
            _ => a,
        };

        private static Knowledge KindOf(ModelType type, ModelValue bits)
        {
            double number = MethodTranslator.NumberOf(type, (ulong)bits.Literal);
            return double.IsNaN(number) ? Knowledge.IsNoNumber : number == 0 ? Knowledge.Zero : number > 0 ? double.IsInfinity(number) ? Knowledge.PositiveInfinity : Knowledge.Positive
                : double.IsInfinity(number) ? Knowledge.NegativeInfinity : Knowledge.Negative;
        }
    }
}

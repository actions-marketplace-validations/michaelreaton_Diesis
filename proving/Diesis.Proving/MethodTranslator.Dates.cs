// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <remarks>
/// <see cref="DateTime.AddDays"/> and its relatives (<c>AddHours</c>, <c>AddMinutes</c>, <c>AddSeconds</c>, <c>AddMilliseconds</c>,
/// <c>AddMicroseconds</c>) and the <c>double</c> overloads of <see cref="TimeSpan.FromDays(double)"/> through
/// <see cref="TimeSpan.FromMicroseconds(double)"/> get an exact 64-bit whole-number model when the compiled code shows a whole number
/// (a conversion from an integer or a whole <c>double</c> constant). Forms where converting or scaling a 64-bit integer loses digits,
/// and constant <see cref="double.NaN"/> on <see cref="DateTime"/> addition, are refused by name. Every other <c>double</c> argument
/// falls through to the existing opaque <c>Dotnet.Double</c> model unchanged.
/// </remarks>
internal sealed partial class MethodTranslator
{
    private const ulong DateTicksMask = 0x3FFF_FFFF_FFFF_FFFFUL;
    private const ulong DateFlagsMask = 0xC000_0000_0000_0000UL;
    private const ulong DateMaxTicks = 3_155_378_975_999_999_999UL;

    private enum WholeKind { Opaque, Exact, Refused }

    private readonly record struct IntegerRange(bool IsNonNegative, long MinSigned, long MaxSigned, ulong MaxUnsigned, bool IsAtMost32Bits)
    {
        public static IntegerRange NonNegative(ulong maxUnsigned, bool isAtMost32Bits)
            => new(true, 0, (long)Math.Min(maxUnsigned, (ulong)long.MaxValue), maxUnsigned, isAtMost32Bits);

        public static IntegerRange Signed(long minSigned, long maxSigned, bool isAtMost32Bits)
            => new(false, minSigned, maxSigned, ulong.MaxValue, isAtMost32Bits);
    }

    private readonly record struct DateOperand(WholeKind Kind, ModelValue? OutOfRange, ModelValue? Units, string? Reason)
    {
        public static DateOperand Opaque => new(WholeKind.Opaque, null, null, null);
        public static DateOperand Exact(ModelValue outOfRange, ModelValue units) => new(WholeKind.Exact, outOfRange, units, null);
        public static DateOperand Refused(string reason) => new(WholeKind.Refused, null, null, reason);
    }

    private readonly record struct SpanOperand(WholeKind Kind, ModelValue? IsNaN, ModelValue? IsOverflow, ModelValue? Ticks, string? Reason)
    {
        public static SpanOperand Opaque => new(WholeKind.Opaque, null, null, null, null);
        public static SpanOperand Exact(ModelValue isNaN, ModelValue isOverflow, ModelValue ticks) => new(WholeKind.Exact, isNaN, isOverflow, ticks, null);
        public static SpanOperand Refused(string reason) => new(WholeKind.Refused, null, null, null, reason);
    }

    /// <summary>
    /// A call of <see cref="DateTime"/> <c>AddDays</c>..<c>AddMicroseconds</c> or <see cref="TimeSpan"/> <c>FromDays(double)</c>..<c>FromMicroseconds(double)</c>
    /// with a whole number. Null when it is another method or an ordinary non-whole <c>double</c>.
    /// </summary>
    private bool? CallOfDateTime(CilMethod callee, CilInstruction instruction, CodeState state, ref StepPlace? place)
    {
        if (callee.Assembly.Name != "System.Private.CoreLib") return null;
        if (callee.Signature.ParameterTypes is not [var only] || !only.Is(PrimitiveTypeCode.Double)) return null;

        if (!callee.IsStatic && callee.TypeName == "System.DateTime")
        {
            (long MaxUnits, long TicksPerUnit, bool AllowWide)? spec = callee.Name switch
            {
                "AddDays" => (3_652_058L, TimeSpan.TicksPerDay, true),
                "AddHours" => (87_649_415L, TimeSpan.TicksPerHour, true),
                "AddMinutes" => (5_258_964_959L, TimeSpan.TicksPerMinute, true),
                "AddSeconds" => (315_537_897_599L, TimeSpan.TicksPerSecond, true),
                "AddMilliseconds" => (315_537_897_599_999L, TimeSpan.TicksPerMillisecond, true),
                "AddMicroseconds" => (315_537_897_599_999_999L, TimeSpan.TicksPerMicrosecond, false),
                _ => null,
            };
            if (spec is not var (maxUnits, ticksPerUnit, allowWide) || state.Stack.Count < 2) return null;

            DateOperand operand = ParseDateOperand(state.Stack[^1], maxUnits, allowWide, callee);
            if (operand.Kind == WholeKind.Opaque) return null;
            if (operand.Kind == WholeKind.Refused) throw Refuse(operand.Reason!, instruction);

            ModelType dateType = TypeOf(callee.Signature.ReturnType, instruction);
            if (dateType.Parts is not [{ Name: "_dateData", Type: var fieldType }] || fieldType != ModelType.Bits64)
                throw Refuse($"the method {callee.Display}", instruction);

            _ = Pop(state, instruction);
            ModelValue self = Pop(state, instruction);
            ModelValue content = self.Type == ModelType.Address ? Read(state, self, instruction) : self;
            if (content.Type != dateType) throw Refuse("a value of another type than its place", instruction);

            bool hadPlace = place is not null;
            if (!Fails(operand.OutOfRange!, "System.ArgumentOutOfRangeException", ref place)) return false;
            if (hadPlace && place is null) return true;

            ModelValue dateData = _values.Part(content, 0);
            ModelValue ticks = _values.Binary(ModelOperation.And, dateData, _values.Literal(64, DateTicksMask));
            ModelValue delta = MultiplyWhole(operand.Units!, ticksPerUnit);
            bool isZeroDelta = delta.IsLiteral && delta.Literal == 0;
            ModelValue sum = isZeroDelta ? ticks : _values.Binary(ModelOperation.Add, ticks, delta);
            ModelValue calendarOutOfRange = _values.Compare(ModelOperation.UnsignedLess, _values.Literal(64, DateMaxTicks), sum);
            if (!Fails(calendarOutOfRange, "System.ArgumentOutOfRangeException", ref place)) return false;
            if (hadPlace && place is null) return true;

            ModelValue resultData = isZeroDelta
                ? dateData
                : _values.Binary(ModelOperation.Or, sum, _values.Binary(ModelOperation.And, dateData, _values.Literal(64, DateFlagsMask)));
            Push(state, _values.Whole(dateType, [resultData]));
            return true;
        }

        if (callee.IsStatic && callee.TypeName == "System.TimeSpan")
        {
            (long MaxUnits, long TicksPerUnit, bool AllowWide)? spec = callee.Name switch
            {
                "FromDays" => (10_675_199L, TimeSpan.TicksPerDay, true),
                "FromHours" => (256_204_778L, TimeSpan.TicksPerHour, true),
                "FromMinutes" => (15_372_286_728L, TimeSpan.TicksPerMinute, false),
                "FromSeconds" => (922_337_203_685L, TimeSpan.TicksPerSecond, false),
                "FromMilliseconds" => (922_337_203_685_477L, TimeSpan.TicksPerMillisecond, false),
                "FromMicroseconds" => (922_337_203_685_477_580L, TimeSpan.TicksPerMicrosecond, false),
                _ => null,
            };
            if (spec is not var (maxUnits, ticksPerUnit, allowWide) || state.Stack.Count < 1) return null;

            SpanOperand operand = ParseSpanOperand(state.Stack[^1], maxUnits, ticksPerUnit, allowWide, callee);
            if (operand.Kind == WholeKind.Opaque) return null;
            if (operand.Kind == WholeKind.Refused) throw Refuse(operand.Reason!, instruction);

            ModelType spanType = TypeOf(callee.Signature.ReturnType, instruction);
            if (spanType.Parts is not [{ Name: "_ticks", Type: var fieldType }] || fieldType != ModelType.Bits64)
                throw Refuse($"the method {callee.Display}", instruction);

            _ = Pop(state, instruction);

            bool hadPlace = place is not null;
            if (!Fails(operand.IsNaN!, "System.ArgumentException", ref place)) return false;
            if (hadPlace && place is null) return true;
            if (!Fails(operand.IsOverflow!, "System.OverflowException", ref place)) return false;
            if (hadPlace && place is null) return true;

            Push(state, _values.Whole(spanType, [operand.Ticks!]));
            return true;
        }

        return null;
    }

    private DateOperand ParseDateOperand(ModelValue value, long maxUnits, bool allowWide, CilMethod callee)
    {
        if (value.Type != ModelType.Double) return DateOperand.Opaque;
        if (value.Operation == ModelOperation.Real)
            return FromDateConstant(BitConverter.UInt64BitsToDouble((ulong)value.Arguments[0].Literal), maxUnits, callee);
        if (value.Operation == ModelOperation.Select)
        {
            DateOperand first = ParseDateOperand(value.Arguments[1], maxUnits, allowWide, callee);
            DateOperand second = ParseDateOperand(value.Arguments[2], maxUnits, allowWide, callee);
            if (first.Kind == WholeKind.Opaque || second.Kind == WholeKind.Opaque) return DateOperand.Opaque;
            if (first.Kind == WholeKind.Refused) return first;
            if (second.Kind == WholeKind.Refused) return second;
            return DateOperand.Exact(
                _values.Select(value.Arguments[0], first.OutOfRange!, second.OutOfRange!),
                _values.Select(value.Arguments[0], first.Units!, second.Units!));
        }
        if (value.Operation != ModelOperation.Calculate) return DateOperand.Opaque;
        RealFunction function = RealFunction.All[(int)value.Literal];
        if (function.Name is not ("Dotnet.Double.ofInt64" or "Dotnet.Double.ofUInt64")) return DateOperand.Opaque;

        bool isUnsigned = function.Name == "Dotnet.Double.ofUInt64";
        ModelValue raw = value.Arguments[0];
        if (raw.IsLiteral)
            return FromDateConstant(isUnsigned ? (double)(ulong)raw.Literal : (double)(long)raw.Literal, maxUnits, callee);

        IntegerRange range = KnownIntegerRange(raw, isUnsigned);
        if (!range.IsAtMost32Bits && !allowWide)
            return DateOperand.Refused($"the method {callee.Display} with a 64-bit integer");

        return DateOperand.Exact(RangeCondition(raw, range, maxUnits), raw);
    }

    private DateOperand FromDateConstant(double number, long maxUnits, CilMethod callee)
    {
        if (double.IsNaN(number)) return DateOperand.Refused($"the method {callee.Display} with NaN");
        if (double.IsInfinity(number)) return DateOperand.Exact(_values.True, _values.Literal(64, 0));
        if (double.Truncate(number) != number) return DateOperand.Opaque;
        if (Math.Abs(number) >= (double)long.MaxValue) return DateOperand.Exact(_values.True, _values.Literal(64, 0));
        long units = (long)number;
        if (units < -maxUnits || units > maxUnits) return DateOperand.Exact(_values.True, _values.Literal(64, 0));
        return DateOperand.Exact(_values.False, _values.Literal(64, unchecked((ulong)units)));
    }

    private SpanOperand ParseSpanOperand(ModelValue value, long maxUnits, long ticksPerUnit, bool allowWide, CilMethod callee)
    {
        if (value.Type != ModelType.Double) return SpanOperand.Opaque;
        if (value.Operation == ModelOperation.Real)
            return FromSpanConstant(BitConverter.UInt64BitsToDouble((ulong)value.Arguments[0].Literal), ticksPerUnit);
        if (value.Operation == ModelOperation.Select)
        {
            SpanOperand first = ParseSpanOperand(value.Arguments[1], maxUnits, ticksPerUnit, allowWide, callee);
            SpanOperand second = ParseSpanOperand(value.Arguments[2], maxUnits, ticksPerUnit, allowWide, callee);
            if (first.Kind == WholeKind.Opaque || second.Kind == WholeKind.Opaque) return SpanOperand.Opaque;
            if (first.Kind == WholeKind.Refused) return first;
            if (second.Kind == WholeKind.Refused) return second;
            return SpanOperand.Exact(
                _values.Select(value.Arguments[0], first.IsNaN!, second.IsNaN!),
                _values.Select(value.Arguments[0], first.IsOverflow!, second.IsOverflow!),
                _values.Select(value.Arguments[0], first.Ticks!, second.Ticks!));
        }
        if (value.Operation != ModelOperation.Calculate) return SpanOperand.Opaque;
        RealFunction function = RealFunction.All[(int)value.Literal];
        if (function.Name is not ("Dotnet.Double.ofInt64" or "Dotnet.Double.ofUInt64")) return SpanOperand.Opaque;

        bool isUnsigned = function.Name == "Dotnet.Double.ofUInt64";
        ModelValue raw = value.Arguments[0];
        if (raw.IsLiteral)
            return FromSpanConstant(isUnsigned ? (double)(ulong)raw.Literal : (double)(long)raw.Literal, ticksPerUnit);

        IntegerRange range = KnownIntegerRange(raw, isUnsigned);
        if (!range.IsAtMost32Bits && !allowWide)
            return SpanOperand.Refused($"the method {callee.Display} with a 64-bit integer");

        return SpanOperand.Exact(_values.False, RangeCondition(raw, range, maxUnits), MultiplyWhole(raw, ticksPerUnit));
    }

    private SpanOperand FromSpanConstant(double number, long ticksPerUnit)
    {
        if (double.IsNaN(number)) return SpanOperand.Exact(_values.True, _values.False, _values.Literal(64, 0));
        if (double.IsInfinity(number)) return SpanOperand.Exact(_values.False, _values.True, _values.Literal(64, 0));
        if (double.Truncate(number) != number) return SpanOperand.Opaque;
        double ticks = number * ticksPerUnit;
        if (ticks > long.MaxValue || ticks < long.MinValue || double.IsNaN(ticks))
            return SpanOperand.Exact(_values.False, _values.True, _values.Literal(64, 0));
        long resultTicks = ticks == long.MaxValue ? long.MaxValue : (long)ticks;
        return SpanOperand.Exact(_values.False, _values.False, _values.Literal(64, unchecked((ulong)resultTicks)));
    }

    private static IntegerRange KnownIntegerRange(ModelValue raw, bool isUnsigned)
    {
        if (raw.IsLiteral)
        {
            if (isUnsigned)
            {
                ulong u = (ulong)raw.Literal;
                return IntegerRange.NonNegative(u, u <= uint.MaxValue);
            }
            long s = (long)raw.Literal;
            return s >= 0
                ? IntegerRange.NonNegative((ulong)s, s <= int.MaxValue)
                : IntegerRange.Signed(s, s, s >= int.MinValue);
        }

        if (raw.Operation == ModelOperation.Select)
        {
            IntegerRange first = KnownIntegerRange(raw.Arguments[1], isUnsigned);
            IntegerRange second = KnownIntegerRange(raw.Arguments[2], isUnsigned);
            bool small = first.IsAtMost32Bits && second.IsAtMost32Bits;
            if (first.IsNonNegative && second.IsNonNegative)
                return IntegerRange.NonNegative(Math.Max(first.MaxUnsigned, second.MaxUnsigned), small);
            return isUnsigned
                ? IntegerRange.NonNegative(Math.Max(first.MaxUnsigned, second.MaxUnsigned), small)
                : IntegerRange.Signed(Math.Min(first.MinSigned, second.MinSigned), Math.Max(first.MaxSigned, second.MaxSigned), small);
        }

        if (raw.Operation == ModelOperation.ZeroExtend)
        {
            ModelValue inner = raw.Arguments[0];
            while (inner.Operation == ModelOperation.ZeroExtend) inner = inner.Arguments[0];
            int width = inner.Type.Width;
            return IntegerRange.NonNegative(width >= 64 ? ulong.MaxValue : (1UL << width) - 1UL, width <= 32);
        }

        if (!isUnsigned && raw.Operation == ModelOperation.SignExtend)
        {
            ModelValue inner = raw.Arguments[0];
            if (inner.Operation == ModelOperation.ZeroExtend)
            {
                while (inner.Operation == ModelOperation.ZeroExtend) inner = inner.Arguments[0];
                int width = inner.Type.Width;
                if (width < raw.Arguments[0].Type.Width && width < 64)
                    return IntegerRange.NonNegative((1UL << width) - 1UL, width <= 32);
            }
            while (inner.Operation == ModelOperation.SignExtend) inner = inner.Arguments[0];
            int signedWidth = inner.Type.Width;
            if (signedWidth is >= 1 and < 64)
            {
                long min = -(1L << (signedWidth - 1));
                long max = (1L << (signedWidth - 1)) - 1L;
                return IntegerRange.Signed(min, max, signedWidth <= 32);
            }
        }

        return isUnsigned
            ? IntegerRange.NonNegative(ulong.MaxValue, false)
            : IntegerRange.Signed(long.MinValue, long.MaxValue, false);
    }

    private ModelValue RangeCondition(ModelValue raw, IntegerRange range, long maxUnits)
    {
        if (range.IsNonNegative)
        {
            return range.MaxUnsigned <= (ulong)maxUnits
                ? _values.False
                : _values.Compare(ModelOperation.UnsignedLess, _values.Literal(64, (ulong)maxUnits), raw);
        }
        ModelValue tooLow = range.MinSigned < -maxUnits
            ? _values.Compare(ModelOperation.SignedLess, raw, _values.Literal(64, unchecked((ulong)(-maxUnits))))
            : _values.False;
        ModelValue tooHigh = range.MaxSigned > maxUnits
            ? _values.Compare(ModelOperation.SignedLess, _values.Literal(64, (ulong)maxUnits), raw)
            : _values.False;
        return _values.Or(tooLow, tooHigh);
    }

    private ModelValue MultiplyWhole(ModelValue units64, long ticksPerUnit)
        => units64.IsLiteral
            ? _values.Literal(64, unchecked((ulong)((long)units64.Literal * ticksPerUnit)))
            : _values.Binary(ModelOperation.Multiply, units64, _values.Literal(64, (ulong)ticksPerUnit));
}

// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Diesis.Proving;
using Xunit;

namespace Calendar.Tests;

/// <summary>Is <see cref="DateTime.Year"/>, <see cref="DateTime.Month"/> and <see cref="DateTime.Day"/> the calendar? See docs/calendar.md.</summary>
public class CalendarTests
{
    /// <summary>
    /// For every moment that a <see cref="DateTime"/> can have, in the runtime that runs this test. The rule is on the lines with <c>daysIn</c>, <c>next</c> and <c>dateAfter</c>. No old test
    /// stands in for the proof here: if .NET changes these methods, this fails until somebody has proved the new ones.
    /// </summary>
    [Fact]
    public void Year_month_and_day_are_right_for_every_moment() => Proofs.Verify(new CodeClaim
    {
        Theorem = "Calendar.dateTime_is_right",
        States = """
            ∀ (t : Compiled.System.DateTime), Calendar.ticks t < 3652059 * 864000000000 → t.get_Year.returns (fun (year :
                BitVec 32) => year.toInt = (Calendar.dateAfter (Calendar.days t)).year.cast) ∧ t.get_Month.returns (fun
                (month : BitVec 32) => month.toInt = (Calendar.dateAfter (Calendar.days t)).month.cast) ∧ t.get_Day.returns
                (fun (day : BitVec 32) => day.toInt = (Calendar.dateAfter (Calendar.days t)).day.cast)
            where Calendar.ticks : Compiled.System.DateTime → Nat := fun (t : Compiled.System.DateTime) => t._dateData.toNat
                % 2 ^ 62
            where inductive Calendar.Date : Type; Calendar.Date.mk : Nat → Nat → Nat → Calendar.Date
            where Calendar.Date.year : Calendar.Date → Nat := fun (self : Calendar.Date) => self.1
            where Calendar.Date.day : Calendar.Date → Nat := fun (self : Calendar.Date) => self.3
            where Calendar.daysIn : Nat → Nat → Nat := fun (year month : Nat) => if month = 2 then if year % 4 = 0 ∧ (year %
                100 ≠ 0 ∨ year % 400 = 0) then 29 else 28 else if month = 4 ∨ month = 6 ∨ month = 9 ∨ month = 11 then 30
                else 31
            where Calendar.Date.month : Calendar.Date → Nat := fun (self : Calendar.Date) => self.2
            where Calendar.Date.next : Calendar.Date → Calendar.Date := fun (d : Calendar.Date) => if d.day <
                Calendar.daysIn d.year d.month then Calendar.Date.mk d.year d.month (d.day + 1) else if d.month < 12 then
                Calendar.Date.mk d.year (d.month + 1) 1 else Calendar.Date.mk (d.year + 1) 1 1
            where Calendar.dateAfter : Nat → Calendar.Date := fun (days : Nat) => Nat.repeat Calendar.Date.next days
                (Calendar.Date.mk 1 1 1)
            where Calendar.days : Compiled.System.DateTime → Nat := fun (t : Compiled.System.DateTime) => Calendar.ticks t /
                864000000000
            """,
        Fingerprint = "b45c0f274d588fee7961d4e181c57d94e8c6df473784b011bcf54be68ffc1210",
        AboutTypes = [typeof(DateTime)],
    });

    /// <summary>A test that is as good as this one needs no proof, if one moment of each day is enough. It is not: see docs/calendar.md.</summary>
    [Fact]
    public void Year_month_and_day_are_right_at_every_midnight()
    {
        (int year, int month, int day) = (1, 1, 1);
        for (long ticks = 0; ticks <= DateTime.MaxValue.Ticks; ticks += TimeSpan.TicksPerDay)
        {
            var midnight = new DateTime(ticks);
            if ((midnight.Year, midnight.Month, midnight.Day) != (year, month, day)) Assert.Fail($"{ticks} ticks are {year}-{month}-{day}, and not {midnight.Year}-{midnight.Month}-{midnight.Day}.");
            int length = month == 2 ? (year % 4 == 0 && (year % 100 != 0 || year % 400 == 0) ? 29 : 28) : month is 4 or 6 or 9 or 11 ? 30 : 31;
            (year, month, day) = day < length ? (year, month, day + 1) : month < 12 ? (year, month + 1, 1) : (year + 1, 1, 1);
        }
        Assert.Equal((10000, 1, 1), (year, month, day));
    }
}

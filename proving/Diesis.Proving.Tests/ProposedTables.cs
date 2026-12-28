// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

namespace Diesis.Proving.Tests;

/// <summary>Claims about tables that a static constructor fills in a loop. <c>scripts/propose.sh</c> asks for their proofs.</summary>
internal static class ProposedTables
{
    private const byte Divisor = 0x8c;
    private static readonly byte[] Table = new byte[16];
    private static readonly byte[] TableWrong = new byte[16];

    static ProposedTables()
    {
        for (byte i = 0; i < 16; i++)
        {
            byte rest = i;
            for (int bit = 0; bit < 4; bit++) rest = Shift(rest);
            Table[i] = rest;
            TableWrong[i] = i == 9 ? (byte)(rest ^ 1) : rest;
        }
    }

    private static byte Shift(byte rest) => (byte)((rest & 1) != 0 ? Divisor ^ (rest >> 1) : rest >> 1);

    /// <summary>Four bits of a check sum at once, by the table.</summary>
    public static byte NextFour(byte sum) => (byte)(Table[sum & 15] ^ (sum >> 4));

    /// <summary>The same, bit after bit.</summary>
    public static byte NextFourByBits(byte sum) => Shift(Shift(Shift(Shift(sum))));

    /// <summary>An old test for each number would say this.</summary>
    public static bool NextFourIsByBits(byte sum) => NextFour(sum) == NextFourByBits(sum);

    /// <summary>With one wrong entry in the table.</summary>
    public static byte NextFourWrong(byte sum) => (byte)(TableWrong[sum & 15] ^ (sum >> 4));
}

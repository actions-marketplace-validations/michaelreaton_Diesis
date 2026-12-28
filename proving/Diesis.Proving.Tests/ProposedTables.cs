// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

namespace Diesis.Proving.Tests;

/// <summary>Claims about tables that a static constructor fills in a loop. <c>scripts/propose.sh</c> asks for their proofs.</summary>
internal static class ProposedTables
{
    private const uint Divisor = 0xedb88320;
    private static readonly uint[] Table = new uint[16];
    private static readonly uint[] TableWrong = new uint[16];

    static ProposedTables()
    {
        for (uint i = 0; i < 16; i++)
        {
            uint rest = i;
            for (int bit = 0; bit < 4; bit++) rest = Shift(rest);
            Table[i] = rest;
            TableWrong[i] = i == 9 ? rest ^ 1 : rest;
        }
    }

    private static uint Shift(uint rest) => (rest & 1) != 0 ? Divisor ^ (rest >> 1) : rest >> 1;

    /// <summary>Four bits of a check sum at once, by the table.</summary>
    public static uint NextFour(uint sum) => Table[sum & 15] ^ (sum >> 4);

    /// <summary>The same, bit after bit.</summary>
    public static uint NextFourByBits(uint sum) => Shift(Shift(Shift(Shift(sum))));

    /// <summary>With one wrong entry in the table.</summary>
    public static uint NextFourWrong(uint sum) => TableWrong[sum & 15] ^ (sum >> 4);
}

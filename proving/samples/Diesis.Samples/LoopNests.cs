// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;

namespace Diesis.Samples;

/// <summary>Loops in loops, one pair after the other, that are left from the inside. Each way out of a pair goes on with all that comes after it.</summary>
public static class LoopNests
{
    public static int Five(int[] numbers, int limit)
    {
        int sum = 0;
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if (numbers[j] > limit) goto Second;
                sum += numbers[j];
            }
        Second:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if (numbers[j] + i > limit) goto Third;
                sum += 2;
            }
        Third:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if (numbers[j] == sum) goto Fourth;
                sum -= numbers[j];
            }
        Fourth:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if (numbers[j] == i) goto Fifth;
                sum ^= numbers[j];
            }
        Fifth:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if (sum > limit) goto End;
                sum += 3;
            }
        End:
        return sum;
    }

    public static int Six(int[] numbers, int limit)
    {
        int sum = 1;
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if (numbers[j] == 1) goto A1;
                sum -= numbers[j] + i;
            }
        A1:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if (sum > limit) goto A2;
                sum ^= numbers[j] * 2;
            }
        A2:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if (numbers[j] + i == 3) goto A3;
                sum += 3;
            }
        A3:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if ((sum & 7) == 4) goto A4;
                sum = sum * 3 + j;
            }
        A4:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if (numbers[j] > limit) goto A5;
                sum -= 5 * j;
            }
        A5:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if (numbers[j] == 6) goto A6;
                sum += numbers[j];
            }
        A6:
        return sum;
    }

    public static int Ten(int[] numbers, int limit)
    {
        int sum = 1;
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if (numbers[j] == 1) goto A1;
                sum -= numbers[j] + i;
            }
        A1:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if (sum > limit) goto A2;
                sum ^= numbers[j] * 2;
            }
        A2:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if (numbers[j] + i == 3) goto A3;
                sum += 3;
            }
        A3:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if ((sum & 7) == 4) goto A4;
                sum = sum * 3 + j;
            }
        A4:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if (numbers[j] > limit) goto A5;
                sum -= 5 * j;
            }
        A5:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if (numbers[j] == 6) goto A6;
                sum += numbers[j];
            }
        A6:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if (sum > limit) goto A7;
                sum -= numbers[j] + i;
            }
        A7:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if (numbers[j] + i == 8) goto A8;
                sum ^= numbers[j] * 8;
            }
        A8:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if ((sum & 7) == 9) goto A9;
                sum += 9;
            }
        A9:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if (numbers[j] > limit) goto A10;
                sum = sum * 3 + j;
            }
        A10:
        return sum;
    }

    public static int Twenty(int[] numbers, int limit)
    {
        int sum = 1;
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if (numbers[j] == 1) goto A1;
                sum -= numbers[j] + i;
            }
        A1:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if (sum > limit) goto A2;
                sum ^= numbers[j] * 2;
            }
        A2:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if (numbers[j] + i == 3) goto A3;
                sum += 3;
            }
        A3:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if ((sum & 7) == 4) goto A4;
                sum = sum * 3 + j;
            }
        A4:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if (numbers[j] > limit) goto A5;
                sum -= 5 * j;
            }
        A5:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if (numbers[j] == 6) goto A6;
                sum += numbers[j];
            }
        A6:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if (sum > limit) goto A7;
                sum -= numbers[j] + i;
            }
        A7:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if (numbers[j] + i == 8) goto A8;
                sum ^= numbers[j] * 8;
            }
        A8:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if ((sum & 7) == 9) goto A9;
                sum += 9;
            }
        A9:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if (numbers[j] > limit) goto A10;
                sum = sum * 3 + j;
            }
        A10:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if (numbers[j] == 11) goto A11;
                sum -= 11 * j;
            }
        A11:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if (sum > limit) goto A12;
                sum += numbers[j];
            }
        A12:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if (numbers[j] + i == 13) goto A13;
                sum -= numbers[j] + i;
            }
        A13:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if ((sum & 7) == 6) goto A14;
                sum ^= numbers[j] * 14;
            }
        A14:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if (numbers[j] > limit) goto A15;
                sum += 15;
            }
        A15:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if (numbers[j] == 16) goto A16;
                sum = sum * 3 + j;
            }
        A16:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if (sum > limit) goto A17;
                sum -= 17 * j;
            }
        A17:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if (numbers[j] + i == 18) goto A18;
                sum += numbers[j];
            }
        A18:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if ((sum & 7) == 3) goto A19;
                sum -= numbers[j] + i;
            }
        A19:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if (numbers[j] > limit) goto A20;
                sum ^= numbers[j] * 20;
            }
        A20:
        return sum;
    }

    /// <summary>Each way out brings another value with it.</summary>
    public static int OtherValues(int[] numbers, int limit)
    {
        int sum = 0, way = 0;
        for (int i = 0; i < 2; i++)
        {
            for (int j = 0; j < numbers.Length; j++)
            {
                if (numbers[j] == 1)
                {
                    way = way * 2 + 1;
                    goto A1;
                }
                sum -= numbers[j] + i;
            }
            way += i + 1;
        }
        way -= 1;
        A1:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if (sum > limit)
                {
                    way = way * 2 + 2;
                    goto A2;
                }
                sum ^= numbers[j] * 2;
            }
        way -= 2;
        A2:
        for (int i = 0; i < 2; i++)
        {
            for (int j = 0; j < numbers.Length; j++)
            {
                if (numbers[j] + i == 3)
                {
                    way = way * 2 + 3;
                    goto A3;
                }
                sum += 3;
            }
            way += i + 3;
        }
        way -= 3;
        A3:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if ((sum & 7) == 4)
                {
                    way = way * 2 + 4;
                    goto A4;
                }
                sum = sum * 3 + j;
            }
        way -= 4;
        A4:
        for (int i = 0; i < 2; i++)
        {
            for (int j = 0; j < numbers.Length; j++)
            {
                if (numbers[j] > limit)
                {
                    way = way * 2 + 5;
                    goto A5;
                }
                sum -= 5 * j;
            }
            way += i + 5;
        }
        way -= 5;
        A5:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if (numbers[j] == 6)
                {
                    way = way * 2 + 6;
                    goto A6;
                }
                sum += numbers[j];
            }
        way -= 6;
        A6:
        for (int i = 0; i < 2; i++)
        {
            for (int j = 0; j < numbers.Length; j++)
            {
                if (sum > limit)
                {
                    way = way * 2 + 7;
                    goto A7;
                }
                sum -= numbers[j] + i;
            }
            way += i + 7;
        }
        way -= 7;
        A7:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if (numbers[j] + i == 8)
                {
                    way = way * 2 + 8;
                    goto A8;
                }
                sum ^= numbers[j] * 8;
            }
        way -= 8;
        A8:
        sum += way;
        return sum * 31 + way;
    }

    /// <summary>Ways out of the inner loop, out of the outer one, and the end of the outer one.</summary>
    public static int InnerAndOuter(int[] numbers, int limit)
    {
        int sum = 0;
        for (int i = 0; i < 2; i++)
        {
            if ((sum & 1) == 3) goto A1;
            for (int j = 0; j < numbers.Length; j++)
            {
                if (numbers[j] == 1) goto A1;
                sum -= numbers[j] + i;
            }
            if (sum == limit + i) break;
        }
        A1:
        for (int i = 0; i < 2; i++)
        {
            if ((sum & 2) == 3) goto A2;
            for (int j = 0; j < numbers.Length; j++)
            {
                if (sum > limit) goto A2;
                sum ^= numbers[j] * 2;
            }
            if (sum == limit + i) break;
        }
        A2:
        for (int i = 0; i < 2; i++)
        {
            if ((sum & 3) == 3) goto A3;
            for (int j = 0; j < numbers.Length; j++)
            {
                if (numbers[j] + i == 3) goto A3;
                sum += 3;
            }
            if (sum == limit + i) break;
        }
        A3:
        for (int i = 0; i < 2; i++)
        {
            if ((sum & 4) == 3) goto A4;
            for (int j = 0; j < numbers.Length; j++)
            {
                if ((sum & 7) == 4) goto A4;
                sum = sum * 3 + j;
            }
            if (sum == limit + i) break;
        }
        A4:
        for (int i = 0; i < 2; i++)
        {
            if ((sum & 5) == 3) goto A5;
            for (int j = 0; j < numbers.Length; j++)
            {
                if (numbers[j] > limit) goto A5;
                sum -= 5 * j;
            }
            if (sum == limit + i) break;
        }
        A5:
        for (int i = 0; i < 2; i++)
        {
            if ((sum & 6) == 3) goto A6;
            for (int j = 0; j < numbers.Length; j++)
            {
                if (numbers[j] == 6) goto A6;
                sum += numbers[j];
            }
            if (sum == limit + i) break;
        }
        A6:
        for (int i = 0; i < 2; i++)
        {
            if ((sum & 7) == 3) goto A7;
            for (int j = 0; j < numbers.Length; j++)
            {
                if (sum > limit) goto A7;
                sum -= numbers[j] + i;
            }
            if (sum == limit + i) break;
        }
        A7:
        for (int i = 0; i < 2; i++)
        {
            if ((sum & 8) == 3) goto A8;
            for (int j = 0; j < numbers.Length; j++)
            {
                if (numbers[j] + i == 8) goto A8;
                sum ^= numbers[j] * 8;
            }
            if (sum == limit + i) break;
        }
        A8:
        return sum;
    }

    /// <summary>From a pair of loops to what comes after the next pair.</summary>
    public static int JumpsOver(int[] numbers, int limit)
    {
        int sum = 0;
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if (numbers[j] == 1) goto A3;
                sum -= numbers[j] + i;
            }
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if (sum > limit) goto A4;
                sum ^= numbers[j] * 2;
            }
        A3:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if (numbers[j] + i == 3) goto A5;
                sum += 3;
            }
        A4:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if ((sum & 7) == 4) goto A6;
                sum = sum * 3 + j;
            }
        A5:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if (numbers[j] > limit) goto A7;
                sum -= 5 * j;
            }
        A6:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if (numbers[j] == 6) goto A8;
                sum += numbers[j];
            }
        A7:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if (sum > limit) goto A9;
                sum -= numbers[j] + i;
            }
        A8:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if (numbers[j] + i == 8) goto A10;
                sum ^= numbers[j] * 8;
            }
        A9: A10:
        return sum;
    }

    /// <summary>Some rounds end the method.</summary>
    public static int ReturnsAndThrows(int[] numbers, int limit)
    {
        int sum = 0;
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if (numbers[j] == 1) goto A1;
                if (sum == 4) return sum + i;
                sum -= numbers[j] + i;
            }
        A1:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if (sum > limit) goto A2;
                if (j == 2) return numbers[j + limit];
                sum ^= numbers[j] * 2;
            }
        A2:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if (numbers[j] + i == 3) goto A3;
                if (sum == 6) throw new InvalidOperationException();
                sum += 3;
            }
        A3:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if ((sum & 7) == 4) goto A4;
                if (sum == 7) return -j;
                sum = sum * 3 + j;
            }
        A4:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if (numbers[j] > limit) goto A5;
                if (sum == 8) return sum + i;
                sum -= 5 * j;
            }
        A5:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if (numbers[j] == 6) goto A6;
                if (j == 2) return numbers[j + limit];
                sum += numbers[j];
            }
        A6:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if (sum > limit) goto A7;
                if (sum == 10) throw new InvalidOperationException();
                sum -= numbers[j] + i;
            }
        A7:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if (numbers[j] + i == 8) goto A8;
                if (j == 2) return numbers[j + limit];
                sum ^= numbers[j] * 8;
            }
        A8:
        return sum;
    }

    /// <summary>What the loops write is what comes after them reads.</summary>
    public static int Writes(int[] numbers, int limit)
    {
        int sum = 0;
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if (numbers[j] == 1) goto A1;
                numbers[j] = numbers[j] + 1 - i;
                sum -= numbers[j] + i;
            }
        A1:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if (sum > limit) goto A2;
                numbers[j] = numbers[j] + 2 - i;
                sum ^= numbers[j] * 2;
            }
        A2:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if (numbers[j] + i == 3) goto A3;
                numbers[j] = numbers[j] + 3 - i;
                sum += 3;
            }
        A3:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if ((sum & 7) == 4) goto A4;
                numbers[j] = numbers[j] + 4 - i;
                sum = sum * 3 + j;
            }
        A4:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if (numbers[j] > limit) goto A5;
                numbers[j] = numbers[j] + 5 - i;
                sum -= 5 * j;
            }
        A5:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if (numbers[j] == 6) goto A6;
                numbers[j] = numbers[j] + 6 - i;
                sum += numbers[j];
            }
        A6:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if (sum > limit) goto A7;
                numbers[j] = numbers[j] + 7 - i;
                sum -= numbers[j] + i;
            }
        A7:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if (numbers[j] + i == 8) goto A8;
                numbers[j] = numbers[j] + 8 - i;
                sum ^= numbers[j] * 8;
            }
        A8:
        for (int j = 0; j < numbers.Length; j++) sum = sum * 3 + numbers[j];
        return sum;
    }

    /// <summary>The pairs are in a loop themselves. Some ways out go on with its next round, and some leave it too.</summary>
    public static int InALoop(int[] numbers, int limit)
    {
        int sum = 0;
        for (int round = 0; round < 3; round++)
        {
            for (int i = 0; i < 2; i++)
                for (int j = 0; j < numbers.Length; j++)
                {
                    if (numbers[j] == 1) goto A1;
                    sum -= numbers[j] + i;
                }
            A1:
            for (int i = 0; i < 2; i++)
                for (int j = 0; j < numbers.Length; j++)
                {
                    if (sum > limit) goto A2;
                    sum ^= numbers[j] * 2;
                }
            A2:
            for (int i = 0; i < 2; i++)
                for (int j = 0; j < numbers.Length; j++)
                {
                    if (numbers[j] + i == 3) goto A3;
                    sum += 3;
                }
            A3:
            for (int i = 0; i < 2; i++)
                for (int j = 0; j < numbers.Length; j++)
                {
                    if ((sum & 7) == 4) goto Next;
                    sum = sum * 3 + j;
                }
            for (int i = 0; i < 2; i++)
                for (int j = 0; j < numbers.Length; j++)
                {
                    if (numbers[j] > limit) goto A5;
                    sum -= 5 * j;
                }
            A5:
            for (int i = 0; i < 2; i++)
                for (int j = 0; j < numbers.Length; j++)
                {
                    if (numbers[j] == 6) goto Out;
                    sum += numbers[j];
                }
            for (int i = 0; i < 2; i++)
                for (int j = 0; j < numbers.Length; j++)
                {
                    if (sum > limit) goto A7;
                    sum -= numbers[j] + i;
                }
            A7:
            for (int i = 0; i < 2; i++)
                for (int j = 0; j < numbers.Length; j++)
                {
                    if (numbers[j] + i == 8) goto A8;
                    sum ^= numbers[j] * 8;
                }
            A8:
            sum += round;
            Next: sum ^= 5;
        }
        Out:
        return sum;
    }

    /// <summary>Which array comes next depends on the way out.</summary>
    public static int OtherArrays(int[] numbers, int limit)
    {
        int[] other = new int[3], used = other;
        int sum = 0;
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if (numbers[j] == 1)
                {
                    used = numbers;
                    goto A1;
                }
                sum -= numbers[j] + i;
            }
        A1:
        if (used.Length > 1) used[1] = sum;
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if (sum > limit)
                {
                    used = other;
                    goto A2;
                }
                sum ^= numbers[j] * 2;
            }
        A2:
        if (used.Length > 2) used[2] = sum;
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if (numbers[j] + i == 3)
                {
                    used = numbers;
                    goto A3;
                }
                sum += 3;
            }
        A3:
        if (used.Length > 0) used[0] = sum;
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if ((sum & 7) == 4)
                {
                    used = other;
                    goto A4;
                }
                sum = sum * 3 + j;
            }
        A4:
        if (used.Length > 1) used[1] = sum;
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if (numbers[j] > limit)
                {
                    used = numbers;
                    goto A5;
                }
                sum -= 5 * j;
            }
        A5:
        if (used.Length > 2) used[2] = sum;
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if (numbers[j] == 6)
                {
                    used = other;
                    goto A6;
                }
                sum += numbers[j];
            }
        A6:
        if (used.Length > 0) used[0] = sum;
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
            {
                if (sum > limit)
                {
                    used = numbers;
                    goto A7;
                }
                sum -= numbers[j] + i;
            }
        A7:
        if (used.Length > 1) used[1] = sum;
        return sum + used.Length + other[0];
    }

    /// <summary>Ways out that know whether there is an array, and one that does not.</summary>
    public static int MaybeNone(int[]? numbers, int limit)
    {
        int sum = 0;
        for (int i = 0; i < 3; i++)
            for (int j = 0; j < 3; j++)
            {
                if (numbers == null && i + j == 1) goto A1;
                if (numbers != null && j < numbers.Length && numbers[j] == 1) goto A1;
                sum += i * j + 1;
            }
        A1:
        for (int i = 0; i < 3; i++)
            for (int j = 0; j < 3; j++)
            {
                if (numbers == null && i + j == 2) goto A2;
                if (numbers != null && j < numbers.Length && numbers[j] == 2) goto A2;
                sum += i * j + 2;
            }
        A2:
        for (int i = 0; i < 3; i++)
            for (int j = 0; j < 3; j++)
            {
                if (numbers == null && i + j == 3) goto A3;
                if (numbers != null && j < numbers.Length && numbers[j] == 3) goto A3;
                sum += i * j + 3;
            }
        A3:
        for (int i = 0; i < 3; i++)
            for (int j = 0; j < 3; j++)
            {
                if (numbers == null && i + j == 0) goto A4;
                if (numbers != null && j < numbers.Length && numbers[j] == 4) goto A4;
                sum += i * j + 4;
            }
        A4:
        for (int i = 0; i < 3; i++)
            for (int j = 0; j < 3; j++)
            {
                if (numbers == null && i + j == 1) goto A5;
                if (numbers != null && j < numbers.Length && numbers[j] == 5) goto A5;
                sum += i * j + 5;
            }
        A5:
        for (int i = 0; i < 3; i++)
            for (int j = 0; j < 3; j++)
            {
                if (numbers == null && i + j == 2) goto A6;
                if (numbers != null && j < numbers.Length && numbers[j] == 6) goto A6;
                sum += i * j + 6;
            }
        A6:
        for (int i = 0; i < 3; i++)
            for (int j = 0; j < 3; j++)
            {
                if (numbers == null && i + j == 3) goto A7;
                if (numbers != null && j < numbers.Length && numbers[j] == 7) goto A7;
                sum += i * j + 7;
            }
        A7:
        for (int i = 0; i < 3; i++)
            for (int j = 0; j < 3; j++)
            {
                if (numbers == null && i + j == 0) goto A8;
                if (numbers != null && j < numbers.Length && numbers[j] == 8) goto A8;
                sum += i * j + 8;
            }
        A8:
        return numbers == null ? -sum : sum + numbers.Length;
    }

    /// <summary>Loops three deep, left from each depth.</summary>
    public static int ThreeDeep(int[] numbers, int limit)
    {
        int sum = 0;
        for (int h = 0; h < 2; h++)
            for (int i = 0; i < 2; i++)
            {
                if (sum == limit - 1) goto A1;
                for (int j = 0; j < numbers.Length; j++)
                {
                    if (numbers[j] == 1) goto A1;
                    sum -= numbers[j] + i;
                    if (sum == h) break;
                }
            }
        A1:
        for (int h = 0; h < 2; h++)
            for (int i = 0; i < 2; i++)
            {
                if (sum == limit - 2) goto A2;
                for (int j = 0; j < numbers.Length; j++)
                {
                    if (sum > limit) goto A2;
                    sum ^= numbers[j] * 2;
                    if (sum == h) break;
                }
            }
        A2:
        for (int h = 0; h < 2; h++)
            for (int i = 0; i < 2; i++)
            {
                if (sum == limit - 3) goto A3;
                for (int j = 0; j < numbers.Length; j++)
                {
                    if (numbers[j] + i == 3) goto A3;
                    sum += 3;
                    if (sum == h) break;
                }
            }
        A3:
        for (int h = 0; h < 2; h++)
            for (int i = 0; i < 2; i++)
            {
                if (sum == limit - 4) goto A4;
                for (int j = 0; j < numbers.Length; j++)
                {
                    if ((sum & 7) == 4) goto A4;
                    sum = sum * 3 + j;
                    if (sum == h) break;
                }
            }
        A4:
        for (int h = 0; h < 2; h++)
            for (int i = 0; i < 2; i++)
            {
                if (sum == limit - 5) goto A5;
                for (int j = 0; j < numbers.Length; j++)
                {
                    if (numbers[j] > limit) goto A5;
                    sum -= 5 * j;
                    if (sum == h) break;
                }
            }
        A5:
        for (int h = 0; h < 2; h++)
            for (int i = 0; i < 2; i++)
            {
                if (sum == limit - 6) goto A6;
                for (int j = 0; j < numbers.Length; j++)
                {
                    if (numbers[j] == 6) goto A6;
                    sum += numbers[j];
                    if (sum == h) break;
                }
            }
        A6:
        return sum;
    }

    /// <summary>A condition before each pair may leave it out, as code that was translated from C does.</summary>
    public static long WithConditions(int[] numbers, int limit)
    {
        long sum = 0;
        if ((limit & 2) != 0)
            for (int i = 0; i < 2; i++)
                for (int j = 0; j < numbers.Length; j++)
                {
                    if (numbers[j] == 1) goto A1;
                    sum -= numbers[j] + i;
                }
        A1:
        if ((limit & 4) != 0)
            for (int i = 0; i < 2; i++)
                for (int j = 0; j < numbers.Length; j++)
                {
                    if (sum > limit) goto A2;
                    sum ^= numbers[j] * 2;
                }
        A2:
        if ((limit & 8) != 0)
            for (int i = 0; i < 2; i++)
                for (int j = 0; j < numbers.Length; j++)
                {
                    if (numbers[j] + i == 3) goto A3;
                    sum += 3;
                }
        A3:
        if ((limit & 1) != 0)
            for (int i = 0; i < 2; i++)
                for (int j = 0; j < numbers.Length; j++)
                {
                    if ((sum & 7) == 4) goto A4;
                    sum = sum * 3 + j;
                }
        A4:
        if ((limit & 2) != 0)
            for (int i = 0; i < 2; i++)
                for (int j = 0; j < numbers.Length; j++)
                {
                    if (numbers[j] > limit) goto A5;
                    sum -= 5 * j;
                }
        A5:
        if ((limit & 4) != 0)
            for (int i = 0; i < 2; i++)
                for (int j = 0; j < numbers.Length; j++)
                {
                    if (numbers[j] == 6) goto A6;
                    sum += numbers[j];
                }
        A6:
        if ((limit & 8) != 0)
            for (int i = 0; i < 2; i++)
                for (int j = 0; j < numbers.Length; j++)
                {
                    if (sum > limit) goto A7;
                    sum -= numbers[j] + i;
                }
        A7:
        if ((limit & 1) != 0)
            for (int i = 0; i < 2; i++)
                for (int j = 0; j < numbers.Length; j++)
                {
                    if (numbers[j] + i == 8) goto A8;
                    sum ^= numbers[j] * 8;
                }
        A8:
        return sum;
    }

    /// <summary>What comes after a pair of loops meets another branch.</summary>
    public static int InBranches(int[] numbers, int limit)
    {
        int sum = 0;
        if ((limit & 2) != 0)
        {
            for (int i = 0; i < 2; i++)
                for (int j = 0; j < numbers.Length; j++)
                {
                    if (numbers[j] == 1) goto A1;
                    sum -= numbers[j] + i;
                }
            sum ^= 1;
            A1:
            sum -= limit;
        }
        else
        {
            sum += 1;
        }
        if ((limit & 4) != 0)
        {
            for (int i = 0; i < 2; i++)
                for (int j = 0; j < numbers.Length; j++)
                {
                    if (sum > limit) goto A2;
                    sum ^= numbers[j] * 2;
                }
            sum ^= 2;
            A2:
            sum -= limit;
        }
        else
        {
            sum += 2;
        }
        if ((limit & 8) != 0)
        {
            for (int i = 0; i < 2; i++)
                for (int j = 0; j < numbers.Length; j++)
                {
                    if (numbers[j] + i == 3) goto A3;
                    sum += 3;
                }
            sum ^= 3;
            A3:
            sum -= limit;
        }
        else
        {
            sum += 3;
        }
        if ((limit & 1) != 0)
        {
            for (int i = 0; i < 2; i++)
                for (int j = 0; j < numbers.Length; j++)
                {
                    if ((sum & 7) == 4) goto A4;
                    sum = sum * 3 + j;
                }
            sum ^= 4;
            A4:
            sum -= limit;
        }
        else
        {
            sum += 4;
        }
        if ((limit & 2) != 0)
        {
            for (int i = 0; i < 2; i++)
                for (int j = 0; j < numbers.Length; j++)
                {
                    if (numbers[j] > limit) goto A5;
                    sum -= 5 * j;
                }
            sum ^= 5;
            A5:
            sum -= limit;
        }
        else
        {
            sum += 5;
        }
        if ((limit & 4) != 0)
        {
            for (int i = 0; i < 2; i++)
                for (int j = 0; j < numbers.Length; j++)
                {
                    if (numbers[j] == 6) goto A6;
                    sum += numbers[j];
                }
            sum ^= 6;
            A6:
            sum -= limit;
        }
        else
        {
            sum += 6;
        }
        if ((limit & 8) != 0)
        {
            for (int i = 0; i < 2; i++)
                for (int j = 0; j < numbers.Length; j++)
                {
                    if (sum > limit) goto A7;
                    sum -= numbers[j] + i;
                }
            sum ^= 7;
            A7:
            sum -= limit;
        }
        else
        {
            sum += 7;
        }
        if ((limit & 1) != 0)
        {
            for (int i = 0; i < 2; i++)
                for (int j = 0; j < numbers.Length; j++)
                {
                    if (numbers[j] + i == 0) goto A8;
                    sum ^= numbers[j] * 8;
                }
            sum ^= 8;
            A8:
            sum -= limit;
        }
        else
        {
            sum += 8;
        }
        return sum;
    }

    /// <summary>What is thrown in a pair is caught around all of them.</summary>
    public static int Caught(int[] numbers, int limit)
    {
        int sum = 0;
        try
        {
            for (int i = 0; i < 2; i++)
                for (int j = 0; j < numbers.Length; j++)
                {
                    if (numbers[j + (limit & 1)] == 1) goto A1;
                    sum -= numbers[j] + i;
                }
            A1:
            for (int i = 0; i < 2; i++)
                for (int j = 0; j < numbers.Length; j++)
                {
                    if (numbers[j + (limit & 1)] == 2) goto A2;
                    sum ^= numbers[j] * 2;
                }
            A2:
            for (int i = 0; i < 2; i++)
                for (int j = 0; j < numbers.Length; j++)
                {
                    if (numbers[j + (limit & 1)] == 3) goto A3;
                    sum += 3;
                }
            A3:
            for (int i = 0; i < 2; i++)
                for (int j = 0; j < numbers.Length; j++)
                {
                    if (numbers[j + (limit & 1)] == 4) goto A4;
                    sum = sum * 3 + j;
                }
            A4:
            for (int i = 0; i < 2; i++)
                for (int j = 0; j < numbers.Length; j++)
                {
                    if (numbers[j + (limit & 1)] == 5) goto A5;
                    sum -= 5 * j;
                }
            A5:
            for (int i = 0; i < 2; i++)
                for (int j = 0; j < numbers.Length; j++)
                {
                    if (numbers[j + (limit & 1)] == 6) goto A6;
                    sum += numbers[j];
                }
            A6:
            for (int i = 0; i < 2; i++)
                for (int j = 0; j < numbers.Length; j++)
                {
                    if (numbers[j + (limit & 1)] == 7) goto A7;
                    sum -= numbers[j] + i;
                }
            A7:
            sum++;
        }
        catch (IndexOutOfRangeException)
        {
            sum = -sum;
        }
        return sum;
    }
}

/// <summary>An object with a field that is only read and may be null, and one that some rounds write.</summary>
public sealed class MarkCounter(int[]? marks)
{
    private readonly int[]? _marks = marks;
    private int _count;

    public int Count(int number)
    {
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < _marks!.Length; j++)
            {
                if (_marks[j] == number + 1) goto A1;
                _count += j;
            }
        A1:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < _marks!.Length; j++)
            {
                if (_marks[j] == number + 2) goto A2;
                number ^= _marks[j] + i;
            }
        A2:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < _marks!.Length; j++)
            {
                if (_marks[j] == number + 3) goto A3;
                _count += j;
            }
        A3:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < _marks!.Length; j++)
            {
                if (_marks[j] == number + 4) goto A4;
                number ^= _marks[j] + i;
            }
        A4:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < _marks!.Length; j++)
            {
                if (_marks[j] == number + 5) goto A5;
                _count += j;
            }
        A5:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < _marks!.Length; j++)
            {
                if (_marks[j] == number + 6) goto A6;
                number ^= _marks[j] + i;
            }
        A6:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < _marks!.Length; j++)
            {
                if (_marks[j] == number + 7) goto A7;
                _count += j;
            }
        A7:
        return number + _count;
    }

    /// <summary>The same for an object that nothing changes.</summary>
    public int Walk(int number)
    {
        if (_marks == null) return -1;
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < _marks!.Length; j++)
            {
                if (_marks[j] == number + 1) goto A1;
                number += j;
            }
        A1:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < _marks!.Length; j++)
            {
                if (_marks[j] == number + 2) goto A2;
                number ^= _marks[j] + i;
            }
        A2:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < _marks!.Length; j++)
            {
                if (_marks[j] == number + 3) goto A3;
                number += j;
            }
        A3:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < _marks!.Length; j++)
            {
                if (_marks[j] == number + 4) goto A4;
                number ^= _marks[j] + i;
            }
        A4:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < _marks!.Length; j++)
            {
                if (_marks[j] == number + 5) goto A5;
                number += j;
            }
        A5:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < _marks!.Length; j++)
            {
                if (_marks[j] == number + 6) goto A6;
                number ^= _marks[j] + i;
            }
        A6:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < _marks!.Length; j++)
            {
                if (_marks[j] == number + 7) goto A7;
                number += j;
            }
        A7:
        return number + _marks.Length;
    }
}

/// <summary>An object with a field for another one that has no fields.</summary>
public sealed class Locked
{
    private readonly Key _key = new();
    private int _count;

    public Locked(int count) => _count = count;

    public int Sum(int[] numbers)
    {
        int sum = _count;
        for (int i = 0; i < numbers.Length; i++) sum += numbers[i];
        return sum;
    }

    public void Add(int[] numbers)
    {
        for (int i = 0; i < numbers.Length; i++) _count += numbers[i];
    }

    public Key Shown() => _key;

    public sealed class Key;
}

/// <summary>What has no model.</summary>
public static class RefusedLoopNests
{
    /// <summary>After each pair another variable may have an exception. That is one way more for every way that there was.</summary>
    public static int EachWithAnotherException(int[] numbers)
    {
        Exception? problem1 = null, problem2 = null, problem3 = null, problem4 = null, problem5 = null, problem6 = null, problem7 = null, problem8 = null, problem9 = null, problem10 = null, problem11 = null, problem12 = null;
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
                if (numbers[j] == i + 1)
                {
                    problem1 = new InvalidOperationException();
                    goto A1;
                }
        A1:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
                if (numbers[j] == i + 2)
                {
                    problem2 = new InvalidOperationException();
                    goto A2;
                }
        A2:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
                if (numbers[j] == i + 3)
                {
                    problem3 = new InvalidOperationException();
                    goto A3;
                }
        A3:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
                if (numbers[j] == i + 4)
                {
                    problem4 = new InvalidOperationException();
                    goto A4;
                }
        A4:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
                if (numbers[j] == i + 5)
                {
                    problem5 = new InvalidOperationException();
                    goto A5;
                }
        A5:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
                if (numbers[j] == i + 6)
                {
                    problem6 = new InvalidOperationException();
                    goto A6;
                }
        A6:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
                if (numbers[j] == i + 7)
                {
                    problem7 = new InvalidOperationException();
                    goto A7;
                }
        A7:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
                if (numbers[j] == i + 8)
                {
                    problem8 = new InvalidOperationException();
                    goto A8;
                }
        A8:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
                if (numbers[j] == i + 9)
                {
                    problem9 = new InvalidOperationException();
                    goto A9;
                }
        A9:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
                if (numbers[j] == i + 10)
                {
                    problem10 = new InvalidOperationException();
                    goto A10;
                }
        A10:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
                if (numbers[j] == i + 11)
                {
                    problem11 = new InvalidOperationException();
                    goto A11;
                }
        A11:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < numbers.Length; j++)
                if (numbers[j] == i + 12)
                {
                    problem12 = new InvalidOperationException();
                    goto A12;
                }
        A12:
        if (problem1 != null) throw problem1;
        if (problem2 != null) throw problem2;
        if (problem3 != null) throw problem3;
        if (problem4 != null) throw problem4;
        if (problem5 != null) throw problem5;
        if (problem6 != null) throw problem6;
        if (problem7 != null) throw problem7;
        if (problem8 != null) throw problem8;
        if (problem9 != null) throw problem9;
        if (problem10 != null) throw problem10;
        if (problem11 != null) throw problem11;
        if (problem12 != null) throw problem12;
        return numbers.Length;
    }

    public static int CallsItselfAfterThem(int number)
    {
        if (number <= 0) return 0;
        int sum = 0;
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < number; j++)
            {
                if ((sum ^ j) == i + 1) goto A1;
                sum += j;
            }
        A1:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < number; j++)
            {
                if ((sum ^ j) == i + 2) goto A2;
                sum += j;
            }
        A2:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < number; j++)
            {
                if ((sum ^ j) == i + 3) goto A3;
                sum += j;
            }
        A3:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < number; j++)
            {
                if ((sum ^ j) == i + 4) goto A4;
                sum += j;
            }
        A4:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < number; j++)
            {
                if ((sum ^ j) == i + 5) goto A5;
                sum += j;
            }
        A5:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < number; j++)
            {
                if ((sum ^ j) == i + 6) goto A6;
                sum += j;
            }
        A6:
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < number; j++)
            {
                if ((sum ^ j) == i + 7) goto A7;
                sum += j;
            }
        A7:
        return sum + CallsItselfAfterThem(number - 1);
    }
}

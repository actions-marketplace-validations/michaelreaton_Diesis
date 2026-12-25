// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_V5
using System;
using System.Numerics;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using System.Runtime.Intrinsics;
using System.Runtime.Intrinsics.X86;
using System.Threading;

namespace Diesis;

/// <summary>
/// Names every loaded term by the first one that differs from it only by an order-preserving
/// renaming of loose variables, in one pass over the terms.
/// </summary>
/// <remarks>
/// <para>
/// A term's word holds its representative in the low half and, in the high half, one bit for
/// each loose variable it reads. A closed term is its own representative. The top bit says that
/// the word does not hold the variables: the term, or a part of it, reads one past the thirtieth.
/// The top bit of the low half is set in the word of a representative that a later term is named by.
/// </para>
/// <para>
/// A term with the top bit is looked at again after those before it. If all its parts have
/// names and it reads no more than 63 variables, it gets one too: <see cref="WideNames"/> holds its
/// exact variables and its representative, and the low half of its word says where. It is compared
/// by the same rule as any other term, with the others in their places and with the wide ones in a
/// smaller table, so it meets the copies of it that read near variables only. It is not compared
/// with an earlier term whose variables fill more words than its own do. That costs more than it
/// finds, and the later term then has a name of its own. About all other terms with the top bit
/// nothing is claimed.
/// </para>
/// <para>
/// The high half is <see cref="ExprArena.SupportMask"/> of the term in every word, also in one
/// that claims nothing, so the arena needs no other copy of the masks. It is there before the
/// term gets its name: the reader works it out with the term, or <see cref="Supports"/> does.
/// Naming a term writes the low half only. So while one thread enters terms and another names
/// those before them, each half has one writer, and the reader never looks at a low one. A third
/// thread names the wide terms that the second has passed. It writes their low halves and, in the
/// words of other representatives, only a bit that the second one would set there as well.
/// </para>
/// <para>
/// Two parts of a term are described by their representatives and by the ranks of their
/// variables among those of the whole term. One bit extract makes both at once, because the
/// extraction mask keeps the representative as it is and leaves out the bit above it. Terms get
/// one representative only where all of this, and every other field, is equal. By induction such
/// terms are equal up to a renaming that keeps the order, so with the same captured values, taken
/// in order, they are the same term.
/// </para>
/// <para>
/// The name written at a binder is not compared, as it is not part of a term's identity in
/// <see cref="ExprArena"/> either: no rule reads it, and which variable is meant is said by an
/// index alone. The binder annotation is compared, because it is part of that identity.
/// </para>
/// <para>
/// Where a term is looked for depends on the representatives of its parts alone, so a place that
/// is still free says without another look that no earlier term has this one's parts. That is so
/// for most new terms. A place that is taken holds a term and nothing else, and the two are
/// compared. With fewer places than terms, which only the largest files have, the table holds
/// hashes over all that is compared as well.
/// </para>
/// <para>
/// No entry gives way to another. If one did, the next copy of its term would get a name of its
/// own, and every term above the two would be split in two as well. That adds up over a large
/// file until the names do more harm than good.
/// </para>
/// <para>
/// Children precede their parents in the loaded array, so each word is made before it is read.
/// </para>
/// </remarks>
internal static class ShapeNumbers
{
    /// <summary>Set in the word of a term whose variables it does not hold. Alone it claims nothing.</summary>
    internal const ulong Unknown = 1UL << 63;

    /// <summary>The bit of variable zero. The word of a closed term is below it.</summary>
    internal const ulong Support = 1UL << 32;

    /// <summary>Set in the word of a term that a later one is named by.</summary>
    internal const uint Repeated = 1U << 31;

    // The bits of a representative. No term has the last of these ids, which stands for a bare
    // variable: an array holds fewer elements.
    internal const uint Name = Repeated - 1;

    // Past so many slots in a row a term names itself. Random hashes never come near it with a
    // table that has more slots than entries. A file made to collide costs no more than this.
    private const int MostSteps = 64;

    private const int MostSlots = 1 << 28;

    // Term zero has no parts and is never entered, so it marks an empty slot.
    private struct Slot
    {
        internal uint Term, Hash;
    }

    internal static int SlotsFor(int terms) => (int)Math.Min(BitOperations.RoundUpToPowerOf2((uint)terms), MostSlots);

    internal static bool IsSupported => Bmi2.X64.IsSupported && Sse42.X64.IsSupported;

    /// <summary>The most that <see cref="Number"/> holds at once, for so many terms.</summary>
    /// <remarks>But for the names of wide terms, which take room as they come. Without it they get none.</remarks>
    internal static long BytesFor(int terms) => ((long)terms + SlotsFor(terms) + MostSteps) * sizeof(ulong) + SlotsFor(terms);

    // Where the terms named so far are found again: two places for each slot asked for, or slots
    // with hashes where there are fewer than terms. Both take the same memory.
    private sealed class Known
    {
        internal readonly Slot[] Slots = [];
        internal readonly uint[] Places = [];
        internal readonly int Count;

        // The names of the terms past the thirtieth variable, and the places of those that are the
        // first ones of their kind. There are far fewer than other terms.
        internal readonly WideNames Wide = new();
        internal uint[] WidePlaces = [];

        internal Known(int terms, int slots)
        {
            if (slots >= terms && slots <= MostSlots)
            {
                Count = Math.Max(slots * 2, 2);
                Places = LargePages.Allocate<uint>(Count);
                return;
            }
            Count = slots;
            // A search goes on past the slot its hash chooses without turning back at the end.
            Slots = LargePages.Allocate<Slot>(slots + MostSteps);
        }

        internal void Discard()
        {
            LargePages.Discard(WidePlaces);
            if (Places.Length != 0) LargePages.Discard(Places);
            else LargePages.Discard(Slots);
        }
    }

    /// <summary>One word for each term. Needs <see cref="IsSupported"/>.</summary>
    [MethodImpl(MethodImplOptions.NoInlining)]
    internal static ulong[] Number(ReadOnlySpan<Node> terms, int slotCount = 0)
        => Number(terms, [], 0, slotCount != 0 ? slotCount : SlotsFor(terms.Length));

    /// <summary>
    /// The same where the supports of the first terms are in the words given, which are used
    /// for the result if there are as many as terms.
    /// </summary>
    internal static ulong[] Number(ReadOnlySpan<Node> terms, ulong[] words, int supported, int slotCount)
    {
        return Number(terms, words, supported, slotCount, out _);
    }

    internal static ulong[] Number(ReadOnlySpan<Node> terms, ulong[] words, int supported, int slotCount, out WideNames wide)
    {
        ulong[] numbers = words.Length == terms.Length ? words : Moved(terms.Length, words, supported);
        var known = new Known(terms.Length, slotCount);
        Supports(terms, Math.Min(supported, terms.Length), numbers);
        FillBlocks(terms, 0, numbers, known);
        known.Discard();
        wide = known.Wide;
        return numbers;
    }

    // The names of all terms from the one given on. The terms past the thirtieth variable follow block
    // by block, while the others are near at hand. The names would be the same in any other order.
    private static void FillBlocks(ReadOnlySpan<Node> terms, int from, ulong[] numbers, Known known)
    {
        while (from < terms.Length)
        {
            int to = (int)Math.Min((long)from + Block, terms.Length);
            Fill(terms[..to], from, numbers, known);
            NameWide(terms[..to], from, numbers, known);
            from = to;
        }
    }

    // Room for so many words, with those of the first terms. The old ones stay as they are.
    private static ulong[] Moved(int terms, ulong[] words, int supported)
    {
        ulong[] numbers = LargePages.AllocateUninitialized<ulong>(terms);
        words.AsSpan(0, Math.Min(supported, terms)).CopyTo(numbers);
        return numbers;
    }

    /// <summary>
    /// Writes the high halves of the words of all terms from the one given on. Those before it
    /// have theirs. The rule is the one by which the arena derives the support of a new term.
    /// </summary>
    /// <remarks>
    /// Every term that was entered has earlier parts only. What has not is no term but what was
    /// in the storage before: its parts are not looked at, and nothing is claimed about it.
    /// </remarks>
    internal static void Supports(ReadOnlySpan<Node> terms, int from, ulong[] words)
    {
        for (int id = from; id < terms.Length; id++)
        {
            ref readonly Node node = ref terms[id];
            uint support = !PartsAreEarlier(in node, (uint)id) ? ExprArena.SupportWideBit : node.Tag switch
            {
                ExprKind.BVar => node.A < 31 ? 1u << (int)node.A : ExprArena.SupportWideBit,
                ExprKind.App => SupportOf(words, node.A) | SupportOf(words, node.B),
                ExprKind.Lam or ExprKind.ForallE => SupportOf(words, node.A) | Under(terms, words, node.B),
                ExprKind.LetE => SupportOf(words, node.A) | SupportOf(words, node.B) | Under(terms, words, node.C),
                ExprKind.Proj => SupportOf(words, node.C),
                _ => 0u,
            };
            HighHalf(ref words[id]) = support;
        }
    }

    private static bool PartsAreEarlier(ref readonly Node node, uint id) => node.Tag switch
    {
        ExprKind.App or ExprKind.Lam or ExprKind.ForallE => Math.Max(node.A, node.B) < id,
        ExprKind.LetE => Math.Max(Math.Max(node.A, node.B), node.C) < id,
        ExprKind.Proj => node.C < id,
        _ => true,
    };

    private static uint SupportOf(ulong[] words, uint term) => HighHalf(ref words[term]);

    // A body without any but its own variable adds nothing, whatever lies deep inside it.
    private static uint Under(ReadOnlySpan<Node> terms, ulong[] words, uint body)
        => terms[(int)body].LooseBVars <= 1 ? 0 : ExprArena.ShiftSupportUnder(SupportOf(words, body));

    // Another thread may be writing the other half.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static ref uint HighHalf(ref ulong word) => ref Unsafe.Add(ref Unsafe.As<ulong, uint>(ref word), 1);

    // The names of all terms from the one given on. Those before it have theirs.
    private static void Fill(ReadOnlySpan<Node> terms, int from, ulong[] numbers, Known known)
    {
        ArgumentOutOfRangeException.ThrowIfGreaterThan(terms.Length, numbers.Length);
        if (from >= terms.Length) return;
        ref Node nodes = ref MemoryMarshal.GetReference(terms);
        var extent = new Extent
        {
            Count = terms.Length,
            Nodes = ref Unsafe.As<Node, uint>(ref nodes),
            Chosen = ((ulong)known.Count - 1) * 8,
            LastPlace = (uint)known.Count - 1,
            LastOfLater = (uint)known.Count - 1,
        };
        ref ulong words = ref MemoryMarshal.GetArrayDataReference(numbers);
        if (known.Places.Length != 0) FillPlaces(ref extent.Nodes, from, ref words, ref MemoryMarshal.GetArrayDataReference(known.Places), ref extent);
        else Fill(ref extent.Nodes, from, ref words, ref MemoryMarshal.GetArrayDataReference(known.Slots), ref extent);
    }

    // What the loop over the terms needs once a term or less. Behind one reference they take
    // one register, and there are not enough for each to have its own.
    private ref struct Extent
    {
        // The first term, as five words a term.
        internal ref uint Nodes;
        internal nint Count;
        // The bits of a hash that choose a slot.
        internal ulong Chosen;
        // One less than the number of places, a power of two of at most 2^29.
        internal uint LastPlace;
        // The same again for the second and later places of a term. Most terms ask for one, and
        // then the compiler need not keep the mask in a register that it has to load first.
        internal uint LastOfLater;
    }

    /// <summary>
    /// Numbers the terms of a file on a thread of its own while the file is still being read.
    /// </summary>
    /// <remarks>
    /// One thread goes through the terms in their order, whichever thread that is at the time,
    /// so the words are those that <see cref="Number"/> gives with as many slots. A second one
    /// follows it and names the terms past the thirtieth variable. The first never looks at what the
    /// second writes, but for the mark of a repeated term, which both only set, and the second never
    /// at a term that comes after the one it names. The reader
    /// says how many terms are complete, with their supports, a block at a time. It never writes
    /// to those again, and before <see cref="Stop"/> has returned nothing else reads their names.
    /// </remarks>
    internal sealed class Follower
    {
        private readonly Node[] _terms;
        private readonly ulong[] _numbers;
        private readonly Known _known;
        private readonly object _news = new();
        private readonly Thread _thread;
        private readonly Thread? _wideThread;
        private int _complete;
        private int _numbered;
        private int _wideNumbered;
        private volatile bool _stop;

        /// <summary>How many slots the table has.</summary>
        internal int Slots { get; }

        /// <summary>Starts with the storage that the reader is about to fill.</summary>
        internal Follower(Node[] terms, ulong[] words)
        {
            ArgumentOutOfRangeException.ThrowIfNotEqual(words.Length, terms.Length);
            Slots = SlotsFor(terms.Length);
            _terms = terms;
            _numbers = words;
            _known = new Known(terms.Length, Slots);
            _thread = new Thread(Follow) { IsBackground = true, Name = "Diesis term numbers" };
            _thread.Start();
            // Without a second thread its work is left for the end.
            var wide = new Thread(FollowWide) { IsBackground = true, Name = "Diesis wide term numbers" };
            try { wide.Start(); }
            catch (Exception e) when (e is OutOfMemoryException or ThreadStartException) { return; }
            _wideThread = wide;
        }

        /// <summary>
        /// Says that so many terms are written for good. Those past the storage given are left.
        /// </summary>
        internal void Completed(int terms)
        {
            lock (_news)
            {
                _complete = Math.Min(terms, _terms.Length);
                Monitor.PulseAll(_news);
            }
        }

        private void Follow()
        {
            while (true)
            {
                int complete;
                lock (_news)
                {
                    while (_complete - _numbered < Block && !_stop) Monitor.Wait(_news);
                    complete = _complete;
                }
                if (_stop) return;
                while (complete - _numbered >= Block && !_stop)
                {
                    int to = _numbered + Block;
                    Fill(_terms.AsSpan(0, to), _numbered, _numbers, _known);
                    lock (_news)
                    {
                        _numbered = to;
                        Monitor.PulseAll(_news);
                    }
                }
            }
        }

        private void FollowWide()
        {
            while (true)
            {
                int to;
                lock (_news)
                {
                    while (_numbered == _wideNumbered && !_stop) Monitor.Wait(_news);
                    if (_stop) return;
                    to = Math.Min(_numbered, _wideNumbered + Block);
                }
                NameWide(_terms.AsSpan(0, to), _wideNumbered, _numbers, _known);
                _wideNumbered = to;
            }
        }

        /// <summary>Returns once the threads have ended. The storage may be moved after that.</summary>
        internal void Stop()
        {
            lock (_news)
            {
                _stop = true;
                Monitor.PulseAll(_news);
            }
            _thread.Join();
            _wideThread?.Join();
        }

        /// <summary>After <see cref="Stop"/>: numbers the rest of the terms, wherever they are now.</summary>
        /// <remarks>
        /// So many of them have their supports. The array may go on past the last term, with words
        /// that claim nothing.
        /// </remarks>
        internal ulong[] Finish(ReadOnlySpan<Node> terms, int supported, out WideNames wide)
        {
            ulong[] numbers = _numbers;
            if (terms.Length <= numbers.Length && numbers.Length - terms.Length <= terms.Length / 8)
            {
                numbers.AsSpan(terms.Length).Fill(Unknown);
            }
            else
            {
                numbers = Moved(terms.Length, _numbers, supported);
            }
            Supports(terms, Math.Min(supported, terms.Length), numbers);
            NameWide(terms[.._numbered], _wideNumbered, numbers, _known);
            FillBlocks(terms, _numbered, numbers, _known);
            _known.Discard();
            wide = _known.Wide;
            return numbers;
        }
    }

    // How many terms are numbered at a time.
    private const int Block = 1 << 15;

    // The most places in a row that a wide term looks at, in each of the two tables. Few need more than
    // one, and to find a copy further on costs more than it saves.
    private const int WideSteps = 16;

    /// <summary>
    /// The exact variables and the representative of a term whose word has <see cref="Unknown"/>. The low
    /// half of the word is <see cref="Named"/> and the place of this, with <see cref="Repeated"/> if
    /// another term has the same representative.
    /// </summary>
    internal struct WideName
    {
        internal ulong Support;
        internal uint Name;
        // Where the words of the set begin if one is not enough. Then Support has every bit. A set of
        // just these 64 variables lies there as well, so every bit never stands for itself.
        internal uint Far;
    }

    /// <summary>The names of the terms past the thirtieth variable, and the sets of those past the 64th.</summary>
    /// <remarks>Entry zero stands for no name. It has every variable, so it is like no term that is compared with it.</remarks>
    internal sealed class WideNames
    {
        internal static readonly WideNames None = new();
        internal WideName[] Entries = [];
        internal ulong[] Far = [];
        internal int Count = 1, FarCount = 1;
        // Set when there was no memory for more of them. The terms after that get no name.
        internal bool Closed;
        internal long Bytes => Entries.Length * 16L + Far.Length * 8L;
    }

    /// <summary>Set in the low half of the word of a wide term that has been looked at. Files with so many
    /// terms that an id could have this bit get no such names.</summary>
    internal const uint Named = 1U << 30;

    private const uint WidePlace = Named - 1;

    // Room for a block more. Without it nothing is lost but time. The first room is for half as many
    // names as there are places to find them by, which a large file nearly needs: pages that nothing
    // is written to take no memory, and each step on the way there copied all that was written so far.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static bool GrowWide(WideNames wide, int places)
    {
        // After a block without names no later term may get one: its parts would point to no entry.
        if (wide.Closed) return false;
        WideName[]? next = null;
        long least = Math.Max(4L * Block, wide.Entries.Length * 2L);
        if (wide.Entries.Length == 0 && places / 2 > least) next = RoomFor(places / 2);
        next ??= RoomFor((int)Math.Min(Array.MaxLength, least));
        if (next is null) { wide.Closed = true; return false; }
        wide.Entries.AsSpan(0, Math.Min(wide.Count, wide.Entries.Length)).CopyTo(next);
        next[0] = new WideName { Support = ulong.MaxValue, Name = Named };
        LargePages.Discard(wide.Entries);
        wide.Entries = next;
        return true;
    }

    private static WideName[]? RoomFor(int names)
    {
        try { return LargePages.AllocateUninitialized<WideName>(names); }
        catch (OutOfMemoryException) { return null; }
    }

    private ref struct WideWork
    {
        internal ref uint Places, WidePlaces;
        internal ref ulong Words;
        internal uint LastPlace, LastWide;
        internal uint Count;
        internal WideNames Names;
        internal int Terms;
    }

    // The terms of a block that claim nothing yet, looked for sixteen at a time.
    private static void NameWide(ReadOnlySpan<Node> terms, int from, ulong[] numbers, Known known)
    {
        WideNames names = known.Wide;
        if (known.Places.Length == 0 || numbers.Length >= Named || names.Closed || from >= terms.Length) return;
        // A file without such terms needs no room for their names.
        if (names.Entries.Length == 0 && !AnyUnknown(numbers.AsSpan(from, terms.Length - from))) return;
        if (known.WidePlaces.Length == 0)
        {
            try { known.WidePlaces = LargePages.Allocate<uint>(Math.Max(known.Count / 8, 2)); }
            catch (OutOfMemoryException) { names.Closed = true; return; }
        }
        // The entries of this many terms have room, so more of them come in parts.
        for (; terms.Length - from > Block; from += Block) NameWide(terms[..(from + Block)], from, numbers, known);
        if (names.Entries.Length - names.Count < Block && !GrowWide(names, known.WidePlaces.Length)) return;
        ref ulong words = ref MemoryMarshal.GetArrayDataReference(numbers);
        ref uint nodes = ref Unsafe.As<Node, uint>(ref MemoryMarshal.GetReference(terms));
        ref WideName wide = ref MemoryMarshal.GetArrayDataReference(names.Entries);
        var work = new WideWork
        {
            Places = ref MemoryMarshal.GetArrayDataReference(known.Places), Words = ref words,
            WidePlaces = ref MemoryMarshal.GetArrayDataReference(known.WidePlaces), LastWide = (uint)known.WidePlaces.Length - 1,
            LastPlace = (uint)known.Count - 1, Count = (uint)names.Count, Names = names, Terms = numbers.Length,
        };
        nint id = from, end = terms.Length - 16;
        // Most stretches have none, so two sixteens are looked at together first.
        for (; id < end - 15; id += 32)
        {
            Vector256<ulong> near = Vector256.LoadUnsafe(ref words, (nuint)id) | Vector256.LoadUnsafe(ref words, (nuint)id + 4)
                | Vector256.LoadUnsafe(ref words, (nuint)id + 8) | Vector256.LoadUnsafe(ref words, (nuint)id + 12);
            Vector256<ulong> next = Vector256.LoadUnsafe(ref words, (nuint)id + 16) | Vector256.LoadUnsafe(ref words, (nuint)id + 20)
                | Vector256.LoadUnsafe(ref words, (nuint)id + 24) | Vector256.LoadUnsafe(ref words, (nuint)id + 28);
            if ((near | next).ExtractMostSignificantBits() == 0) continue;
            uint set = Marks(ref words, id) | (Marks(ref words, id + 16) << 16);
            NameSome(ref nodes, id, set, ref wide, ref work);
        }
        for (; id <= end; id += 16)
        {
            Vector256<ulong> any = Vector256.LoadUnsafe(ref words, (nuint)id) | Vector256.LoadUnsafe(ref words, (nuint)id + 4)
                | Vector256.LoadUnsafe(ref words, (nuint)id + 8) | Vector256.LoadUnsafe(ref words, (nuint)id + 12);
            if (any.ExtractMostSignificantBits() != 0) NameSome(ref nodes, id, Marks(ref words, id), ref wide, ref work);
        }
        uint rest = 0;
        for (nint at = id; at < terms.Length; at++) rest |= (uint)(Unsafe.Add(ref words, at) >> 63) << (int)(at - id);
        if (rest != 0) NameSome(ref nodes, id, rest, ref wide, ref work);
        names.Count = (int)work.Count;
    }

    private static bool AnyUnknown(ReadOnlySpan<ulong> words)
    {
        foreach (ulong word in words)
            if ((long)word < 0) return true;
        return false;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static uint Marks(ref ulong words, nint id)
        => Vector256.LoadUnsafe(ref words, (nuint)id).ExtractMostSignificantBits()
            | (Vector256.LoadUnsafe(ref words, (nuint)id + 4).ExtractMostSignificantBits() << 4)
            | (Vector256.LoadUnsafe(ref words, (nuint)id + 8).ExtractMostSignificantBits() << 8)
            | (Vector256.LoadUnsafe(ref words, (nuint)id + 12).ExtractMostSignificantBits() << 12);

    // Where the terms are that may be like the one given: first the others with the same parts, by the
    // names of these, then the wide ones.
    private struct Search
    {
        internal uint Start, At;
        internal int Left;
        internal bool Wide;

        internal Search(uint start)
        {
            Start = At = start;
            Left = WideSteps;
        }
    }

    // The next earlier term, or zero after the last. Then the term given is among the wide ones, if there is room.
    // A place that a later term has was free when the turn of this one came, as none is ever given
    // up. So the search ends there, and finds the same whether the later ones are there by now or not.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static uint Next(ref Search search, uint id, ref WideWork work)
    {
        while (true)
        {
            if (search.Left != 0)
            {
                search.Left--;
                ref uint place = ref (search.Wide ? ref Unsafe.Add(ref work.WidePlaces, (nint)(search.At & work.LastWide)) : ref Unsafe.Add(ref work.Places, (nint)(search.At & work.LastPlace)));
                uint term = place;
                search.At += Stride;
                if (term - 1 < id - 1) return term;
                if (search.Wide)
                {
                    place = id;
                    return 0;
                }
            }
            if (search.Wide) return 0;
            search.Wide = true;
            search.Left = WideSteps;
            search.At = search.Start;
        }
    }

    // The name of a part and its exact variables.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static uint PartOf(ref ulong words, uint part, ref WideName wide, out ulong support)
    {
        ref uint halves = ref Unsafe.As<ulong, uint>(ref Unsafe.Add(ref words, (nint)part));
        uint name = halves & Name;
        uint high = Unsafe.Add(ref halves, 1);
        support = high;
        if ((int)high >= 0) return name;
        ref WideName known = ref Unsafe.Add(ref wide, (nint)(name & WidePlace));
        support = known.Support;
        return known.Name;
    }

    // The exact variables of a term.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static ulong OwnOf(ref ulong words, uint term, ref WideName wide)
    {
        ref uint halves = ref Unsafe.As<ulong, uint>(ref Unsafe.Add(ref words, (nint)term));
        uint high = Unsafe.Add(ref halves, 1);
        return (int)high >= 0 ? high : Unsafe.Add(ref wide, (nint)(halves & WidePlace)).Support;
    }

    // Most of these terms are applications, and most of those are decided by the first place.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static void NameSome(ref uint nodes, nint from, uint set, ref WideName wide, ref WideWork work)
    {
        ref ulong words = ref work.Words;
        do
        {
            uint id = (uint)from + (uint)BitOperations.TrailingZeroCount(set);
            set &= set - 1;
            ref uint node = ref Unsafe.Add(ref nodes, (nint)id * 5);
            if ((byte)node != (byte)ExprKind.App)
            {
                NameWideOther(ref nodes, (nint)id, ref node, ref wide, ref work);
                continue;
            }
            ulong first = Unsafe.Add(ref words, (nint)Unsafe.Add(ref node, 2));
            uint one = (uint)first & Name;
            if ((long)first < 0)
            {
                ref WideName part = ref Unsafe.Add(ref wide, (nint)(one & WidePlace));
                first = part.Support;
                one = part.Name;
            }
            else first >>= 32;
            ulong second = Unsafe.Add(ref words, (nint)Unsafe.Add(ref node, 3));
            uint other = (uint)second & Name;
            if ((long)second < 0)
            {
                ref WideName part = ref Unsafe.Add(ref wide, (nint)(other & WidePlace));
                second = part.Support;
                other = part.Name;
            }
            else second >>= 32;
            ulong own = first | second;
            if (own == ulong.MaxValue)
            {
                NamePast(ref nodes, id, ref node, ref wide, ref work);
                continue;
            }
            uint start = one + other * 8;
            uint term = Unsafe.Add(ref work.Places, (nint)(start & work.LastPlace));
            // A later term has the place, or none: then it is free, as in LaterPlace.
            if (term - 1 >= id - 1)
            {
                ref uint held = ref Unsafe.Add(ref work.WidePlaces, (nint)(start & work.LastWide));
                term = held;
                if (term == 0)
                {
                    held = id;
                    goto New;
                }
            }
            if (!IsWideApp(ref Unsafe.Add(ref nodes, (nint)term * 5), term, one, other,
                Bmi2.X64.ParallelBitExtract(first, own), Bmi2.X64.ParallelBitExtract(second, own), ref words, ref wide))
            {
                term = LaterPlace(ref nodes, id, ref node, own, start,
                    Unsafe.Add(ref work.Places, (nint)(start & work.LastPlace)) - 1 < id - 1, ref wide, ref work);
                if (term == 0) goto New;
            }
            {
                term = NameAndRepeat(ref words, term, ref wide);
                uint copy = work.Count++;
                ref WideName its = ref Unsafe.Add(ref wide, (nint)copy);
                its.Support = own;
                its.Name = term;
                Put(ref words, (nint)id, (nint)(copy | Named | Repeated));
                continue;
            }

            New:
            uint place = work.Count++;
            ref WideName entry = ref Unsafe.Add(ref wide, (nint)place);
            entry.Support = own;
            entry.Name = id;
            Put(ref words, (nint)id, (nint)(place | Named));
        } while (set != 0);
    }

    // Whether an earlier term of the table is an application of these parts, by rank among its own
    // variables. One without a name has every variable here. Its parts then have all 64 themselves or
    // together, which no ranks do, as those are of 63 variables at most.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static bool IsWideApp(ref uint known, uint term, uint one, uint other, ulong first, ulong second, ref ulong words, ref WideName wide)
    {
        if ((byte)known != (byte)ExprKind.App) return false;
        if (PartOf(ref words, Unsafe.Add(ref known, 2), ref wide, out ulong support) != one) return false;
        ulong its = OwnOf(ref words, term, ref wide);
        if (Bmi2.X64.ParallelBitExtract(support, its) != first) return false;
        return PartOf(ref words, Unsafe.Add(ref known, 3), ref wide, out support) == other && Bmi2.X64.ParallelBitExtract(support, its) == second;
    }

    // The search after the first place of either table: an earlier term like this one, or zero.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static uint LaterPlace(ref uint nodes, uint id, ref uint node, ulong own, uint start, bool near, ref WideName wide, ref WideWork work)
    {
        ref ulong words = ref work.Words;
        uint one = PartOf(ref words, Unsafe.Add(ref node, 2), ref wide, out ulong first);
        uint other = PartOf(ref words, Unsafe.Add(ref node, 3), ref wide, out ulong second);
        first = Bmi2.X64.ParallelBitExtract(first, own);
        second = Bmi2.X64.ParallelBitExtract(second, own);
        // As Next does, but written out.
        uint at = start, term;
        if (near)
        {
            for (int left = WideSteps - 1; left != 0; left--)
            {
                at += Stride;
                term = Unsafe.Add(ref work.Places, (nint)(at & work.LastPlace));
                if (term - 1 >= id - 1) break;
                if (IsWideApp(ref Unsafe.Add(ref nodes, (nint)term * 5), term, one, other, first, second, ref words, ref wide)) return term;
            }
            at = start - Stride;
        }
        for (int left = near ? WideSteps : WideSteps - 1; left != 0; left--)
        {
            at += Stride;
            ref uint held = ref Unsafe.Add(ref work.WidePlaces, (nint)(at & work.LastWide));
            term = held;
            if (term == 0)
            {
                held = id;
                return 0;
            }
            if (IsWideApp(ref Unsafe.Add(ref nodes, (nint)term * 5), term, one, other, first, second, ref words, ref wide)) return term;
        }
        return 0;
    }

    // The representative of a term of the table that another one is like.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static uint NameAndRepeat(ref ulong words, uint term, ref WideName wide)
    {
        uint name = PartOf(ref words, term, ref wide, out _);
        Repeat((nint)name, ref words);
        return name;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static void Enter(ref ulong words, nint id, ulong own, uint name, ref WideName wide, ref WideWork work)
    {
        uint place = work.Count;
        ref WideName entry = ref Unsafe.Add(ref wide, (nint)place);
        entry.Support = own;
        entry.Name = name;
        work.Count = place + 1;
        Unsafe.As<ulong, uint>(ref Unsafe.Add(ref words, id)) = place | (name == (uint)id ? Named : Named | Repeated);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private static void NameWideOther(ref uint nodes, nint id, ref uint node, ref WideName wide, ref WideWork work)
    {
        ref ulong words = ref work.Words;
        uint header = (ushort)node;
        if ((byte)header is not ((byte)ExprKind.Lam or (byte)ExprKind.ForallE))
        {
            NameFar(ref nodes, (uint)id, ref node, ref wide, ref work);
            return;
        }
        uint one = PartOf(ref words, Unsafe.Add(ref node, 2), ref wide, out ulong first);
        uint other = PartOf(ref words, Unsafe.Add(ref node, 3), ref wide, out ulong second);
        ulong own = first | (second >> 1);
        if (first == ulong.MaxValue || second == ulong.MaxValue || own == ulong.MaxValue)
        {
            NamePast(ref nodes, (uint)id, ref node, ref wide, ref work);
            return;
        }
        uint start = other + one * 8;
        uint uid = (uint)id;
        uint name = uid;
        uint term = Unsafe.Add(ref work.Places, (nint)(start & work.LastPlace));
        bool inWide = false;
        if (term - 1 >= uid - 1)
        {
            ref uint held = ref Unsafe.Add(ref work.WidePlaces, (nint)(start & work.LastWide));
            term = held;
            if (term == 0)
            {
                held = uid;
                goto EnterOther;
            }
            inWide = true;
        }
        bool haveRanks = false;
        ulong firstRank = 0, secondRank = 0;
        var search = new Search(start) { At = start + Stride, Left = WideSteps - 1, Wide = inWide };
        while (true)
        {
            ref uint known = ref Unsafe.Add(ref nodes, (nint)term * 5);
            if ((ushort)known == header
                && PartOf(ref words, Unsafe.Add(ref known, 2), ref wide, out ulong support) == one
                && PartOf(ref words, Unsafe.Add(ref known, 3), ref wide, out ulong support2) == other
                && support2 != ulong.MaxValue)
            {
                if (!haveRanks)
                {
                    firstRank = Bmi2.X64.ParallelBitExtract(first, own);
                    // The body reads no variable past the 64th, so what the last one of the binder would be in it is not there.
                    secondRank = Bmi2.X64.ParallelBitExtract(second, own * 2 + 1);
                    haveRanks = true;
                }
                ulong its = OwnOf(ref words, term, ref wide);
                // A body past the 64th variable can be in a binder that is not, so it has to be told apart here.
                if (Bmi2.X64.ParallelBitExtract(support, its) == firstRank
                    && Bmi2.X64.ParallelBitExtract(support2, its * 2 + 1) == secondRank)
                {
                    name = NameAndRepeat(ref words, term, ref wide);
                    break;
                }
            }
            if ((term = Next(ref search, uid, ref work)) == 0) break;
        }
        EnterOther:
        Enter(ref words, id, own, name, ref wide, ref work);
    }

    // The variables of a term, in one word or several, and its name. Empty if it has no name.
    private static ReadOnlySpan<ulong> SetOf(ulong word, ref ulong room, ref WideName wide, WideNames names, ref uint nodes, uint term, out uint name)
    {
        name = (uint)word & Name;
        room = word >> 32;
        if ((long)word >= 0) return new ReadOnlySpan<ulong>(ref room);
        ref WideName entry = ref Unsafe.Add(ref wide, (nint)(name & WidePlace));
        name = entry.Name;
        room = entry.Support;
        if (room != ulong.MaxValue) return new ReadOnlySpan<ulong>(ref room);
        return entry.Far == 0 ? [] : names.Far.AsSpan((int)entry.Far, WordsFor(Field(ref nodes, (nint)term * 5, 1)));
    }

    private static int WordsFor(uint loose) => (int)((loose + 63) >> 6);

    // The variables of a term with these parts, written to the place given if there is one, and for each part
    // the ranks of its variables among them. One pass does it all, as most sets have three words or more. A body
    // has every variable one less than its own, and whether it reads its own is the lowest bit of its ranks.
    // False if there are more than 63 variables: with the bound one they have to fit in a word.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static bool RanksOf(ReadOnlySpan<ulong> part, ReadOnlySpan<ulong> rest, bool body, int count, ref ulong own, out ulong first, out ulong second)
    {
        first = 0;
        second = 0;
        int before = 0;
        ulong next = rest.Length != 0 ? rest[0] : 0;
        ulong bound = next & 1;
        for (int i = 0; i < count; i++)
        {
            ulong one = i < part.Length ? part[i] : 0;
            ulong other = next;
            next = i + 1 < rest.Length ? rest[i + 1] : 0;
            if (body) other = (other >> 1) | (next << 63);
            ulong both = one | other;
            if (!Unsafe.IsNullRef(ref own)) Unsafe.Add(ref own, i) = both;
            // Below 64 here, and what is shifted out of the word is refused right after.
            first |= Bmi2.X64.ParallelBitExtract(one, both) << before;
            second |= Bmi2.X64.ParallelBitExtract(other, both) << before;
            before += BitOperations.PopCount(both);
            if (before > 63) return false;
        }
        if (body) second = second * 2 + bound;
        return true;
    }

    // The term of the table compared: whether it consists of the same parts, by rank. It has a name.
    private static bool IsFarCopy(ref uint nodes, uint term, uint kind, uint one, uint other, ulong first, ulong second, ref WideName wide, ref WideWork work)
    {
        ref ulong words = ref work.Words;
        ref uint known = ref Unsafe.Add(ref nodes, (nint)term * 5);
        uint header = (byte)known == (byte)ExprKind.App ? (byte)known : (ushort)known;
        if (header != kind) return false;
        ulong roomOne = 0, roomTwo = 0;
        ulong word = Unsafe.Add(ref words, (nint)term);
        if ((long)word < 0 && ((uint)word & Name) == Named) return false;
        bool projection = (byte)kind == (byte)ExprKind.Proj;
        uint a = Unsafe.Add(ref known, projection ? 4 : 2), b = Unsafe.Add(ref known, 3);
        ReadOnlySpan<ulong> part = SetOf(Unsafe.Add(ref words, (nint)a), ref roomOne, ref wide, work.Names, ref nodes, a, out uint name);
        if (part.Length == 0 || name != one) return false;
        // A projection has one part with all its variables. Their ranks then only say how many there are.
        scoped ReadOnlySpan<ulong> rest = [];
        if (projection)
        {
            if (b != other || Unsafe.Add(ref known, 2) != (uint)second) return false;
        }
        else
        {
            rest = SetOf(Unsafe.Add(ref words, (nint)b), ref roomTwo, ref wide, work.Names, ref nodes, b, out name);
            if (rest.Length == 0 || name != other) return false;
        }
        // The variables of the term are those of its parts.
        return RanksOf(part, rest, !projection && kind != (byte)ExprKind.App, WordsFor(Unsafe.Add(ref known, 1)), ref Unsafe.NullRef<ulong>(), out ulong itsFirst, out ulong itsSecond)
            && itsFirst == first && (projection || itsSecond == second);
    }

    // The variables of a term with none past the 128th, and its name.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static uint PairOf(ulong word, ref WideName wide, ref ulong far, out ulong low, out ulong high)
    {
        uint name = (uint)word & Name;
        low = word >> 32;
        high = 0;
        if ((long)word >= 0) return name;
        ref WideName entry = ref Unsafe.Add(ref wide, (nint)(name & WidePlace));
        low = entry.Support;
        if (low == ulong.MaxValue && entry.Name != Named)
        {
            ref ulong set = ref Unsafe.Add(ref far, (nint)entry.Far);
            low = set;
            high = Unsafe.Add(ref set, 1);
        }
        return entry.Name;
    }

    // An application or a binder with a part past the 64th variable, or without a name.
    private static void NamePast(ref uint nodes, uint id, ref uint node, ref WideName wide, ref WideWork work)
    {
        WideNames names = work.Names;
        uint b = Unsafe.Add(ref node, 3);
        if (Unsafe.Add(ref node, 1) - 65 >= 64 || Field(ref nodes, (nint)b * 5, 1) > 128 || names.Far.Length - names.FarCount < 2)
        {
            NameFar(ref nodes, id, ref node, ref wide, ref work);
            return;
        }
        ref ulong words = ref work.Words;
        ref ulong far = ref MemoryMarshal.GetArrayDataReference(names.Far);
        bool app = (byte)node == (byte)ExprKind.App;
        uint one = PairOf(Unsafe.Add(ref words, (nint)Unsafe.Add(ref node, 2)), ref wide, ref far, out ulong low, out ulong high);
        uint other = PairOf(Unsafe.Add(ref words, (nint)b), ref wide, ref far, out ulong low2, out ulong high2);
        ulong bound = 0;
        if (!app)
        {
            bound = low2 & 1;
            low2 = (low2 >> 1) | (high2 << 63);
            high2 >>= 1;
        }
        ulong own = low | low2, own2 = high | high2;
        int before = BitOperations.PopCount(own);
        if (one == Named || other == Named || before + BitOperations.PopCount(own2) > 63)
        {
            Put(ref words, (nint)id, (nint)Named);
            return;
        }
        ulong first = Bmi2.X64.ParallelBitExtract(low, own) | (Bmi2.X64.ParallelBitExtract(high, own2) << before);
        ulong second = Bmi2.X64.ParallelBitExtract(low2, own) | (Bmi2.X64.ParallelBitExtract(high2, own2) << before);
        uint kind = app ? (byte)node : (uint)(ushort)node;
        if (!app) second = second * 2 + bound;
        uint name = id;
        var search = new Search(app ? one + other * 8 : other + one * 8);
        for (uint term; (term = Next(ref search, id, ref work)) != 0;)
        {
            ref uint known = ref Unsafe.Add(ref nodes, (nint)term * 5);
            if ((app ? (byte)known : (uint)(ushort)known) != kind) continue;
            uint knownBody = Unsafe.Add(ref known, 3);
            if (Unsafe.Add(ref known, 1) > 128 || Field(ref nodes, (nint)knownBody * 5, 1) > 128)
            {
                if (!IsFarCopy(ref nodes, term, kind, one, other, first, second, ref wide, ref work)) continue;
            }
            else
            {
                if (PairOf(Unsafe.Add(ref words, (nint)Unsafe.Add(ref known, 2)), ref wide, ref far, out ulong l, out ulong h) != one
                    || PairOf(Unsafe.Add(ref words, (nint)knownBody), ref wide, ref far, out ulong l2, out ulong h2) != other
                    || PairOf(Unsafe.Add(ref words, (nint)term), ref wide, ref far, out ulong its, out ulong its2) == Named) continue;
                int first64 = BitOperations.PopCount(its);
                if ((Bmi2.X64.ParallelBitExtract(l, its) | (Bmi2.X64.ParallelBitExtract(h, its2) << first64)) != first) continue;
                ulong rank;
                if (app) rank = Bmi2.X64.ParallelBitExtract(l2, its) | (Bmi2.X64.ParallelBitExtract(h2, its2) << first64);
                else rank = (Bmi2.X64.ParallelBitExtract((l2 >> 1) | (h2 << 63), its) | (Bmi2.X64.ParallelBitExtract(h2 >> 1, its2) << first64)) * 2 + (l2 & 1);
                if (rank != second) continue;
            }
            name = NameAndRepeat(ref words, term, ref wide);
            break;
        }
        ref ulong target = ref Unsafe.Add(ref far, (nint)names.FarCount);
        target = own;
        Unsafe.Add(ref target, 1) = own2;
        Unsafe.Add(ref wide, (nint)work.Count).Far = (uint)names.FarCount;
        names.FarCount += 2;
        Enter(ref words, (nint)id, ulong.MaxValue, name, ref wide, ref work);
    }

    // The name of any term that the loops above leave: one past the 64th variable, one whose
    // body is, a variable, a let or a projection. A term with a part that has no name gets none.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static void NameFar(ref uint nodes, uint id, ref uint node, ref WideName wide, ref WideWork work)
    {
        ref ulong words = ref work.Words;
        WideNames names = work.Names;
        Put(ref words, (nint)id, (nint)Named);
        // Every set has room for two words, which is what most have.
        int count = Math.Max(WordsFor(Unsafe.Add(ref node, 1)), 2), start = names.FarCount;
        // The sets take no more room than the words of all terms do.
        if (count > work.Terms - start) return;
        if (count > names.Far.Length - start && !GrowFar(names, count, work.Terms)) return;
        Span<ulong> own = names.Far.AsSpan(start, count);
        uint kind = (byte)node, one = 0, other = 0;
        ulong first = 0, second = 0, roomOne = 0, roomTwo = 0, roomThree = 0;
        uint name = id;
        if (kind == (byte)ExprKind.BVar)
        {
            uint variable = Unsafe.Add(ref node, 2);
            own.Clear();
            own[(int)(variable >> 6)] = 1UL << (int)(variable & 63);
            name = Name;
        }
        else if (kind == (byte)ExprKind.LetE)
        {
            uint a = Unsafe.Add(ref node, 2), b = Unsafe.Add(ref node, 3), c = Unsafe.Add(ref node, 4);
            ReadOnlySpan<ulong> type = SetOf(Unsafe.Add(ref words, (nint)a), ref roomOne, ref wide, names, ref nodes, a, out _);
            ReadOnlySpan<ulong> value = SetOf(Unsafe.Add(ref words, (nint)b), ref roomTwo, ref wide, names, ref nodes, b, out _);
            ReadOnlySpan<ulong> body = SetOf(Unsafe.Add(ref words, (nint)c), ref roomThree, ref wide, names, ref nodes, c, out _);
            if (type.Length == 0 || value.Length == 0 || body.Length == 0) return;
            for (int i = 0; i < own.Length; i++)
            {
                ulong under = (i < body.Length ? body[i] >> 1 : 0) | (i + 1 < body.Length ? body[i + 1] << 63 : 0);
                own[i] = (i < type.Length ? type[i] : 0) | (i < value.Length ? value[i] : 0) | under;
            }
        }
        else
        {
            bool projection = kind == (byte)ExprKind.Proj;
            int under = kind == (byte)ExprKind.App || projection ? 0 : 1;
            if (kind != (byte)ExprKind.App) kind = (ushort)node;
            uint a = Unsafe.Add(ref node, projection ? 4 : 2), b = Unsafe.Add(ref node, 3);
            ReadOnlySpan<ulong> part = SetOf(Unsafe.Add(ref words, (nint)a), ref roomOne, ref wide, names, ref nodes, a, out one);
            scoped ReadOnlySpan<ulong> rest = [];
            if (part.Length == 0) return;
            if (!projection)
            {
                rest = SetOf(Unsafe.Add(ref words, (nint)b), ref roomTwo, ref wide, names, ref nodes, b, out other);
                if (rest.Length == 0) return;
            }
            if (!RanksOf(part, rest, under != 0, own.Length, ref MemoryMarshal.GetReference(own), out first, out second)) return;
            if (projection)
            {
                second = Unsafe.Add(ref node, 2);
                other = b;
            }
            var search = new Search(projection ? one + ((uint)second + other) * 8 : under == 0 ? one + other * 8 : other + one * 8);
            for (uint term; (term = Next(ref search, id, ref work)) != 0;)
            {
                if (!IsFarCopy(ref nodes, term, kind, one, other, first, second, ref wide, ref work)) continue;
                name = NameAndRepeat(ref words, term, ref wide);
                break;
            }
        }
        // A set in one word needs no room of its own. The one of all 64 stands for a longer set.
        if (Unsafe.Add(ref node, 1) <= 64 && own[0] != ulong.MaxValue)
        {
            Enter(ref words, (nint)id, own[0], name, ref wide, ref work);
            return;
        }
        names.FarCount = start + count;
        Unsafe.Add(ref wide, (nint)work.Count).Far = (uint)start;
        Enter(ref words, (nint)id, ulong.MaxValue, name, ref wide, ref work);
    }

    private static bool GrowFar(WideNames names, int count, int most)
    {
        long wanted = Math.Min(most, Math.Max(names.Far.Length * 2L, (long)names.FarCount + Math.Max(count, 1 << 16)));
        ulong[] next;
        try { next = LargePages.AllocateUninitialized<ulong>((int)Math.Max(wanted, (long)names.FarCount + count)); }
        catch (OutOfMemoryException) { return false; }
        names.Far.AsSpan(0, names.Far.Length == 0 ? 0 : names.FarCount).CopyTo(next);
        LargePages.Discard(names.Far);
        names.Far = next;
        return true;
    }

    // The word of a term, by the term.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static ref ulong WordOf(ref ulong words, uint term) => ref Unsafe.Add(ref words, (nint)term);

    // The first slot for a hash.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static nint SlotOf(ulong hash, ref Extent extent) => (nint)Bmi2.X64.ParallelBitExtract(hash, extent.Chosen);

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static ref Slot SlotAt(ref Slot table, nint at) => ref Unsafe.Add(ref table, at);

    // A field of a term by five times its place: 0 is the header, 2, 3 and 4 are A, B and C.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static ref uint Field(ref uint nodes, nint at, int field) => ref Unsafe.Add(ref nodes, at + field);

    // The mask that keeps a name and the ranks of the variables that the word has. The low half
    // of the word is not looked at: it may not be written yet, or say that the term is repeated.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static ulong OwnMask(ref ulong word)
        => ((ulong)Unsafe.Add(ref Unsafe.As<ulong, uint>(ref word), 1) << 32) | Name;

    // The bound variable of the body gets the lowest rank, and the others follow as in the
    // binder: the mask is that of the binder with every variable one further, and the bound one.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static ulong BodyMask(ulong own) => (own * 2 + 2) | Name;

    // Whether an application consists of these parts, by rank among its own variables.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static bool IsApp(nint term, ulong function, ulong argument, ref uint nodes, ref ulong words)
    {
        nint at = term * 5;
        if ((byte)Field(ref nodes, at, 0) != (byte)ExprKind.App) return false;
        ulong own = OwnMask(ref Unsafe.Add(ref words, term));
        return Bmi2.X64.ParallelBitExtract(WordOf(ref words, Field(ref nodes, at, 2)), own) == function
            && Bmi2.X64.ParallelBitExtract(WordOf(ref words, Field(ref nodes, at, 3)), own) == argument;
    }

    // Whether a function or function type has this kind and binder annotation, and these parts.
    // The name of its variable is a hint that no rule reads.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static bool IsBinder(nint term, ulong first, ulong second, ulong rest, ref uint nodes, ref ulong words)
    {
        nint at = term * 5;
        if (((ulong)(ushort)Field(ref nodes, at, 0) << 32) != rest) return false;
        // A copy has as many variables, but not the same ones.
        ulong own = OwnMask(ref Unsafe.Add(ref words, term));
        return Bmi2.X64.ParallelBitExtract(WordOf(ref words, Field(ref nodes, at, 2)), own) == first
            && Bmi2.X64.ParallelBitExtract(WordOf(ref words, Field(ref nodes, at, 3)), BodyMask(own)) == second;
    }

    // Says that a later term is named by this one.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static void Repeat(nint term, ref ulong words)
    {
        // Written out, for the one instruction that a compound assignment does not become.
        uint name = Unsafe.As<ulong, uint>(ref Unsafe.Add(ref words, term)) | Repeated;
        Unsafe.As<ulong, uint>(ref Unsafe.Add(ref words, term)) = name;
    }

    // Names a term. Its support is in the other half already.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static void Put(ref ulong words, nint id, nint name)
        => Unsafe.As<ulong, uint>(ref Unsafe.Add(ref words, id)) = (uint)name;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static ulong HashOf(ulong first, ulong second) => Sse42.X64.Crc32(Sse42.X64.Crc32(0, first), second);

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static ulong HashOf(ulong first, ulong second, ulong rest)
        => Sse42.X64.Crc32(Sse42.X64.Crc32(Sse42.X64.Crc32(0, first), second), rest);

    // The hash, of 32 bits, once more, where it is so seldom needed that keeping it would cost more. In the
    // upper half is the slot given, so that the caller need not keep that over the call either.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static ulong Again(ulong first, ulong second, ulong rest, nint at, bool app)
        => (app ? HashOf(first, second) : HashOf(first, second, rest)) | ((ulong)at << 32);

    // The first term is never an application or a binder, since those have earlier parts. So
    // a free slot, which names it, holds a copy of neither.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static void Fill(ref uint nodes, nint id, ref ulong words, ref Slot table, ref Extent extent)
    {
        while (true)
        {
            nint node = id * 5;
            if ((byte)Field(ref nodes, node, 0) == (byte)ExprKind.App)
            {
                ulong function = WordOf(ref words, Field(ref nodes, node, 2));
                ulong argument = WordOf(ref words, Field(ref nodes, node, 3));
                ulong mask = OwnMask(ref Unsafe.Add(ref words, id));
                if ((long)mask < 0)
                {
                    Put(ref words, id, id);
                    goto next;
                }
                function = Bmi2.X64.ParallelBitExtract(function, mask);
                argument = Bmi2.X64.ParallelBitExtract(argument, mask);
                ulong hash = HashOf(function, argument);
                nint at = SlotOf(hash, ref extent), end;
                if (SlotAt(ref table, at).Hash == (uint)hash) goto AppSame;
                if (SlotAt(ref table, at).Term == 0) goto AppNew;
                end = at + MostSteps;

                AppNext:
                at++;
                if (at == end) goto AppNamed;
                if (SlotAt(ref table, at).Hash == (uint)hash) goto AppSame;
                if (SlotAt(ref table, at).Term != 0) goto AppNext;

                AppNew:
                SlotAt(ref table, at).Term = (uint)id;
                SlotAt(ref table, at).Hash = (uint)hash;
                AppNamed:
                Put(ref words, id, id);
                if (++id != extent.Count) continue;
                return;

                AppSame:
                nint term = (nint)SlotAt(ref table, at).Term;
                if (IsApp(term, function, argument, ref nodes, ref words))
                {
                    Repeat(term, ref words);
                    Put(ref words, id, term);
                    goto next;
                }
                // Two terms with one hash, or a free slot and a hash of zero. That is rare
                // enough to work out again what need not be kept while terms are compared.
                ulong again = Again(function, argument, 0, at, app: true);
                hash = (uint)again;
                at = (nint)(again >> 32);
                end = SlotOf(hash, ref extent) + MostSteps;
                if (SlotAt(ref table, at).Term != 0) goto AppNext;
                goto AppNew;
            }
            if ((byte)Field(ref nodes, node, 0) is (byte)ExprKind.Lam or (byte)ExprKind.ForallE)
            {
                ulong first = WordOf(ref words, Field(ref nodes, node, 2));
                ulong second = WordOf(ref words, Field(ref nodes, node, 3));
                ulong own = OwnMask(ref Unsafe.Add(ref words, id));
                // Nothing is claimed, or the term is closed.
                if ((long)own < (long)Support)
                {
                    Put(ref words, id, id);
                    goto next;
                }
                first = Bmi2.X64.ParallelBitExtract(first, own);
                second = Bmi2.X64.ParallelBitExtract(second, BodyMask(own));
                // Kind and binder annotation.
                ulong rest = (ulong)(ushort)Field(ref nodes, node, 0) << 32;
                ulong hash = HashOf(first, second, rest);
                nint at = SlotOf(hash, ref extent), end;
                if (SlotAt(ref table, at).Hash == (uint)hash) goto BinderSame;
                if (SlotAt(ref table, at).Term == 0) goto BinderNew;
                end = at + MostSteps;

                BinderNext:
                at++;
                if (at == end) goto BinderNamed;
                if (SlotAt(ref table, at).Hash == (uint)hash) goto BinderSame;
                if (SlotAt(ref table, at).Term != 0) goto BinderNext;

                BinderNew:
                SlotAt(ref table, at).Term = (uint)id;
                SlotAt(ref table, at).Hash = (uint)hash;
                BinderNamed:
                Put(ref words, id, id);
                if (++id != extent.Count) continue;
                return;

                BinderSame:
                nint term = (nint)SlotAt(ref table, at).Term;
                if (IsBinder(term, first, second, rest, ref nodes, ref words))
                {
                    Repeat(term, ref words);
                    Put(ref words, id, term);
                    goto next;
                }
                // Two terms with one hash, or a free slot and a hash of zero. That is rare
                // enough to work out again what need not be kept while terms are compared.
                ulong again = Again(first, second, rest, at, app: false);
                hash = (uint)again;
                at = (nint)(again >> 32);
                end = SlotOf(hash, ref extent) + MostSteps;
                if (SlotAt(ref table, at).Term != 0) goto BinderNext;
                goto BinderNew;
            }
            Put(ref words, id, (nint)Other(ref Unsafe.As<uint, Node>(ref Unsafe.Add(ref nodes, node)), (uint)id, ref words, ref table, ref extent));

            next:
            if (++id == extent.Count) return;
        }
    }

    // From one place to the next that is tried. An odd number leads to all of them.
    private const uint Stride = 0x2545F49;

    // The first place to look at, by the names of two parts: the top bit of a word's low half, which
    // may be set at any time, does not reach the places. A variable adds what no term does.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static nint PlaceOf(ulong one, ulong other, ref Extent extent) => (nint)(((uint)one + (uint)other * 8) & extent.LastPlace);

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static nint PlaceAfter(nint place, ref Extent extent) => (nint)(((uint)place + Stride) & extent.LastOfLater);

    // The term at a place that was found taken. Read again, so that the test for a free place, which
    // is all that most terms need, compares in place and keeps nothing.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static nint TermAt(ref uint places, nint at) => (nint)Volatile.Read(ref Unsafe.Add(ref places, at));

    // The first term has no parts and is never entered, so it marks a free place, as above.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static void FillPlaces(ref uint nodes, nint id, ref ulong words, ref uint places, ref Extent extent)
    {
        while (true)
        {
            nint node = id * 5;
            if ((byte)Field(ref nodes, node, 0) == (byte)ExprKind.App)
            {
                ulong function = WordOf(ref words, Field(ref nodes, node, 2));
                ulong argument = WordOf(ref words, Field(ref nodes, node, 3));
                nint at = PlaceOf(function, argument, ref extent);
                // A wide term is left to NameWide. Another thread may be writing the name of a wide part, so
                // the place is any then. Whether it is free or not, the term takes none and names itself.
                if (Unsafe.Add(ref places, at) == 0)
                {
                    if ((int)HighHalf(ref Unsafe.Add(ref words, id)) >= 0) Unsafe.Add(ref places, at) = (uint)id;
                    // Written out, as most terms end here.
                    Put(ref words, id, id);
                    if (++id != extent.Count) continue;
                    return;
                }
                ulong mask = OwnMask(ref Unsafe.Add(ref words, id));
                if ((long)mask < 0) goto Named;
                function = Bmi2.X64.ParallelBitExtract(function, mask);
                argument = Bmi2.X64.ParallelBitExtract(argument, mask);
                nint term = TermAt(ref places, at);
                // Seven in ten end at the first place. The steps are counted from there on only.
                if (IsApp(term, function, argument, ref nodes, ref words))
                {
                    Repeat(term, ref words);
                    Put(ref words, id, term);
                    if (++id != extent.Count) continue;
                    return;
                }
                int left = MostSteps;
                nint later;
                do
                {
                    at = PlaceAfter(at, ref extent);
                    if (--left == 0) goto Named;
                    later = (nint)Unsafe.Add(ref places, at);
                    if (later == 0) goto New;
                } while (!IsApp(later, function, argument, ref nodes, ref words));
                Repeat(later, ref words);
                Put(ref words, id, later);
                goto next;

                New:
                Unsafe.Add(ref places, at) = (uint)id;
                Named:
                Put(ref words, id, id);
                if (++id != extent.Count) continue;
                return;
            }
            if ((byte)Field(ref nodes, node, 0) is (byte)ExprKind.Lam or (byte)ExprKind.ForallE)
            {
                ulong first = WordOf(ref words, Field(ref nodes, node, 2));
                ulong second = WordOf(ref words, Field(ref nodes, node, 3));
                nint at = PlaceOf(second, first, ref extent);
                // As above, also where only the body is wide and not the term: it reads its own variable at most.
                if (Unsafe.Add(ref places, at) == 0)
                {
                    if ((long)(first | second) >= 0) Unsafe.Add(ref places, at) = (uint)id;
                    Put(ref words, id, id);
                    if (++id != extent.Count) continue;
                    return;
                }
                ulong own = OwnMask(ref Unsafe.Add(ref words, id));
                // The term is wide or closed, or hides a wide body.
                if ((long)own < (long)Support || (long)second < 0) goto Named;
                first = Bmi2.X64.ParallelBitExtract(first, own);
                second = Bmi2.X64.ParallelBitExtract(second, BodyMask(own));
                // Kind and binder annotation.
                ulong rest = (ulong)(ushort)Field(ref nodes, node, 0) << 32;
                nint term = TermAt(ref places, at);
                int left = MostSteps;
                while (!IsBinder(term, first, second, rest, ref nodes, ref words))
                {
                    at = PlaceAfter(at, ref extent);
                    if (--left == 0) goto Named;
                    term = (nint)Unsafe.Add(ref places, at);
                    if (term == 0) goto New;
                }
                Repeat(term, ref words);
                Put(ref words, id, term);
                goto next;

                New:
                Unsafe.Add(ref places, at) = (uint)id;
                Named:
                Put(ref words, id, id);
                if (++id != extent.Count) continue;
                return;
            }
            Put(ref words, id, (nint)OtherPlace(ref Unsafe.As<uint, Node>(ref Unsafe.Add(ref nodes, node)), (uint)id, ref words, ref places, ref extent));

            next:
            if (++id == extent.Count) return;
        }
    }

    // As Other, for a table of places.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static uint OtherPlace(ref Node node, uint id, ref ulong words, ref uint places, ref Extent extent)
    {
        if (node.Tag == ExprKind.BVar) return node.A < 31 ? Name : id;
        return node.Tag != ExprKind.Proj ? id : PlaceOfProjection(ref node, id, ref words, ref places, ref extent);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private static uint PlaceOfProjection(ref Node node, uint id, ref ulong words, ref uint places, ref Extent extent)
    {
        ulong part = WordOf(ref words, node.C);
        if ((long)part < (long)Support) return id;
        ulong first = Bmi2.X64.ParallelBitExtract(part, OwnMask(ref WordOf(ref words, node.C)));
        ref uint nodes = ref extent.Nodes;
        nint at = PlaceOf(part, node.A + node.B, ref extent);
        for (int step = 0; step < MostSteps; step++, at = PlaceAfter(at, ref extent))
        {
            uint term = Unsafe.Add(ref places, at);
            if (term == 0)
            {
                Unsafe.Add(ref places, at) = id;
                break;
            }
            ref Node known = ref Unsafe.As<uint, Node>(ref Unsafe.Add(ref nodes, (nint)term * 5));
            if (known.Tag != ExprKind.Proj || known.Binder != node.Binder || known.A != node.A || known.B != node.B) continue;
            if (Bmi2.X64.ParallelBitExtract(WordOf(ref words, known.C), OwnMask(ref WordOf(ref words, term))) != first) continue;
            Repeat((nint)term, ref words);
            return term;
        }
        return id;
    }

    // The name of any term but an application, a function or a function type. The parents of a
    // let name it by its own id.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static uint Other(ref Node node, uint id, ref ulong words, ref Slot table, ref Extent extent)
    {
        if (node.Tag == ExprKind.BVar) return node.A < 31 ? Name : id;
        if (node.Tag != ExprKind.Proj) return id;
        // The variables of a projection are those of its structure.
        ulong part = WordOf(ref words, node.C);
        return (long)part < (long)Support ? id : Projection(ref node, id, part, ref words, ref table, ref extent);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private static uint Projection(ref Node node, uint id, ulong part, ref ulong words, ref Slot table, ref Extent extent)
    {
        ulong first = Bmi2.X64.ParallelBitExtract(part, OwnMask(ref WordOf(ref words, node.C)));
        ulong second = node.A | ((ulong)node.B << 32);
        ulong rest = (ulong)Unsafe.As<Node, ushort>(ref node) << 32;
        uint hash = (uint)HashOf(first, second, rest);
        nint at = SlotOf(hash, ref extent);
        ref uint nodes = ref extent.Nodes;
        for (int step = 0; step < MostSteps; step++, at++)
        {
            ref Slot slot = ref SlotAt(ref table, at);
            uint term = slot.Term;
            if (term == 0)
            {
                slot.Term = id;
                slot.Hash = hash;
                break;
            }
            nint known = (nint)term * 5;
            if (slot.Hash != hash || (ushort)Field(ref nodes, known, 0) != (ushort)(rest >> 32)
                || (Field(ref nodes, known, 2) | ((ulong)Field(ref nodes, known, 3) << 32)) != second)
                continue;
            if (Bmi2.X64.ParallelBitExtract(WordOf(ref words, Field(ref nodes, known, 4)), OwnMask(ref WordOf(ref words, term))) == first)
            {
                Repeat((nint)term, ref words);
                return term;
            }
        }
        return id;
    }
}
#endif

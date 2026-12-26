// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Diesis.Proving;
using Xunit;

namespace Diesis.Kernel.Tests;

/// <summary>
/// What the kernel takes for granted about a few of its own calculations, proved for every input and compared with the assembly that this test has loaded. README.md says what that means, and what it does not.
/// No old test stands in: if one of the methods changes, its test fails until the new code is proved. <see cref="SampleTests"/> asks the same of samples.
/// </summary>
public class ProofTests
{
    /// <summary>
    /// The statements are the same in each version of Lean. Their fingerprints are not, for they cover what Lean defines itself, such as numbers of 32 bits, and that is written in another way there. 4.37.0 and 4.37.1 agree.
    /// </summary>
    private static string InThisLean(string v4_36, string v4_37, string v4_38) => LeanProfile.Version[..4] switch
    {
        "4.36" => v4_36,
        "4.37" => v4_37,
        "4.38" => v4_38,
        _ => throw new NotSupportedException($"Nobody has proved this in Lean {LeanProfile.Version} yet."),
    };

    /// <summary>
    /// The kernel remembers which two things it has found equal, by one number for both. Two different questions never have one number: for values in either order, and for terms in this order.
    /// Otherwise an answer about one pair could be taken for one about another.
    /// </summary>
    [Fact]
    public void Equality_keys_are_exact() => Proofs.Verify(new CodeClaim
    {
        Theorem = "Kernel.equality_keys_are_exact",
        States = """
            (∀ (a b c d : BitVec 32), Compiled.Diesis.ValueStore.ConversionKey a b =
                Compiled.Diesis.ValueStore.ConversionKey c d ↔ a = c ∧ b = d ∨ a = d ∧ b = c) ∧ (∀ (x y z w :
                Compiled.Diesis.ExprId), Compiled.Diesis.TypeChecker.EqualityKey x y =
                Compiled.Diesis.TypeChecker.EqualityKey z w ↔ x = z ∧ y = w)
            """,
        Fingerprint = InThisLean(
            "90fb8e9e63f587871d6a74a801e7b8a1b23cc78eb4b6026227fb28d5b6577dd8",
            "90fb8e9e63f587871d6a74a801e7b8a1b23cc78eb4b6026227fb28d5b6577dd8",
            "c8e6533bc19c12c3803e91557f79e87b43f94711094669823b565bc1d51a0ad1"),
        AboutNames = ["Diesis.ValueStore.ConversionKey, Diesis.Core", "Diesis.TypeChecker.EqualityKey, Diesis.Core"],
    });

    /// <summary>
    /// A calculation that is made ready once is used again for the same term below the same number of binders, and for no other. That number is the last byte of the level. No key is the number that stands
    /// for a place without a key.
    /// </summary>
    [Fact]
    public void Plan_keys_are_exact() => Proofs.Verify(new CodeClaim
    {
        Theorem = "Kernel.plan_keys_are_exact",
        States = """
            (∀ (term level other level' : BitVec 32), Compiled.Diesis.ValueChecker.PlanKey term level =
                Compiled.Diesis.ValueChecker.PlanKey other level' ↔ term = other ∧ level.toNat % 256 = level'.toNat % 256) ∧
                (∀ (term level : BitVec 32), Compiled.Diesis.ValueChecker.PlanKey term level ≠ Dotnet.Outcome.value
                (BitVec.allOnes 64))
            """,
        Fingerprint = InThisLean(
            "d2c06b76816edda951382ac1d705e370f70ee76f9a8d1f4de782e0c4d1dab9e8",
            "d2c06b76816edda951382ac1d705e370f70ee76f9a8d1f4de782e0c4d1dab9e8",
            "5c5b99aeb778460ba62efdaf85476875fae9e4254dfcc6ebf28e2b2c8e787248"),
        AboutNames = ["Diesis.ValueChecker.PlanKey, Diesis.Core"],
    });

    /// <summary>
    /// Every third number is that of a term. From a term to its number and back is the same term, although the way back multiplies and does not divide. The first term from a place on is the nearest one, and
    /// where there is none the method throws.
    /// </summary>
    [Fact]
    public void Term_numbers_are_exact() => Proofs.Verify(new CodeClaim
    {
        Theorem = "Kernel.term_numbers_are_exact",
        States = """
            (∀ (n : BitVec 32), 3 * n.toNat < 2 ^ 32 → (Compiled.Diesis.TermNodes.Nth n).returns (fun (term :
                Compiled.Diesis.ExprId) => term.Value.toNat = 3 * n.toNat ∧ Compiled.Diesis.TermNodes.Before term.Value =
                Dotnet.Outcome.value n)) ∧ (∀ (place : BitVec 64), 0 ≤ place.toInt → place.toInt ≤ 2147483646 →
                (Compiled.Diesis.TermNodes.From place).returns (fun (number : BitVec 32) => number.toInt % 3 = 0 ∧
                place.toInt ≤ number.toInt ∧ number.toInt < place.toInt + 3)) ∧ (∀ (place : BitVec 64), 2147483646 <
                place.toInt → Compiled.Diesis.TermNodes.From place = Dotnet.Outcome.throws Dotnet.Exn.overflow)
            """,
        Fingerprint = InThisLean(
            "391256ee7dad2b6067cd42c325db237d48797142f0cae3da3871843f24b7ac64",
            "391256ee7dad2b6067cd42c325db237d48797142f0cae3da3871843f24b7ac64",
            "08869d09378ceec52066e360fda793f83c38107fe19073903ba7021546a6994a"),
        AboutNames = ["Diesis.TermNodes.Nth, Diesis.Core", "Diesis.TermNodes.Before, Diesis.Core", "Diesis.TermNodes.From, Diesis.Core"],
    });

    /// <summary>
    /// Two terms that differ only in which variables they have are described alike, with each variable named by its order among all of the term. For at most 32 variables each gets its own bit, and no other bit is set.
    /// </summary>
    [Fact]
    public void Ranks_name_the_variables() => Proofs.Verify(new CodeClaim
    {
        Theorem = "Kernel.ranks_name_the_variables",
        States = """
            ∀ (subset support : BitVec 64), Kernel.below support 64 ≤ 32 → (Compiled.Diesis.ValueChecker.RanksPortable
                subset support).returns (fun (ranks : BitVec 32) => (∀ (p : Nat), p < 64 → support.getLsbD p = Bool.true →
                ranks.getLsbD (Kernel.below support p) = subset.getLsbD p) ∧ (∀ (j : Nat), Kernel.below support 64 ≤ j →
                ranks.getLsbD j = Bool.false))
            where Kernel.below : BitVec 64 → Nat → Nat := fun (set : BitVec 64) (place : Nat) => List.countP (fun (x : Nat)
                => set.getLsbD x) (List.range place)
            """,
        Fingerprint = InThisLean(
            "ef5beacaf146f072ca06667f937dd65f40ca07db5b494747330c687a3ad9bb4d",
            "dd1eaf08eccd23bb1033fd47e866a498142d88527b4bd815f50129cf07b1586e",
            "11a028e7415efefce51f35a1b822e040e970644bf681c02ecaf0c629751141b6"),
        AboutNames = ["Diesis.ValueChecker.RanksPortable, Diesis.Core"],
    });
}

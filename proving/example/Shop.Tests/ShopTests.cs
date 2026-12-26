// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using Diesis.Proving;
using Xunit;

namespace Shop.Tests;

/// <summary>
/// One test for each proof. <c>States</c> is what is proved, for all inputs: read it as you would read an assertion. It and
/// <c>Fingerprint</c> are what <c>diesis --prove Proofs</c> prints.
/// </summary>
public class ShopTests
{
    [Fact]
    public void The_midpoint_is_half_the_sum() => Proofs.Verify(new CodeClaim
    {
        Theorem = "Shop.midpoint_is_half_the_sum",
        States = """
            ∀ (a b : BitVec 32), (Compiled.Shop.Bits.Midpoint a b).returns (fun (m : BitVec 32) => m.toInt = (a.toInt + b.toInt)
                / 2)
            """,
        Fingerprint = "64192d3b3bdb78a8e01efaea4377e3489b6a244cbc375f8c94a52dc1b3774d77",
        About = [Bits.Midpoint],
        Otherwise = _ => ManyInputs.Midpoint(),
    });

    [Fact]
    public void Rounding_up_with_a_mask_is_rounding_up() => Proofs.Verify(new CodeClaim
    {
        Theorem = "Shop.alignUp_is_simple",
        States = """
            ∀ (size : BitVec 32), Compiled.Shop.Bits.AlignUp size = Compiled.Shop.Bits.AlignUpSimple size
            """,
        Fingerprint = "1cd6f79786de3888bbb9c3a887879138a2c344f956e9c05da93bbbe3c8f19c94",
        About = [Bits.AlignUp],
        Otherwise = _ => ManyInputs.AlignUp(),
    });

    [Fact]
    public void A_rotation_can_be_undone() => Proofs.Verify(new CodeClaim
    {
        Theorem = "Shop.rotation_can_be_undone",
        States = """
            ∀ (x bits : BitVec 32), (Compiled.Shop.Bits.RotateLeft x bits).bind (fun (x_1 : BitVec 32) =>
                Compiled.Shop.Bits.RotateRight x_1 bits) = Dotnet.Outcome.value x
            """,
        Fingerprint = "5902b33728a67359aa09cb3fc1a362dc9160a65c8e6f6a91deb3e5c4dfc6b8b2",
        About = [Bits.RotateLeft, Bits.RotateRight],
        Otherwise = _ => ManyInputs.Rotation(),
    });

    [Fact]
    public void Both_halves_come_out_of_a_packed_number() => Proofs.Verify(new CodeClaim
    {
        Theorem = "Shop.pack_can_be_undone",
        States = """
            ∀ (high low : BitVec 16), (Compiled.Shop.Bits.Pack high low).bind Compiled.Shop.Bits.High = Dotnet.Outcome.value
                high ∧ (Compiled.Shop.Bits.Pack high low).bind Compiled.Shop.Bits.Low = Dotnet.Outcome.value low
            """,
        Fingerprint = "30acfb4c9e9b877b811a4530825f38f0165b6eda7c077fbb947fcfefc9e704da",
        About = [Bits.Pack, Bits.High, Bits.Low],
        Otherwise = _ => ManyInputs.Pack(),
    });

    [Fact]
    public void A_price_is_moved_into_its_range() => Proofs.Verify(new CodeClaim
    {
        Theorem = "Shop.clamp_moves_into_the_range",
        States = """
            ∀ (price lowest highest : BitVec 32), lowest.toInt ≤ highest.toInt → (Compiled.Shop.Pricing.Clamp price lowest
                highest).returns (fun (r : BitVec 32) => r.toInt = max lowest.toInt (min price.toInt highest.toInt))
            """,
        Fingerprint = "f58dd130ebe900a18839c2f10b1bd3068f475e1976f87933cc96609cb6c5c4e9",
        About = [Pricing.Clamp],
        Otherwise = _ => ManyInputs.Clamp(),
    });

    [Fact]
    public void A_discount_never_raises_a_price() => Proofs.Verify(new CodeClaim
    {
        Theorem = "Shop.discounted_lies_between",
        States = """
            ∀ (price percent : BitVec 32), 0 ≤ price.toInt → 0 ≤ percent.toInt → percent.toInt ≤ 100 →
                (Compiled.Shop.Pricing.Discounted price percent).returns (fun (r : BitVec 32) => 0 ≤ r.toInt ∧ r.toInt ≤
                price.toInt)
            """,
        Fingerprint = "256e7261ac74971f25ff51c96ea5b474566a7a24efc02d7e2c0f2d057fca7005",
        About = [Pricing.Discounted],
        Otherwise = _ => ManyInputs.Discounted(),
    });

    [Fact]
    public void The_short_test_for_leap_years_is_the_calendar() => Proofs.Verify(new CodeClaim
    {
        Theorem = "Shop.isLeapYear_is_simple",
        States = """
            ∀ (year : BitVec 32), Compiled.Shop.Pricing.IsLeapYear year = Compiled.Shop.Pricing.IsLeapYearSimple year
            """,
        Fingerprint = "f7286ba34d7cd748b6ebd0a8ed6925b1694ba9a9dc2a7d99b8f5a60439b4efac",
        About = [Pricing.IsLeapYear],
        Otherwise = _ => ManyInputs.LeapYear(),
    });

    [Fact]
    public void Euclid_finds_the_greatest_divisor() => Proofs.Verify(new CodeClaim
    {
        Theorem = "Shop.gcd_is_the_greatest_divisor",
        States = """
            ∀ (a b : BitVec 32), (Compiled.Shop.Numbers.Gcd a b).returns (fun (r : BitVec 32) => r.toNat = a.toNat.gcd b.toNat)
            """,
        Fingerprint = "a167064f64226ab3ff9a46baffca335b786b8d913ae50d49538d9d175f35c4c5",
        About = [Numbers.Gcd],
        Otherwise = _ => ManyInputs.Gcd(),
    });

    [Fact]
    public void Few_rounds_give_the_power() => Proofs.Verify(new CodeClaim
    {
        Theorem = "Shop.power_is_simple",
        States = """
            ∀ (x exponent : BitVec 32), Compiled.Shop.Numbers.Power x exponent = Compiled.Shop.Numbers.PowerSimple x exponent
            """,
        Fingerprint = "f422b4f869d4f5d9d8314f5ce63239183d3c47b371e647fe0817670538b7501f",
        About = [Numbers.Power],
        Otherwise = _ => ManyInputs.Power(),
    });

    [Fact]
    public void The_root_is_rounded_down() => Proofs.Verify(new CodeClaim
    {
        Theorem = "Shop.squareRoot_is_the_root",
        States = """
            ∀ (n : BitVec 32), (Compiled.Shop.Numbers.SquareRoot n).returns (fun (r : BitVec 32) => r.toNat * r.toNat ≤ n.toNat
                ∧ n.toNat < (r.toNat + 1) * (r.toNat + 1))
            """,
        Fingerprint = "847c843109d798c0359a83b9c4d4737c399dc66778ffc55f8c72dd648a5edb66",
        About = [Numbers.SquareRoot],
        Otherwise = _ => ManyInputs.SquareRoot(),
    });

    [Fact]
    public void The_shelf_never_holds_too_much() => Proofs.Verify(new CodeClaim
    {
        Theorem = "Shop.stock_keeps_its_rule",
        States = """
            (∀ (capacity : BitVec 32), (Compiled.Shop.Stock.new capacity).ifReturns (fun (s : Compiled.Shop.Stock) =>
                Shop.InTheShelf s ∧ s.Count = 0)) ∧ (∀ (s : Compiled.Shop.Stock) (amount : BitVec 32), Shop.InTheShelf s →
                (s.Put amount).returns (fun (r : Bool × Compiled.Shop.Stock) => Shop.InTheShelf r.snd ∧ r.snd.Count.toInt =
                s.Count.toInt + (if r.fst then amount.toInt else 0))) ∧ (∀ (s : Compiled.Shop.Stock) (amount : BitVec 32),
                Shop.InTheShelf s → (s.Take amount).ifReturns (fun (r : BitVec 32 × Compiled.Shop.Stock) => Shop.InTheShelf
                r.snd ∧ r.snd.Count.toInt = s.Count.toInt - r.fst.toInt))
            where Shop.InTheShelf : Compiled.Shop.Stock → Prop := fun (stock : Compiled.Shop.Stock) => 0 ≤ stock.Count.toInt ∧
                stock.Count.toInt ≤ stock.Capacity.toInt
            """,
        Fingerprint = "b8f2cd3c01f1ae70e98259fad28aa32b3315047c8413dad0355a13b732034b8f",
        AboutTypes = [typeof(Stock)],
        Otherwise = _ => ManyInputs.Stock(),
    });

    [Fact]
    public void The_sum_is_the_same_in_any_order() => Proofs.Verify(new CodeClaim
    {
        Theorem = "Shop.sum_in_any_order",
        States = """
            ∀ (one two : Array (BitVec 32)), one.toList.Perm two.toList → one.size < 2147483648 → Compiled.Shop.Lists.Sum one =
                Dotnet.Outcome.value (Shop.total one.toList) ∧ Compiled.Shop.Lists.Sum two = Compiled.Shop.Lists.Sum one
            where Shop.total : List (BitVec 32) → BitVec 64 := fun (numbers : List (BitVec 32)) => List.foldl (fun (sum : BitVec
                64) (x : BitVec 32) => sum + BitVec.signExtend 64 x) 0 numbers
            """,
        Fingerprint = "a0ac570a3c2ed68b697d968a96e835446e15c6eb80d84b56ba16edd02628e4a1",
        About = [Lists.Sum],
        Otherwise = _ => ManyInputs.Sum(),
    });

    [Fact]
    public void The_search_finds_what_is_there() => Proofs.Verify(new CodeClaim
    {
        Theorem = "Shop.has_finds_what_is_there",
        States = """
            ∀ (sorted : Array (BitVec 32)) (number : BitVec 32), sorted.size < 2147483648 → List.Pairwise (fun (x y : BitVec 32)
                => x.toInt ≤ y.toInt) sorted.toList → Compiled.Shop.Lists.Has sorted number = Dotnet.Outcome.value
                (Decidable.decide (number ∈ sorted))
            """,
        Fingerprint = "f4e24d20c04b227d7f551b2c8c31624ed5659f8f877fe994634a87356ca58471",
        About = [Lists.Has],
        Otherwise = _ => ManyInputs.Has(),
    });

    [Fact]
    public void The_total_is_right_after_any_prices() => Proofs.Verify(new CodeClaim
    {
        Theorem = "Shop.the_total_is_right",
        States = """
            ∀ (prices : List (BitVec 32)), (Compiled.Shop.Basket.new.bind (fun (b : Compiled.Shop.Basket) => Dotnet.afterCalls
                Compiled.Shop.Basket.Add b prices)).ifReturns (fun (b : Compiled.Shop.Basket) => b.TotalAfresh = b.get_Total)
            """,
        Fingerprint = "25323479e07c22a4a683e3c5945dfbf9a8ec68be1f8afa91084a61162c06eb58",
        AboutTypes = [typeof(Basket)],
        Otherwise = _ => ManyInputs.Basket(),
    });

    [Fact]
    public void The_till_adds_the_same_numbers_in_the_same_order() => Proofs.Verify(new CodeClaim
    {
        Theorem = "Shop.the_till_is_right",
        States = """
            ∀ (lines : List Compiled.Shop.Line), (Compiled.Shop.Till.new.bind (fun (t : Compiled.Shop.Till) => Dotnet.afterCalls
                Compiled.Shop.Till.Add t lines)).ifReturns (fun (t : Compiled.Shop.Till) => t._lines.size < 2147483648 →
                t.TotalAfresh = t.get_Total)
            """,
        Fingerprint = "bcabbdf3a3b9498b052c5ba2f8c4b63ae725d78d6138c095a797f383c4099f3f",
        AboutTypes = [typeof(Till)],
        ApartTypes = [typeof(Line)],
        Otherwise = _ => ManyInputs.Till(),
    });
}

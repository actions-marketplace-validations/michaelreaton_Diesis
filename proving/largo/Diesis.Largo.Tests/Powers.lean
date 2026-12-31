/-! What Diesis.Largo.Tests/powers.ndjson was made from. The tests write other numbers into it.
`Nat.ble` and `Nat.sub` are exported before the two theorems: con-leche and this checker need them before the shift. -/
theorem power : Nat.pow 7 13 = 96889010407 := rfl
theorem shift : Nat.shiftLeft 5 11 = 10240 := rfl

/-! What Diesis.Largo.Tests/sample.ndjson was made from. -/
namespace Sample
inductive Tree where
  | leaf
  | node (left right : Tree)
noncomputable def mirror (t : Tree) : Tree := t.rec .leaf fun _ _ l r => .node r l
theorem mirror_mirror (t : Tree) : mirror (mirror t) = t := by
  induction t with
  | leaf => rfl
  | node l r hl hr =>
    show Tree.node (mirror (mirror l)) (mirror (mirror r)) = _
    rw [hl, hr]
theorem two_and_two : 2 + 2 = 4 := rfl
theorem both (p q : Prop) (h : p ∧ q) : q ∧ p := ⟨h.2, h.1⟩
end Sample

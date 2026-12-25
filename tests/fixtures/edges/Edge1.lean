/- Heads for Calls.lean: the type of an argument that names any other term. -/
import Edge0
set_option linter.all false
noncomputable section
namespace E
universe u v
axiom Wr : (s : Sort u) → s → Type
def Wd (s : Sort u) (x : s) : Type := Wr s x
def Wo (s : Sort u) (x : s) : Type := outParam (Wr s x)
inductive WI (s : Sort u) (x : s) : Type | mk : WI s x
inductive WJ (s : Sort u) : s → Type | mk : (x : s) → WJ s x
axiom g1 : (s : Sort u) → (x : s) → Wr s x → A
axiom g2 : (s : Sort u) → (x : s) → A → WI s x → A → A
axiom g3 : (s : Sort u) → (x : s) → (A → Wr s x) → A
axiom g4 : (s : Sort u) → (x : s) → ((y : A) → pr y → WI s x) → A
axiom g5 : (s : Sort u) → (x : s) → Wd s x → A
def g6 (s : Sort u) (x : s) (w : Wr s x) (y : A) : A := y
theorem g7 (s : Sort u) (x : s) (w : Wr s x) (h : P) : P := h
axiom g8 : (s : Sort u) → (x : s) → outParam (Wr s x) → A
end E
end

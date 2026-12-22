import CyclotomicForms.Section11.CRTBox

/-! Projective classes and finite slope lists for the eight split primes. -/

namespace CyclotomicForms.Section11.SevenSplit

def primes : List ℕ := [71,211,281,421,491,631,701,911]

def axis (ε : ℕ) (k : ℤ) : Prop := (ε = 0 ∧ k = 0) ∨ (ε = 1 ∧ k = -3)
def plus (ε : ℕ) (k : ℤ) : Prop := (ε = 0 ∧ k = 1) ∨ (ε = 1 ∧ k = -2)
def minus (ε : ℕ) (k : ℤ) : Prop := (ε = 0 ∧ k = 3) ∨ (ε = 1 ∧ k = 0)

instance (ε k) : Decidable (axis ε k) := by unfold axis; infer_instance
instance (ε k) : Decidable (plus ε k) := by unfold plus; infer_instance
instance (ε k) : Decidable (minus ε k) := by unfold minus; infer_instance

/-- Finite slopes x/y. The point at infinity is treated separately. -/
def slopes (ℓ ε : ℕ) (k : ℤ) : List ℕ :=
  if axis ε k then
    match ℓ with
    | 421 => [0,106,282]
    | 491 => [0,17,260]
    | 701 => [0,277,577]
    | 911 => [0,464,536]
    | _ => [0]
  else if plus ε k then
    if ℓ = 631 then [1,87,126,602,626] else [1]
  else if ℓ = 631 then [23,91,439,527,630] else [ℓ-1]

end CyclotomicForms.Section11.SevenSplit


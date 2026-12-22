import CyclotomicForms.Section5.FourthFlagsAux
import CyclotomicForms.Section5.FourthActive

/-!
# Four-rotation estimate for all finite places of the fourth-power cover

For positive order of A the place is tame and B and C are units. For
order zero of A all rotations are inactive. The score sum includes the
multiplicity four before taking the average.
-/

namespace CyclotomicForms.Section5

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Section3 Section9

theorem fourth_flags {ℓ : Nat.Primes} {u v I : PadicAlgCl ℓ.val} {a b c : ℝ}
    (hI : I^2 = -1) (ha : a = 0 ∨ 4 ≤ a) (hb : b = 0 ∨ 4 ≤ b) (hc : c = 0 ∨ 4 ≤ c)
    (hone : (a = 0 ∧ b = 0) ∨ (a = 0 ∧ c = 0) ∨ (b = 0 ∧ c = 0))
    (hwild : ℓ.val = 2 ∨ ℓ.val = 3 ∨ ℓ.val = 5 → a = 0 ∧ b = 0 ∧ c = 0)
    (hA : atOrder (v^4-u^4) a) (hB : atOrder (u^4) b) (hC : atOrder (v^4) c) :
    ∃ d : Fin 4 → ℝ, (∀ i : Fin 4,
      Shape.hex.Local ℓ 4 ((I * (v + I^i.val * u))/(v - I^i.val * u)) (d i) ∧
      Shape.hex.padMin (I * (v + I^i.val * u)) (v - I^i.val * u) = 0) ∧
      4 * gain rhoHex 4 4 2 * a - 4 * ((if ℓ.val = 2 then 2 else 0) +
        (if ℓ.val = 3 then 1/2 else 0) + (if ℓ.val = 5 then 1 else 0)) ≤ ∑ i, d i := by
  rcases ha with rfl | ha
  · exact fourth_inactive hI hb hc hA hB hC
  have hn : a ≠ 0 := by linarith only [ha]
  have h2 : ℓ.val ≠ 2 := fun h ↦ hn (hwild (.inl h)).1
  have h3 : ℓ.val ≠ 3 := fun h ↦ hn (hwild (.inr (.inl h))).1
  have h5 : ℓ.val ≠ 5 := fun h ↦ hn (hwild (.inr (.inr h))).1
  obtain ⟨rfl, rfl⟩ := (hone.resolve_left (fun h ↦ hn h.1)).resolve_left (fun h ↦ hn h.1)
  simp only [atOrder, cost, hn, h2, h3, h5, ↓reduceIte, neg_zero, add_zero, mul_zero,
    sub_zero] at hA hB hC ⊢
  exact fourth_active hI ha h2 h3 h5 hA hB hC

end CyclotomicForms.Section5

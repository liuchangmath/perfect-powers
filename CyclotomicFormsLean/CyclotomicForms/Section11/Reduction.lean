import CyclotomicForms.Section11.Trace

/-! Reduction to the algebraic descent and the bounded seventh-power sieve. -/
namespace CyclotomicForms.Section11

def SeventhFactor (x y k : ℤ) (ε : ℕ) (a : Fin 4 → ℤ) : Prop :=
  ∃ ζ : ℂ, IsPrimitiveRoot ζ 5 ∧ ∀ i : Fin 4, let w := ζ ^ (i.val + 1)
    (x : ℂ) + w * y = (1 - w) ^ ε * (1 + w) ^ k * evalBeta a w ^ 7

structure SeventhInputs : Prop where
  descent : ∀ {x y z : ℤ} {ε : ℕ}, IsSolution 5 x y z ε 7 → |y| < x →
    ∃ (k : ℤ) (a : Fin 4 → ℤ), -3 ≤ k ∧ k ≤ 3 ∧ SeventhFactor x y k ε a
  sieve : ∀ {x y z k : ℤ} {ε : ℕ} {a : Fin 4 → ℤ}, IsSolution 5 x y z ε 7 →
    |y| < x → -3 ≤ k → k ≤ 3 → (∀ j, |a j| < 18500) → SeventhFactor x y k ε a → False

theorem SeventhInputs.exclude {x y z : ℤ} {ε : ℕ} (d : SeventhInputs)
    (hs : IsSolution 5 x y z ε 7) (hy : |y| < x) (hh : Real.log x < 64.58) : False := by
  obtain ⟨k,a,hl,hu,hf⟩ := d.descent hs hy
  apply d.sieve hs hy hl hu _ hf
  obtain ⟨ζ,hζ,he⟩ := hf
  apply coefficient_box hζ hl hu _ he
  have he' : max |x| |y| = x := by
    rw [abs_of_pos ((abs_nonneg y).trans_lt hy), max_eq_left hy.le]
  have ht : Real.log (max |x| |y| : ℤ) < 64.58 := by rwa [he']
  push_cast at ht
  exact ht

end CyclotomicForms.Section11

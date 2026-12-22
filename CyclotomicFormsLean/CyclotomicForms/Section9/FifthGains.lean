import CyclotomicForms.Section9.Global

/-!
# Section 9. The scalar gain and its finite support

For the summation lemma we can place each full order in the first slot.
These are numerical witnesses for GainData. Identifying their average
with the contribution of the actual local conjugates is a separate step.
-/
namespace CyclotomicForms.Section9

open Section3

noncomputable section

def fifthGain (q : ℕ) (z : ℤ) (ℓ : ℕ) : ℝ :=
  (activeScore q shortRho (q * (z.natAbs.factorization ℓ : ℝ)) +
    activeScore q longRho (q * (z.natAbs.factorization ℓ : ℝ))) / 4 -
    (if ℓ = 3 then 1 / 2 else 0) - (if ℓ = 5 then 3 / 4 else 0)

theorem fifth_gain_data (q : ℕ) (z : ℤ) : ∃ S M N, GainData q z S M N (fifthGain q z) := by
  let S : Finset ℕ := insert 3 (insert 5 z.natAbs.factorization.support)
  let M : Fin 4 → ℕ → ℝ := fun i ℓ =>
    if i = 0 then q * (z.natAbs.factorization ℓ : ℝ) else 0
  have horder : ∀ ℓ ∈ S, ∀ i, M i ℓ = 0 ∨ (q : ℝ) ≤ M i ℓ := by
    intro ℓ _ i
    by_cases hi : i = 0
    · by_cases h : z.natAbs.factorization ℓ = 0
      · left
        simp [M, hi, h]
      right
      rw [show M i ℓ = q * (z.natAbs.factorization ℓ : ℝ) by simp [M, hi]]
      exact le_mul_of_one_le_right (by positivity)
        (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)
    · left
      simp [M, hi]
  have hsum : ∀ ℓ ∈ S, ∑ i : Fin 4, M i ℓ = q * (z.natAbs.factorization ℓ : ℝ) := by
    intro ℓ _
    simp [M]
  refine ⟨S, M, M, ?_, ?_, by simp [S], by simp [S], ?_, horder, horder, hsum, hsum, ?_⟩
  · intro ℓ hℓ
    simp only [S, Finset.mem_insert] at hℓ
    rcases hℓ with rfl | rfl | h
    · decide
    · decide
    · exact Nat.prime_of_mem_primeFactors h
  · intro ℓ hℓ
    simp only [S, Finset.mem_insert, not_or] at hℓ
    have hz := Finsupp.notMem_support_iff.mp hℓ.2.2
    simp [fifthGain, hz, hℓ.1, hℓ.2.1, activeScore]
  · intro ℓ hℓ
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hℓ)
  · intro ℓ _
    simp [averageScore, fifthGain, Fin.sum_univ_four, M, activeScore]

end
end CyclotomicForms.Section9

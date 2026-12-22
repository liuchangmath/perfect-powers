import CyclotomicForms.Section7.EisensteinDescent
import CyclotomicForms.Section7.EisensteinPower

namespace CyclotomicForms

/-- Theorem 1.1(1), including the converse, coefficient coprimality, domain and signs. -/
theorem three_iff {x y z : ℤ} {ε n : ℕ} (he : ε = 0 ∨ ε = 1) (hn : 1 < n) :
    IsSolution 3 x y z ε n ↔ IsEisensteinParam x y z ε n := by
  constructor
  · intro h
    exact h.eisensteinParam_of_powerDescent
      (fun hc hm hn' ↦ EisensteinInt.exists_unit_mul_pow_of_norm_pow hc hm hn')
  · exact fun h ↦ h.isSolution he hn

/-- The ramified non-diagonal unit case must not be discarded at p = 3. -/
example (n : ℕ) (hn : 1 < n) : IsSolution 3 2 1 1 1 n := by
  refine ⟨by decide, by decide, by decide, by decide, Or.inr rfl, hn, ?_⟩
  norm_num [F_three]

end CyclotomicForms

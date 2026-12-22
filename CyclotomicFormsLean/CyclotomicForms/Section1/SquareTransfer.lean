import CyclotomicForms.Section1.Exponent
import CyclotomicForms.Section1.Reductions

/-!
# Transfer of the square case to rational points

The two affine equations differ by the scaling Z = p^ε W. These lemmas prove
the passage to the paper's integral conclusion, leaving the rational point
classifications as explicit hypotheses.
-/

namespace CyclotomicForms

variable {p ε : ℕ} {x y z : ℤ}

/-- For prime p, this is the p-th cyclotomic polynomial evaluated at t. -/
def Phi (p : ℕ) (t : ℚ) : ℚ := ∑ j ∈ Finset.range p, t ^ j

/-- The rational point bounds used in Section 1 for ε = 0 and ε = 1. -/
def RationalSquareInput (p : ℕ) : Prop :=
  ∀ ε : ℕ, (ε = 0 ∨ ε = 1) → ∀ t W : ℚ, Phi p t = (p : ℚ) ^ ε * W ^ 2 →
    ((ε = 0 ∧ (t = -1 ∨ t = 0)) ∨ (ε = 1 ∧ t = 1))

/-- The same t-coordinate bounds with the twist convention of Proposition 4.1. -/
def TwistedSquareInput (p : ℕ) : Prop :=
  ∀ ε : ℕ, (ε = 0 ∨ ε = 1) → ∀ t Z : ℚ, Z ^ 2 = (p : ℚ) ^ ε * Phi p t →
    ((ε = 0 ∧ (t = -1 ∨ t = 0)) ∨ (ε = 1 ∧ t = 1))

theorem TwistedSquareInput.toRationalSquareInput (hr : TwistedSquareInput p) :
    RationalSquareInput p := by
  intro ε he t W h
  apply hr ε he t ((p : ℚ) ^ ε * W)
  rw [h]
  ring

/-- Homogenization requires only odd p and nonzero y. -/
theorem Phi_mul_pow_eq_F (ho : Odd p) (hy : y ≠ 0) :
    Phi p (-(x : ℚ) / (y : ℚ)) * (y : ℚ) ^ (p - 1) = (F p x y : ℚ) := by
  have hy' : (y : ℚ) ≠ 0 := by exact_mod_cast hy
  rw [← F_neg_neg ho, F_eq_geom_sum, neg_neg, Phi, Finset.sum_mul, Int.cast_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : j < p := Finset.mem_range.mp hj
  have hyj : (y : ℚ) ^ (p - 1) = (y : ℚ) ^ j * (y : ℚ) ^ (p - 1 - j) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega : j ≤ p - 1)]
  rw [div_pow, hyj, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero j hy'), Int.cast_mul,
    Int.cast_pow, Int.cast_pow, Int.cast_neg]

/-- The substitution t = -x/y and W = z/y^((p-1)/2). -/
theorem IsSolution.to_rational_square (h : IsSolution p x y z ε 2) :
    Phi p (-(x : ℚ) / (y : ℚ)) =
      (p : ℚ) ^ ε * ((z : ℚ) / (y : ℚ) ^ ((p - 1) / 2)) ^ 2 := by
  have hy : (y : ℚ) ≠ 0 := by exact_mod_cast h.y_ne_zero
  have hp : (p - 1) / 2 * 2 = p - 1 := by obtain ⟨k, hk⟩ := h.hodd; omega
  rw [div_pow, ← pow_mul, hp, ← mul_div_assoc, eq_div_iff (pow_ne_zero _ hy),
    Phi_mul_pow_eq_F h.hodd h.y_ne_zero, h.heq, Int.cast_mul, Int.cast_pow, Int.cast_pow,
    Int.cast_natCast]

/-- The excluded values 0 and 1 contradict the original domain, and -1 gives x = y. -/
theorem IsSolution.trivial_of_rational_square (h : IsSolution p x y z ε 2)
    (hr : RationalSquareInput p) : IsTrivialSolution x y z ε 2 := by
  have hy : (y : ℚ) ≠ 0 := by exact_mod_cast h.y_ne_zero
  have ht := hr ε h.hε _ _ h.to_rational_square
  rcases ht with ⟨_, hneg | hzero⟩ | ⟨_, hone⟩
  · rw [div_eq_iff hy, neg_one_mul, neg_inj] at hneg
    have heq : x = y := by exact_mod_cast hneg
    exact h.trivial_of_abs_eq (congrArg abs heq)
  · rw [div_eq_iff hy, zero_mul, neg_eq_zero] at hzero
    exact (h.x_ne_zero (by exact_mod_cast hzero)).elim
  · rw [div_eq_iff hy, one_mul] at hone
    have heq : -x = y := by exact_mod_cast hone
    exact (h.add_ne_zero (by omega)).elim

end CyclotomicForms

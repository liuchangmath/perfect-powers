import CyclotomicForms.Squares.FieldOrbit
import CyclotomicForms.Squares.FieldMinpoly
import CyclotomicForms.Squares.LocalPrimeDefs

/-! # The integral generators of the two primes above 2 for conductor 17 -/

namespace CyclotomicForms.SquareField
open NumberField Polynomial SquareDescent

local notation "T" => t 17 (by decide)
local notation "R" => 𝓞 (K 17)

theorem relation17 :
    T^8 + T^7 - 7*T^6 - 6*T^5 + 15*T^4 + 10*T^3 - 10*T^2 - 4*T + 1 = 0 := by
  have h := minpoly.aeval ℤ T
  rw [minpoly_seventeen] at h
  simpa only [map_add,map_sub,map_mul,map_pow,map_one,map_ofNat,aeval_X] using h

theorem dyadic_product : qPlus T * qMinus T = 2 := by
  unfold qMinus qPlus
  linear_combination (-T^6 - T^5 + 5*T^4 + 6*T^3 - 6*T^2 - 7*T + 2) * relation17

theorem dyadic_conjugate : σ 17 3 (by decide) (qPlus T) = qMinus T := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  unfold qMinus qPlus
  simp only [map_add,map_sub,map_mul,map_pow,map_neg,map_ofNat,sigma_three 17 (by decide)]
  linear_combination (-T^13 + T^12 + 13*T^11 - 13*T^10 - 64*T^9 + 64*T^8 +
    146*T^7 - 146*T^6 - 148*T^5 + 149*T^4 + 47*T^3 - 52*T^2 + 2*T + 3) * relation17

theorem norm_qPlus : (Algebra.norm ℤ (qPlus T)).natAbs = 16 := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  have h : (Algebra.norm ℤ (qPlus T))^2 = (16:ℤ)^2 := by
    have he := congrArg (Algebra.norm ℤ) dyadic_product
    rw [map_mul, ← dyadic_conjugate, sigma_norm, ← sq, show (2:R) = ↑(2:ℕ) by simp,
      Algebra.norm_natCast, RingOfIntegers.rank, degree 17 (by decide)] at he
    exact he
  apply Nat.pow_left_injective (by decide : 2 ≠ 0)
  have h' := congrArg Int.natAbs h
  norm_num [Int.natAbs_pow] at h'
  norm_num
  exact h'

theorem norm_qMinus : (Algebra.norm ℤ (qMinus T)).natAbs = 16 := by
  rw [← dyadic_conjugate,sigma_norm,norm_qPlus]

private theorem dyadic_positive (τ : R →+* ℝ) :
    0 < τ (qPlus T) ∧ 0 < τ (qMinus T) := by
  have h := congrArg τ dyadic_product
  rw [map_mul,map_ofNat] at h
  have e : τ (qMinus T) = 5 - τ (qPlus T) := by rw [qMinus,map_sub,map_ofNat]
  rcases (mul_pos_iff.mp (h.symm ▸ (by norm_num : (0:ℝ) < 2))) with hl | hl
  · exact hl
  · linarith [hl.1,hl.2]

theorem pos_qPlus (τ : R →+* ℝ) : 0 < τ (qPlus T) := (dyadic_positive τ).1
theorem pos_qMinus (τ : R →+* ℝ) : 0 < τ (qMinus T) := (dyadic_positive τ).2

end CyclotomicForms.SquareField

import CyclotomicForms.Squares.FieldBasic

/-! # Explicit minimal polynomials of the five real generators -/

noncomputable section
namespace CyclotomicForms.SquareField
open NumberField Polynomial

private theorem minpoly_of_ann (p : ℕ) [NeZero p] [Fact p.Prime] (hp : 2 < p) (f : ℤ[X])
    (hm : f.Monic) (hd : f.natDegree ≤ (p-1)/2)
    (he : aeval (root p + (root p)⁻¹) f = 0) :
    minpoly ℤ (t p hp) = f := by
  have hf : aeval (t p hp) f = 0 := by
    apply injective p
    rw [map_zero]
    let g := (algebraMap (𝓞 (K p)) (L p)).toIntAlgHom
    change g (aeval (t p hp) f) = 0
    rw [← aeval_algHom_apply]
    exact (show g (t p hp) = _ from t_eq p hp).symm ▸ he
  have hi : IsIntegral ℤ (t p hp) := Algebra.IsIntegral.isIntegral _
  exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) hm
    (minpoly.isIntegrallyClosed_dvd hi hf) ((minpoly_degree p hp).symm ▸ hd)).symm

set_option maxHeartbeats 1200000

theorem minpoly_seven :
    minpoly ℤ (t 7 (by decide)) =
      X^3 + X^2 - 2*X - 1 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  apply minpoly_of_ann
  · monicity!
  · change _ ≤ 3
    compute_degree!
  · have h := (primitive 7).geom_sum_eq_zero (by decide)
    have hn := (primitive 7).ne_zero (by decide)
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one,zero_add] at h
    simp only [map_add,map_sub,map_mul,map_pow,map_one,map_ofNat,aeval_X]
    field_simp
    linear_combination h

theorem minpoly_eleven :
    minpoly ℤ (t 11 (by decide)) =
      X^5 + X^4 - 4*X^3 - 3*X^2 + 3*X + 1 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  apply minpoly_of_ann
  · monicity!
  · change _ ≤ 5
    compute_degree!
  · have h := (primitive 11).geom_sum_eq_zero (by decide)
    have hn := (primitive 11).ne_zero (by decide)
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one,zero_add] at h
    simp only [map_add,map_sub,map_mul,map_pow,map_one,map_ofNat,aeval_X]
    field_simp
    linear_combination h

theorem minpoly_thirteen :
    minpoly ℤ (t 13 (by decide)) =
      X^6 + X^5 - 5*X^4 - 4*X^3 + 6*X^2 + 3*X - 1 := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  apply minpoly_of_ann
  · monicity!
  · change _ ≤ 6
    compute_degree!
  · have h := (primitive 13).geom_sum_eq_zero (by decide)
    have hn := (primitive 13).ne_zero (by decide)
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one,zero_add] at h
    simp only [map_add,map_sub,map_mul,map_pow,map_one,map_ofNat,aeval_X]
    field_simp
    linear_combination h

theorem minpoly_seventeen :
    minpoly ℤ (t 17 (by decide)) =
      X^8 + X^7 - 7*X^6 - 6*X^5 + 15*X^4 + 10*X^3 - 10*X^2 - 4*X + 1 := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  apply minpoly_of_ann
  · monicity!
  · change _ ≤ 8
    compute_degree!
  · have h := (primitive 17).geom_sum_eq_zero (by decide)
    have hn := (primitive 17).ne_zero (by decide)
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one,zero_add] at h
    simp only [map_add,map_sub,map_mul,map_pow,map_one,map_ofNat,aeval_X]
    field_simp
    linear_combination h

theorem minpoly_nineteen :
    minpoly ℤ (t 19 (by decide)) =
      X^9 + X^8 - 8*X^7 - 7*X^6 + 21*X^5 + 15*X^4 - 20*X^3 - 10*X^2 + 5*X + 1 := by
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  apply minpoly_of_ann
  · monicity!
  · change _ ≤ 9
    compute_degree!
  · have h := (primitive 19).geom_sum_eq_zero (by decide)
    have hn := (primitive 19).ne_zero (by decide)
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one,zero_add] at h
    simp only [map_add,map_sub,map_mul,map_pow,map_one,map_ofNat,aeval_X]
    field_simp
    linear_combination h

end CyclotomicForms.SquareField

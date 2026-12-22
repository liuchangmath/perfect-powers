import CyclotomicForms.Section3.RealDescent23
import Mathlib.NumberTheory.NumberField.Discriminant.Different

/-! A small representative for each ideal class of the real 23rd cyclotomic field.
Only the divisibility of discriminants in a tower is needed. -/
namespace CyclotomicForms.Section3.RealSize23
open NumberField Ideal Module
open scoped nonZeroDivisors Real

local notation "K" => Field23
local notation "F" => maximalRealSubfield Field23

theorem quadratic : finrank F K = 2 := by
  have : IsCyclotomicExtension {23} ℚ K := CyclotomicField.isCyclotomicExtension 23 ℚ
  have : IsCMField K := IsCyclotomicExtension.Rat.isCMField K (S := {23})
    ⟨23,Set.mem_singleton _,by decide⟩
  exact Algebra.IsQuadraticExtension.finrank_eq_two F K

theorem degree : finrank ℚ F = 11 := by
  have : IsCyclotomicExtension {23} ℚ K := CyclotomicField.isCyclotomicExtension 23 ℚ
  have h := Module.finrank_mul_finrank ℚ F K
  rw [quadratic, IsCyclotomicExtension.Rat.finrank 23 K,
    Nat.totient_prime (by decide : Nat.Prime 23)] at h
  omega

theorem discr_bound : (discr F).natAbs ≤ 23^10 := by
  have : IsCyclotomicExtension {23} ℚ K := CyclotomicField.isCyclotomicExtension 23 ℚ
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  have hd : (discr F).natAbs^2 ∣ 23^21 := by
    have h := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) K (𝓞 K)
    rw [quadratic, IsCyclotomicExtension.Rat.discr_prime 23 K] at h
    have h1 : (discr F).natAbs^2 ∣ ((-1 : ℤ)^((23-1)/2) * (23:ℤ)^(23-2)).natAbs :=
      h.symm ▸ dvd_mul_left _ _
    exact h1
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 23)).mp
    ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hd)
  rw [hj, ← pow_mul] at hd
  have hle := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 23)).mp hd
  rw [hj]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem minkowski_lt :
    (4 / Real.pi) ^ InfinitePlace.nrComplexPlaces F *
      ((finrank ℚ F).factorial / (finrank ℚ F : ℝ) ^ finrank ℚ F *
      Real.sqrt |(discr F : ℝ)|) < 901 := by
  have h : |(discr F : ℝ)| ≤ 23^10 := by
    exact_mod_cast (show |discr F| ≤ (23:ℤ)^10 by
      simpa using (Int.ofNat_le.mpr discr_bound))
  have hs : Real.sqrt |(discr F : ℝ)| ≤ 23^5 :=
    (Real.sqrt_le_iff.mpr ⟨by positivity, by rw [← pow_mul]; exact h⟩)
  rw [IsTotallyReal.nrComplexPlaces_eq_zero, pow_zero, one_mul, degree]
  calc
    _ ≤ _ * (23:ℝ)^5 := mul_le_mul_of_nonneg_left hs (by positivity)
    _ < _ := by norm_num [show Nat.factorial 11 = 39916800 by rfl]

theorem small_rep (C : ClassGroup (𝓞 F)) :
    ∃ I : (Ideal (𝓞 F))⁰, ClassGroup.mk0 I = C ∧ absNorm (I : Ideal (𝓞 F)) ≤ 900 := by
  obtain ⟨I,he,hi⟩ := exists_ideal_in_class_of_norm_le C
  have h : absNorm (I : Ideal (𝓞 F)) < 901 := by exact_mod_cast (hi.trans_lt minkowski_lt)
  exact ⟨I,he,by omega⟩

end CyclotomicForms.Section3.RealSize23

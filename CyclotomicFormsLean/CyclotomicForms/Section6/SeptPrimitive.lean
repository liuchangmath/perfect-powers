import CyclotomicForms.Section6.SevenSymmetry
import CyclotomicForms.Section6.SeptLocalThree
import CyclotomicForms.Section6.Classes

/-!
# Primitive representatives of points on a seventh-field diagonal cubic

Reduce the ratio of the coordinates in the principal ring of integers.
The clearing factor is integral because its cube is integral. If three
divides the denominator, the cube identity forces nine to divide the sum.
-/

namespace CyclotomicForms.Section6.SeptPrimitive
open NumberField SevenSymmetry

local instance : IsCyclotomicExtension {7} ℚ K := CyclotomicField.isCyclotomicExtension 7 ℚ
local instance : IsPrincipalIdealRing (𝓞 K) := classNumber_eq_one_iff.mp (classNumber_seven K)

private theorem reduce_pair {a b : K} (hne : a ≠ 0 ∨ b ≠ 0) :
    ∃ (A B : 𝓞 K) (c : K), c ≠ 0 ∧ IsCoprime A B ∧ a*c = (A:K) ∧ b*c = (B:K) := by
  by_cases hb : b = 0
  · have ha := hne.resolve_right (not_not.mpr hb)
    refine ⟨1,0,a⁻¹,inv_ne_zero ha,isCoprime_one_left,?_,?_⟩
    · rw [mul_inv_cancel₀ ha,RingOfIntegers.coe_eq_algebraMap,map_one]
    · rw [hb,zero_mul,RingOfIntegers.coe_eq_algebraMap,map_zero]
  let A := IsFractionRing.num (𝓞 K) (a/b)
  let B : 𝓞 K := IsFractionRing.den (𝓞 K) (a/b)
  have hB : (B:K) ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
    (IsFractionRing.den (𝓞 K) (a/b)).property
  refine ⟨A,B,(B:K)/b,div_ne_zero hB hb,(IsFractionRing.num_den_reduced _ _).isCoprime,?_,?_⟩
  · rw [← mul_div_assoc,mul_div_right_comm]
    exact IsFractionRing.num_mul_den_eq_num_iff_eq.mpr rfl
  · rw [mul_div_cancel₀ _ hb]

theorem clear {a b : K} {d : 𝓞 K} (hd : IsUnit d) (h : a^3+b^3=(d:K)) :
    ∃ A B C : 𝓞 K, C ≠ 0 ∧ IsCoprime A B ∧ a * (C:K) = (A:K) ∧
      b * (C:K) = (B:K) ∧ A^3+B^3=d*C^3 := by
  have hne : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! he
    exact (hd.map (algebraMap (𝓞 K) K)).ne_zero (by simpa [he.1,he.2] using h.symm)
  obtain ⟨A,B,c,hc,hab,ha,hb⟩ := reduce_pair hne
  have he : (A:K)^3 + (B:K)^3 = (d:K) * c^3 := by
    rw [← ha,← hb,mul_pow,mul_pow,← add_mul,h]
  have hi : IsIntegral (𝓞 K) (c^3) := by
    obtain ⟨u,hu⟩ := hd
    refine IsIntegrallyClosed.isIntegral_iff.mpr ⟨(↑(u⁻¹) : 𝓞 K)*(A^3+B^3),?_⟩
    rw [map_mul,map_add,map_pow,map_pow]
    change (↑(u⁻¹) : 𝓞 K).val * ((A:K)^3 + (B:K)^3) = c^3
    rw [he,← mul_assoc,← hu]
    simp only [RingOfIntegers.coe_eq_algebraMap,← map_mul,Units.inv_mul,map_one,one_mul]
  obtain ⟨C,hC⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (by decide : 0 < 3) hi
  change (C : K) = c at hC
  subst c
  refine ⟨A,B,C,fun h0 => hc (by rw [h0,RingOfIntegers.coe_eq_algebraMap,map_zero]),hab,ha,hb,?_⟩
  apply RingOfIntegers.ext
  rw [RingOfIntegers.coe_eq_algebraMap,RingOfIntegers.coe_eq_algebraMap,map_add,map_mul,
    map_pow,map_pow,map_pow]
  exact he

theorem nine {A B C d : 𝓞 K}
    (h : A^3+B^3=d*C^3) (hcop : IsCoprime A B) (hc : (3:𝓞 K) ∣ C) :
    (9:𝓞 K) ∣ A+B ∧ IsCoprime (3:𝓞 K) B := by
  have hp := SeptLocalThree.prime3
  obtain ⟨c,rfl⟩ := hc
  have hs : (3:𝓞 K) ∣ A+B := by
    apply hp.dvd_of_dvd_pow (n := 3)
    refine ⟨9*d*c^3 + A*B*(A+B),?_⟩
    linear_combination h
  have hn : ¬(3:𝓞 K) ∣ B := by
    intro hb
    have ha : (3:𝓞 K) ∣ A := by simpa only [add_sub_cancel_right] using dvd_sub hs hb
    exact hp.not_isUnit (hcop.isUnit_of_dvd' ha hb)
  have hn' : ¬(3:𝓞 K) ∣ A := by
    intro ha
    exact hn (by simpa only [add_sub_cancel_left] using dvd_sub hs ha)
  refine ⟨?_,hp.coprime_iff_not_dvd.mpr hn⟩
  obtain ⟨s,hs⟩ := hs
  have he : A*B*s = 3*(s^3-d*c^3) := by
    apply mul_left_cancel₀ (by norm_num : (9:𝓞 K) ≠ 0)
    linear_combination -h + ((A+B)^2 + (A+B)*(3*s) + (3*s)^2 - 3*A*B)*hs
  have hd : (3:𝓞 K) ∣ A*B*s := ⟨_,he⟩
  obtain ⟨t,ht⟩ := (hp.dvd_or_dvd hd).resolve_left (fun hAB =>
    (hp.dvd_or_dvd hAB).elim hn' hn)
  exact ⟨t,by rw [hs,ht]; ring⟩

end CyclotomicForms.Section6.SeptPrimitive

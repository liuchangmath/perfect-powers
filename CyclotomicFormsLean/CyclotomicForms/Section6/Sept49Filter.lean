import CyclotomicForms.Section6.Sept49FilterResidue

/-! Local alternatives in the real descent for the twist by 49.
The product is already normalized, since D Δ³ = 49 ≡ 1 (mod 3). -/

namespace CyclotomicForms.Section6.Sept49Filter
open NumberField SevenSymmetry
local notation "R" => 𝓞 K

private theorem red_real {x y z : R} (hn : x*y*z≠0)
    (hreal : kappa ((x:K)/(z:K))=(x:K)/(z:K) ∧ kappa ((y:K)/(z:K))=(y:K)/(z:K)) :
    (ρ x-ρ y)^27*ρ z=(ρ x-ρ y)*(ρ z)^27 := by
  have hz : (z:K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr (right_ne_zero_of_mul hn)
  have aux (a : R) (hr : kappa ((a:K)/(z:K))=(a:K)/(z:K)) : conj a*z=a*conj z := by
    rw [map_div₀,div_eq_div_iff ((map_ne_zero_iff kappa kappa.injective).mpr hz) hz] at hr
    apply RingOfIntegers.ext
    rw [RingOfIntegers.coe_eq_algebraMap,RingOfIntegers.coe_eq_algebraMap,map_mul,map_mul]
    exact hr
  have he : conj (x-y)*z=(x-y)*conj z := by
    rw [map_sub,sub_mul,sub_mul,aux x hreal.1,aux y hreal.2]
  have h := congrArg ρ he
  rw [map_mul,map_mul,red_conj,red_conj,map_sub] at h
  exact h

theorem residue {D Δ c x y z : R} (hd : IsUnit D) (hw : D*Δ^3=49)
    (hs : x+y+z=0) (hc : IsCoprime x y) (hp : x*y*z=D*c^3) (hn : x*y*z≠0)
    (hxy : ¬ (3:R) ∣ x-y)
    (hreal : kappa ((x:K)/(z:K))=(x:K)/(z:K) ∧ kappa ((y:K)/(z:K))=(y:K)/(z:K))
    (h3 : ¬ (3:R) ∣ c) :
    (3:R) ∣ x*y*z-(x-y)^3 ∨ (3:R) ∣ x*y*z+(x-y)^3 := by
  obtain ⟨i,j,k,l,m,n,X,Y,Z,_,_,_,hg,hh,ht⟩ := triple hd hs hc hp
  have hs' := congrArg ρ hs
  rw [map_add,map_add,map_zero] at hs'
  have hd' := red_zero.not.mpr hxy
  rw [map_sub] at hd'
  have hn' : ρ x*ρ y*ρ z≠0 := by
    rw [← map_mul,← map_mul,hp,map_mul,map_pow]
    exact mul_ne_zero (hd.map ρ).ne_zero (pow_ne_zero _ (red_zero.not.mpr h3))
  have he := local_calc hs' hd' (sum_char hw hp h3 hg hh ht) (hg.sum hh ht hs)
    (red_real hn hreal) (slope_char i j k l) hn'
  rw [← red_zero,← red_zero,map_sub,map_add,map_mul,map_mul,map_pow,map_sub]
  exact he.imp sub_eq_zero.mpr (fun h ↦ by rw [h,neg_add_cancel])

end CyclotomicForms.Section6.Sept49Filter

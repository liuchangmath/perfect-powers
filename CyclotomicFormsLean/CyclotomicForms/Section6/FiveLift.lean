import CyclotomicForms.Section6.FiveFrame
import CyclotomicForms.Section6.FiveAnti
import CyclotomicForms.Section6.FivePrimitive
import CyclotomicForms.Section6.FiveLocal
import CyclotomicForms.Section6.FifteenExtract

/-! Orient the three factors so that the two conjugation conditions survive descent. -/
namespace CyclotomicForms.Section6.FiveLift
open NumberField FiveSymmetry FiveFrame FifteenBasis
local notation "R" => 𝓞 K
local notation "P" => FiveRotate.F

variable {A B C d c x y z : R}

def Fixed (x y z : R) : Prop :=
  kappa ((x:K)/(z:K)) = (x:K)/(z:K) ∧ kappa ((y:K)/(z:K)) = (y:K)/(z:K)

def Swapped (x y z : R) : Prop := kappa ((x:K)/(z:K)) = (y:K)/(z:K)

private theorem nz (h : z ≠ 0) : (z:K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr h

theorem Fixed.rot (h : Fixed x y z) (ht : Triple d C c x y z) : Fixed y z x := by
  have hx := nz ht.ne.1
  have hz := nz ht.ne.2.2
  have a : (y:K)/(x:K) = ((y:K)/(z:K))/((x:K)/(z:K)) := by field_simp
  have b : (z:K)/(x:K) = ((x:K)/(z:K))⁻¹ := by rw [inv_div]
  unfold Fixed
  rw [a,b,map_div₀,map_inv₀,h.1,h.2]
  exact ⟨rfl,rfl⟩

private theorem prepare (h : A^3+B^3=d*C^3) (hd : IsUnit d) (hC : C ≠ 0)
    (hp : IsCoprime A B) (hc : (3:R) ∣ C) :
    ∃ (c x y z : R) (u : K), Triple d C c x y z ∧ u ≠ 0 ∧
      (A:K) = u*P (x:K) (y:K) ∧ (B:K) = u*P (y:K) (x:K) := by
  obtain ⟨⟨H,hH⟩,h3⟩ := FivePrimitive.nine h hp hc
  have hHB : IsCoprime H B := (show IsCoprime (A+B) B by
    simpa using hp.add_mul_left_left 1).of_isCoprime_of_dvd_left (by rw [hH]; exact dvd_mul_left _ _)
  have hA : A = 9*H-B := by linear_combination hH
  obtain ⟨m,hm⟩ := hc
  have h' : (9*H-B)^3+B^3=d*(3*m)^3 := by rw [← hA,← hm,h]
  have he := FifteenExtract.extract hd h' hHB h3
  have ht : (3:𝓞 L) ∣ (3*f H*(2+w)-f B) - t (3*f H*(2+w)-f B) := by
    refine ⟨f H*(w-w^2),?_⟩
    simp only [map_sub,map_add,map_mul,map_ofNat,t_f,t_w]
    ring
  obtain ⟨e,x,y,hu,hxy⟩ := FifteenKernel.descend FiveLocal.prime3 he
    (FifteenExtract.cop_three h3) ht
  obtain ⟨ha,hb⟩ := forms hxy
  replace ha := hA.trans ha
  obtain ⟨c,htc⟩ := from_forms hd hC hp h ha hb
  refine ⟨c,x,y,-(x+y),e,htc,nz hu.ne_zero,?_,?_⟩
  · rw [ha]
    simp only [FiveRotate.F,RingOfIntegers.coe_eq_algebraMap,map_mul,map_sub,map_pow,map_ofNat]
  · rw [hb]
    simp only [FiveRotate.F,RingOfIntegers.coe_eq_algebraMap,map_mul,map_sub,map_pow,map_ofNat]

private theorem sum0 (ht : Triple d C c x y z) : (x:K)+(y:K)+(z:K)=0 := by
  simpa only [map_add,map_zero] using congrArg (algebraMap R K) ht.sum

private theorem cross {a b c : K} (hc : c ≠ 0) (h : kappa (a/c) = b/c) :
    kappa a*c = b*kappa c := by
  rw [map_div₀,div_eq_div_iff ((map_ne_zero_iff kappa kappa.injective).mpr hc) hc] at h
  exact h

theorem fixed (h : A^3+B^3=d*C^3) (hd : IsUnit d) (hC : C ≠ 0)
    (hp : IsCoprime A B) (hr : Fixed A B C)
    (hc : (3:R) ∣ C) :
    ∃ c x y z : R, Triple d C c x y z ∧ Fixed x y z := by
  obtain ⟨c,x,y,z,u,ht,hu,ha,hb⟩ := prepare h hd hC hp hc
  have he : kappa (A:K)*(B:K) = kappa (B:K)*(A:K) := by
    apply mul_right_cancel₀ (nz hC)
    linear_combination (B:K)*cross (nz hC) hr.1 - (A:K)*cross (nz hC) hr.2
  rw [ha,hb,map_mul,map_mul] at he
  refine ⟨c,x,y,z,ht,FiveRotate.real (sum0 ht) (nz ht.ne.1) (nz ht.ne.2.1) (nz ht.ne.2.2) ?_⟩
  apply mul_left_cancel₀ (mul_ne_zero ((map_ne_zero_iff kappa kappa.injective).mpr hu) hu)
  linear_combination he

theorem swapped (h : A^3+B^3=(1:R)*C^3) (hC : C ≠ 0)
    (hp : IsCoprime A B) (hr : Swapped A B C) :
    ∃ c x y z : R, Triple 1 C c x y z ∧ Swapped x y z := by
  have h0 := nz hC
  have hh : ((A:K)/(C:K))^3+((B:K)/(C:K))^3 = 1 := by
    have he := congrArg (algebraMap R K) h
    simp only [map_add,map_pow,one_mul] at he
    rw [div_pow,div_pow,← add_div,he,div_self (pow_ne_zero _ h0)]
  have hc := FiveAnti.anti_denominator hh hr (div_mul_cancel₀ _ h0) (div_mul_cancel₀ _ h0) hC hp
  obtain ⟨c,x,y,z,u,ht,hu,ha,hb⟩ := prepare h isUnit_one hC hp hc
  have hr' : kappa ((B:K)/(C:K)) = (A:K)/(C:K) := by
    unfold Swapped at hr
    rw [← hr,kappa_kappa]
  have he : kappa (A:K)*(A:K) = kappa (B:K)*(B:K) := by
    apply mul_right_cancel₀ h0
    linear_combination (A:K)*cross h0 hr - (B:K)*cross h0 hr'
  rw [ha,hb,map_mul,map_mul] at he
  have hrot := FiveRotate.anti (sum0 ht) (nz ht.ne.1) (nz ht.ne.2.1) (nz ht.ne.2.2) (by
    apply mul_left_cancel₀ (mul_ne_zero ((map_ne_zero_iff kappa kappa.injective).mpr hu) hu)
    linear_combination he)
  rcases hrot with h1|h2|h3
  · exact ⟨c,x,y,z,ht,h1⟩
  · exact ⟨c,y,z,x,ht.rot,h2⟩
  · exact ⟨c,z,x,y,ht.rot.rot,h3⟩

end CyclotomicForms.Section6.FiveLift

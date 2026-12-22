import CyclotomicForms.Section6.SeptFrame
import CyclotomicForms.Section6.SeptAnti
import CyclotomicForms.Section6.SeptPrimitive
import CyclotomicForms.Section6.SeptLocalThree
import CyclotomicForms.Section6.TwentyOneExtract

/-! Orient the three factors so that the two conjugation conditions survive descent. -/
namespace CyclotomicForms.Section6.SeptLift
open NumberField SevenSymmetry SeptFrame TwentyOneBasis
local notation "R" => 𝓞 K
local notation "P" => SeptRotate.F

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

structure Model (d A B C c x y z : R)  : Prop extends Triple d C c x y z where
  eqs : ∃ e : R, IsUnit e ∧ A=e*P x y ∧ B=e*P y x ∧ C=3*e*(x^2+x*y+y^2)*c

theorem Model.rot (h : Model d A B C c x y z) : Model d A B C c y z x := by
  obtain ⟨ht,e,hu,ha,hb,hh⟩ := h
  refine ⟨ht.rot,e,hu,?_,?_,?_⟩
  · rw [ha,eq_neg_of_add_eq_zero_right ht.sum]
    unfold SeptRotate.F
    ring
  · rw [hb,eq_neg_of_add_eq_zero_right ht.sum]
    unfold SeptRotate.F
    ring
  · rw [hh,eq_neg_of_add_eq_zero_right ht.sum]
    ring

theorem Model.field_forms (h : Model d A B C c x y z) :
    ∃ u : K, u ≠ 0 ∧ (A:K)=u*P (x:K) (y:K) ∧ (B:K)=u*P (y:K) (x:K) := by
  obtain ⟨e,hu,ha,hb,_⟩ := h.eqs
  refine ⟨e,nz hu.ne_zero,?_,?_⟩
  · rw [ha]
    simp only [SeptRotate.F,RingOfIntegers.coe_eq_algebraMap,map_mul,map_sub,map_pow,map_ofNat]
  · rw [hb]
    simp only [SeptRotate.F,RingOfIntegers.coe_eq_algebraMap,map_mul,map_sub,map_pow,map_ofNat]

private theorem prepare (h : A^3+B^3=d*C^3) (hd : IsUnit d) (hC : C ≠ 0)
    (hp : IsCoprime A B) (hc : (3:R) ∣ C) :
    ∃ c x y z : R, Model d A B C c x y z := by
  obtain ⟨⟨H,hH⟩,h3⟩ := SeptPrimitive.nine h hp hc
  have hHB : IsCoprime H B := (show IsCoprime (A+B) B by
    simpa using hp.add_mul_left_left 1).of_isCoprime_of_dvd_left (by rw [hH]; exact dvd_mul_left _ _)
  have hA : A = 9*H-B := by linear_combination hH
  obtain ⟨m,hm⟩ := hc
  have h' : (9*H-B)^3+B^3=d*(3*m)^3 := by rw [← hA,← hm,h]
  have he := TwentyOneExtract.extract hd h' hHB h3
  have ht : (3:𝓞 L) ∣ (3*f H*(2+w)-f B) - t (3*f H*(2+w)-f B) := by
    refine ⟨f H*(w-w^2),?_⟩
    simp only [map_sub,map_add,map_mul,map_ofNat,t_f,t_w]
    ring
  obtain ⟨e,x,y,hu,hxy⟩ := TwentyOneKernel.descend SeptLocalThree.prime3 he
    (TwentyOneExtract.cop_three h3) ht
  obtain ⟨ha,hb⟩ := forms hxy
  replace ha := hA.trans ha
  obtain ⟨c,htc,hh⟩ := from_forms hd hC h3 hp h ha hb
  exact ⟨c,x,y,-(x+y),htc,e,hu,ha,hb,hh⟩

private theorem sum0 (ht : Triple d C c x y z) : (x:K)+(y:K)+(z:K)=0 := by
  simpa only [map_add,map_zero] using congrArg (algebraMap R K) ht.sum

private theorem cross {a b c : K} (hc : c ≠ 0) (h : kappa (a/c) = b/c) :
    kappa a*c = b*kappa c := by
  rw [map_div₀,div_eq_div_iff ((map_ne_zero_iff kappa kappa.injective).mpr hc) hc] at h
  exact h

theorem fixed (h : A^3+B^3=d*C^3) (hd : IsUnit d) (hC : C ≠ 0)
    (hp : IsCoprime A B) (hr : Fixed A B C)
    (hc : (3:R) ∣ C) :
    ∃ c x y z : R, Model d A B C c x y z ∧ Fixed x y z := by
  obtain ⟨c,x,y,z,hm⟩ := prepare h hd hC hp hc
  have ht := hm.toTriple
  obtain ⟨u,hu,ha,hb⟩ := hm.field_forms
  have he : kappa (A:K)*(B:K) = kappa (B:K)*(A:K) := by
    apply mul_right_cancel₀ (nz hC)
    linear_combination (B:K)*cross (nz hC) hr.1 - (A:K)*cross (nz hC) hr.2
  rw [ha,hb,map_mul,map_mul] at he
  refine ⟨c,x,y,z,hm,SeptRotate.real (sum0 ht) (nz ht.ne.1) (nz ht.ne.2.1) (nz ht.ne.2.2) ?_⟩
  apply mul_left_cancel₀ (mul_ne_zero ((map_ne_zero_iff kappa kappa.injective).mpr hu) hu)
  linear_combination he

theorem swapped (h : A^3+B^3=d*C^3) (hd : IsUnit d) (hC : C ≠ 0)
    (hp : IsCoprime A B) (hr : Swapped A B C) (hc : (3:R) ∣ C) :
    ∃ c x y z : R, Model d A B C c x y z ∧ Swapped x y z := by
  have h0 := nz hC
  obtain ⟨c,x,y,z,hm⟩ := prepare h hd hC hp hc
  have ht := hm.toTriple
  obtain ⟨u,hu,ha,hb⟩ := hm.field_forms
  have hr' : kappa ((B:K)/(C:K)) = (A:K)/(C:K) := by
    unfold Swapped at hr
    rw [← hr,kappa_kappa]
  have he : kappa (A:K)*(A:K) = kappa (B:K)*(B:K) := by
    apply mul_right_cancel₀ h0
    linear_combination (A:K)*cross h0 hr - (B:K)*cross h0 hr'
  rw [ha,hb,map_mul,map_mul] at he
  have hrot := SeptRotate.anti (sum0 ht) (nz ht.ne.1) (nz ht.ne.2.1) (nz ht.ne.2.2) (by
    apply mul_left_cancel₀ (mul_ne_zero ((map_ne_zero_iff kappa kappa.injective).mpr hu) hu)
    linear_combination he)
  rcases hrot with h1|h2|h3
  · exact ⟨c,x,y,z,hm,h1⟩
  · exact ⟨c,y,z,x,hm.rot,h2⟩
  · exact ⟨c,z,x,y,hm.rot.rot,h3⟩

end CyclotomicForms.Section6.SeptLift

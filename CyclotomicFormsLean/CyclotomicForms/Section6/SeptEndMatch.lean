import CyclotomicForms.Section6.SeptEndUnits

/-! Matching two real unit factors. Equality of relative norms makes the
square of the unit quotient a cube. The unit quotient is then itself a cube. -/
namespace CyclotomicForms.Section6.SeptEnd
open NumberField SevenSymmetry
local notation "R" => 𝓞 K

private theorem norm_form {x e X : R} (hx : x ≠ 0) (he : kappa (e:K)=(e:K))
    (h : x=e*X^3) : ∃ A : K, A ≠ 0 ∧ kappa (x:K)*(x:K)=(e:K)^2*A^3 := by
  have hX : (X:K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr (by
    rintro rfl
    simp at h
    exact hx h)
  refine ⟨kappa (X:K)*(X:K),mul_ne_zero ((map_ne_zero_iff kappa kappa.injective).mpr hX) hX,?_⟩
  have hx' : (x:K) = (e:K)*(X:K)^3 := by
    simpa only [map_mul,map_pow] using congrArg (algebraMap R K) h
  rw [hx',map_mul,map_pow,he]
  ring

private theorem replace_unit {x y e f X Y : R} (he : IsUnit e)
    (heκ : kappa (e:K)=(e:K)) (hfκ : kappa (f:K)=(f:K))
    (hx : x ≠ 0) (hy : y ≠ 0)
    (hx' : x=e*X^3) (hy' : y=f*Y^3)
    (h : kappa (x:K)*(x:K)=kappa (y:K)*(y:K)) :
    ∃ Z : R, y=e*Z^3 := by
  obtain ⟨A,hA,hxA⟩ := norm_form hx heκ hx'
  obtain ⟨B,_,hyB⟩ := norm_form hy hfκ hy'
  rw [hxA,hyB] at h
  have hE : (e:K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr he.ne_zero
  let u : K := (f:K)*B/((e:K)*A)
  have hu : (e:K)*u^3 = (f:K) := by
    rw [show u = (f:K)*B/((e:K)*A) by rfl,div_pow,← mul_div_assoc,
      div_eq_iff (pow_ne_zero 3 (mul_ne_zero hE hA))]
    linear_combination -(e:K)*(f:K)*h
  obtain ⟨r,hr⟩ := he.exists_right_inv
  have hu' : IsIntegral R (u^3) := by
    refine IsIntegrallyClosed.isIntegral_iff.mpr ⟨r*f,?_⟩
    rw [map_mul]
    change (r:K)*(f:K) = u^3
    have hr' : (e:K)*(r:K) = 1 := by
      simpa only [map_mul,map_one] using congrArg (algebraMap R K) hr
    rw [← hu,mul_left_comm,← mul_assoc,hr',one_mul]
  obtain ⟨w,hw⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (by decide : 0 < 3) hu'
  have hfw : e*w^3 = f := by
    apply RingOfIntegers.ext
    rw [RingOfIntegers.coe_eq_algebraMap,map_mul,map_pow,hw]
    exact hu
  exact ⟨w*Y,by rw [hy',mul_pow,← mul_assoc,hfw]⟩

theorem aligned {d c x y z : R} (hd : IsUnit d) (hs : x+y+z=0)
    (hc : IsCoprime x y) (hp : x*y*z=d*c^3) (hn : x*y*z ≠ 0)
    (hr : kappa ((x:K)/(z:K))=(y:K)/(z:K)) :
    ∃ e X Y : R, IsUnit e ∧ x=e*X^3 ∧ y=e*Y^3 := by
  have hne : x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 := by simpa only [mul_ne_zero_iff,and_assoc] using hn
  have hxz : IsCoprime x z := by
    rw [eq_neg_of_add_eq_zero_right hs]
    simpa only [mul_one,add_comm] using (hc.add_mul_left_right 1).neg_right
  have hyz : IsCoprime y z := by
    rw [eq_neg_of_add_eq_zero_right hs]
    simpa only [mul_one] using (hc.symm.add_mul_left_right 1).neg_right
  obtain ⟨e,X,he,heκ,hx⟩ := factor hd (by rw [← mul_assoc,hp] : x*(y*z)=d*c^3)
    (hc.mul_right hxz)
  obtain ⟨f,Y,_,hfκ,hy⟩ := factor hd (by rw [mul_left_comm,← mul_assoc,hp] : y*(x*z)=d*c^3)
    (hc.symm.mul_right hyz)
  have hz : (z:K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hne.2.2
  have hs' : (x:K)+(y:K)+(z:K) = 0 := by
    simpa only [map_add,map_zero] using congrArg (algebraMap R K) hs
  have hκ := congrArg kappa hs'
  rw [map_add,map_add,map_zero] at hκ
  rw [map_div₀,div_eq_div_iff ((map_ne_zero_iff kappa kappa.injective).mpr hz) hz] at hr
  have heq : kappa (x:K)*(x:K)=kappa (y:K)*(y:K) := by
    linear_combination kappa (x:K)*hs' - (y:K)*hκ - hr
  obtain ⟨Z,hZ⟩ := replace_unit he heκ hfκ hne.1 hne.2.1 hx hy heq
  exact ⟨e,X,Z,he,hx,hZ⟩

end CyclotomicForms.Section6.SeptEnd

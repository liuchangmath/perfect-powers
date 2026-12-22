import CyclotomicForms.Section6.FifteenUnits
import CyclotomicForms.Section6.FifteenBasis

/-! The local condition modulo 3 forces the unit ambiguity in the cubic descent
to come from the fifth cyclotomic field. -/

namespace CyclotomicForms.Section6.FifteenKernel
open NumberField FiveSymmetry FifteenBasis FifteenData FifteenUnits
noncomputable section

local instance : IsCyclotomicExtension {15} ℚ L := CyclotomicField.isCyclotomicExtension 15 ℚ

private theorem delta (hp : Prime (3:𝓞 K)) : ¬ (3:𝓞 L) ∣ 1+2*w := by
  rintro ⟨v,hv⟩
  obtain ⟨a,b,rfl⟩ := coords v
  have h : f 1 + w * f 2 = f (3*a) + w * f (3*b) := by
    simp only [map_one,map_ofNat,map_mul]
    linear_combination hv
  exact hp.not_isUnit (isUnit_of_dvd_one ⟨a,(FifteenBasis.unique h).1⟩)

private theorem cube_fixed (v : 𝓞 L) : (3:𝓞 L) ∣ v^3 - (t v)^3 := by
  obtain ⟨a,b,rfl⟩ := coords v
  rw [map_add,map_mul,t_f,t_w,t_f]
  refine ⟨(w-w^2)*f a^2*f b+(w^2-w)*f a*f b^2,?_⟩
  have hw := w_primitive.pow_eq_one
  linear_combination -(3*w*f a*f b^2 + w^3*f b^3)*hw

private theorem fixed_factor {A V : 𝓞 L} (hc : IsCoprime (3:𝓞 L) (A*V))
    (ht : (3:𝓞 L) ∣ A*V - t (A*V)) (hv : (3:𝓞 L) ∣ V-t V) :
    (3:𝓞 L) ∣ A-t A := by
  apply (hc.of_isCoprime_of_dvd_right (dvd_mul_left V A)).dvd_of_dvd_mul_right
  rw [map_mul] at ht
  convert dvd_sub ht (hv.mul_left (t A)) using 1
  ring

theorem descend (hp : Prime (3:𝓞 K)) {T : 𝓞 L}
    (he : ∃ (u : (𝓞 L)ˣ) (v : 𝓞 L), T = (u : 𝓞 L)*v^3)
    (hc : IsCoprime (3:𝓞 L) T) (ht : (3:𝓞 L) ∣ T - t T) :
    ∃ (e a b : 𝓞 K), IsUnit e ∧ T = f e * (f a - w * f b)^3 := by
  obtain ⟨u,v,h⟩ := he
  obtain ⟨⟨i,j,k,l⟩,g,hg⟩ := cover primitive15 u
  let x := primitive.toInteger
  let e := (x+x^4)^l.val
  let y := (g : 𝓞 L)*v
  let A := expr (f x) w i.val j.val k.val
  have hT : T = A * (f e * y^3) := by
    rw [h,hg]
    simp only [A,x,e,y,map_pow,map_add,f_root,value,w,z,mul_pow]
    ring
  have hv : (3:𝓞 L) ∣ f e * y^3 - t (f e * y^3) := by
    rw [map_mul,t_f,map_pow t,← mul_sub]
    exact (cube_fixed y).mul_left _
  rw [hT] at hc ht
  have hd := fixed_factor hc ht hv
  have hta : t A = expr (f x) (-1-w) i.val j.val k.val := by
    simp only [A,expr,map_pow,map_mul,map_sub,map_one,t_f,t_w,
      show w^2 = -1-w by linear_combination w_poly]
  rw [hta] at hd
  have hx : (f x)^4+(f x)^3+(f x)^2+f x+1 = 0 := by
    have h0 := congrArg f (primitive.toInteger_isPrimitiveRoot.geom_sum_eq_zero (by decide))
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one,map_zero,
      map_add,map_pow,map_one] at h0
    dsimp [x]
    linear_combination h0
  obtain ⟨rfl,rfl,rfl⟩ := distinguish _ _ hx w_poly (delta hp) i j k hd
  obtain ⟨a,b,hb⟩ := coords y
  refine ⟨e,a,-b,?_,?_⟩
  · apply IsUnit.pow
    have hξ := primitive.toInteger_isPrimitiveRoot
    have h0 := hξ.geom_sum_eq_zero (by decide)
    norm_num [Finset.sum_range_succ] at h0
    apply IsUnit.of_mul_eq_one (1+x+x^4)
    dsimp [x]
    linear_combination h0 + (2+primitive.toInteger^3)*hξ.pow_eq_one
  · rw [hT,hb,map_neg,mul_neg,sub_neg_eq_add]
    simp [A,expr]

end
end CyclotomicForms.Section6.FifteenKernel

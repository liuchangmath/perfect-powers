import CyclotomicForms.Squares.LocalMixedForm

/-! At an inactive place put x = d z² and x+a = c r². When 1/r is
integral, the projective identity d(z/r)² + a(1/r)² = c gives the
leading coefficient without separating integral and negative x. -/
namespace CyclotomicForms.SquareDescent.LocalParams
open SevenSquareHalf WeierstrassCurve.Affine
variable {K k : Type*} [Field K] [Field k] [CharZero K]
  {a b x z r d c : K} {p : Place K k} {e : k} (L : LocalParams a b p)
include L

theorem mixed_ratio (hd : p.SqUnit d) (hc : p.Form c e) (he : e ≠ 0)
    (hr : r ≠ 0) (hg : r⁻¹ ∈ p.O) (hx : x=d*z^2) (ha : x+a=c*r^2) :
    ∃ X, p.Red x X ∧ e=1/(1+X) := by
  let g := r⁻¹
  let h := z*g
  have h0 : d*h^2 + a*g^2 = c := by
    have heq : d*z^2+a=c*r^2 := hx ▸ ha
    rw [show d*h^2+a*g^2=(d*z^2+a)*g^2 by unfold h; ring,heq]
    unfold g
    field_simp
  obtain ⟨m,u,M,hm,hM,hu,hd⟩ := hd
  obtain ⟨l,j,v,T,I,hl,hT,hj,hI,hv,hc⟩ := hc
  obtain ⟨G,hg'⟩ := Place.red_of_mem (show g ∈ p.O from hg)
  obtain ⟨_,hu'⟩ := Place.red_of_mem hu
  obtain ⟨_,hv'⟩ := Place.red_of_mem hv
  have hd' : p.Red d (M^2) := by
    rw [hd]
    simpa only [zero_mul,add_zero] using (hm.pow 2).add (p.four.mul hu')
  have hc' : p.Red c (T^2) := by
    rw [hc]
    simpa only [zero_mul,add_zero,mul_one] using
      ((hl.pow 2).mul (p.one.add (p.two.mul hj))).add (p.four.mul hv')
  have hh : h ∈ p.O := by
    apply Place.integral_of_sq
    have hdn : d ≠ 0 := hd'.ne (pow_ne_zero 2 hM)
    rw [show h^2=(c-a*g^2)/d by rw [← h0,add_sub_cancel_right,mul_div_cancel_left₀ _ hdn]]
    exact ((hc'.sub (L.ra.mul (hg'.pow 2))).div hd' (pow_ne_zero 2 hM)).mem
  have hQ : T^2*I-G*T=0 := by
    refine Place.red_sq_cancel (p.O.mul_mem hm.mem hh) (p.O.add_mem hg hl.mem)
      (((hl.pow 2).mul hj).sub (hg'.mul hl)) (u := v-u*h^2-((a+1)/4)*g^2) ?_ ?_
    · exact p.O.sub_mem (p.O.sub_mem hv (p.O.mul_mem hu (p.O.pow_mem hh _)))
        (p.O.mul_mem L.hA.mem (p.O.pow_mem hg _))
    · rw [hd,hc] at h0
      linear_combination h0
  have hGI : G=T*I := by
    apply mul_right_cancel₀ hT
    linear_combination -hQ
  have hI0 : I ≠ 0 := by intro hz; exact he (by rw [← hI,hz]; norm_num)
  subst G
  have hg0 := mul_ne_zero hT hI0
  have hh' := (hc'.div (hg'.pow 2) (pow_ne_zero 2 hg0)).sub L.ra
  have hx' : c/g^2-a=x := by
    apply sub_eq_iff_eq_add.mpr
    rw [ha]
    unfold g
    field_simp
  rw [hx'] at hh'
  refine ⟨_,hh',?_⟩
  rw [← hI,show 1+(T^2/(T*I)^2-1)=T^2/(T*I)^2 by ring]
  field_simp

end CyclotomicForms.SquareDescent.LocalParams

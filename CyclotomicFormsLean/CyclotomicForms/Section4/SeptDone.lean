import CyclotomicForms.Section4.SeptFactor
import CyclotomicForms.Section4.SeptLocal
import CyclotomicForms.Section4.SeptFixed
import CyclotomicForms.Section4.SeptSign
import CyclotomicForms.Section4.SeptDouble
import CyclotomicForms.Section1.SquareTransfer

/-! A direct descent for the ramified square at 7. We use no rank calculation.
The elliptic quotient has no affine rational points: each point would admit a
rational half of strictly smaller 2-adic denominator depth. -/
namespace CyclotomicForms.Sept
open NumberField Section6.SevenSymmetry

theorem square_root {x y : ℚ} (h : y^2 = E x) :
    ∃ a : K, kappa a = a ∧ (x:K)-R₀ = a^2 := by
  obtain ⟨A,B,C,hc,hb,hx,he,h7,hm⟩ := integral h
  obtain ⟨i,j,k,b,hi,hj,hk,hf⟩ := factor hc h7 he
  obtain ⟨rfl,rfl⟩ := local_filter hi hj hk hm hf
  rw [pow_zero,pow_zero,one_mul,one_mul] at hf
  have hs : (A:K)-R₀*(B:K)^2 = (θ^2-2)^k * (b:K)^2 := by
    simpa only [R₀,θ,map_sub,map_mul,map_pow,map_ofNat,map_intCast] using
      congrArg (algebraMap (𝓞 K) K) hf
  refine ⟨(b:K) / B,real_sqrt h hk ?_⟩
  rw [hx]
  push_cast
  have hb' : (B:K) ≠ 0 := by exact_mod_cast hb
  rw [div_pow,← mul_div_assoc,← hs,sub_div,mul_div_cancel_right₀ _ (pow_ne_zero 2 hb')]

private theorem distinct {a b c : K} (x : K)
    (ha : x-a^2 = R₀) (hb : x-b^2 = R₁) (hc : x-c^2 = R₂) :
    (a+b)*(b+c)*(c+a) ≠ 0 := by
  intro h
  apply discR
  rw [← ha,← hb,← hc]
  linear_combination (b-a)*(c-b)*(a-c)*h

theorem half {x y : ℚ} (h : y^2 = E x) : ∃ u v : ℚ, v^2 = E u ∧ x = dbl u := by
  obtain ⟨a,hr,ha⟩ := square_root h
  have h₀ : (x:K)-a^2 = R₀ := by rw [← ha,sub_sub_cancel]
  have h₁ := congrArg sigma h₀
  rw [map_sub,map_ratCast,map_pow,sigma_R₀] at h₁
  have h₂ := congrArg sigma h₁
  rw [map_sub,map_ratCast,map_pow,sigma_R₁] at h₂
  obtain ⟨u,hu⟩ := fixed_rat
    (b := (x:K) + a*sigma a + sigma a*sigma (sigma a) + sigma (sigma a)*a)
    (by simp only [map_add,map_mul,map_ratCast,sigma_cube]; ring)
    (by simp only [map_add,map_mul,map_ratCast,commute,hr])
  obtain ⟨v,hv⟩ := fixed_rat
    (b := (a+sigma a)*(sigma a+sigma (sigma a))*(sigma (sigma a)+a))
    (by simp only [map_add,map_mul,sigma_cube]; ring)
    (by simp only [map_add,map_mul,commute,hr])
  have hh := half_formula (by rw [h₀,h₁,h₂]; exact sumR) (by rw [h₀,h₁,h₂]; exact pairR)
    (by rw [h₀,h₁,h₂]; exact prodR) hu hv (distinct _ h₀ h₁ h₂)
  exact ⟨u,v,hh.1,by exact_mod_cast hh.2⟩

theorem no_affine {x y : ℚ} (h : y^2 = E x) : False := by
  induction x using (measure depth).wf.induction generalizing y with
  | h x ih =>
    obtain ⟨u,v,hv,hd⟩ := half h
    exact ih u (show depth u < depth x by rw [hd]; exact depth_dbl hv) hv

/-- The two points over t = 1 both occur. -/
theorem rational_twist (t W : ℚ) : Phi 7 t = 7*W^2 ↔ t = 1 ∧ (W = 1 ∨ W = -1) := by
  constructor
  · intro h
    have ht : t = 1 := by
      by_contra hne
      have hd := sub_ne_zero.mpr hne
      apply no_affine (x := 49*t/(t-1)^2) (y := 343*W/(t-1)^3)
      have h₁ : (t-1)^6 * E (49*t/(t-1)^2) = 16807*Phi 7 t := by
        simp only [E,Phi,Finset.sum_range_succ,Finset.sum_range_zero]
        field_simp
        ring
      apply mul_left_cancel₀ (pow_ne_zero 6 hd)
      rw [h₁,h]
      field_simp
      ring
    subst t
    norm_num [Phi,Finset.sum_range_succ] at h
    exact ⟨rfl,h⟩
  · rintro ⟨rfl,rfl|rfl⟩ <;> norm_num [Phi,Finset.sum_range_succ]

theorem no_twisted_square {x y z : ℤ} (h : IsSolution 7 x y z 1 2) : False := by
  have hh := h.to_rational_square
  rw [pow_one] at hh
  have ht := ((rational_twist _ _).mp hh).1
  rw [div_eq_iff (by exact_mod_cast h.y_ne_zero),one_mul] at ht
  have he : -x = y := by exact_mod_cast ht
  exact h.add_ne_zero (by omega)

end CyclotomicForms.Sept

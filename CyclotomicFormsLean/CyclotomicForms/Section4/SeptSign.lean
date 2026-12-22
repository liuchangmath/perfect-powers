import CyclotomicForms.Section4.SeptGalois
import CyclotomicForms.Section4.SeptPositive
import CyclotomicForms.Section4.SeptRat

/-! The real obstruction. A weighted sum of the three conjugate equations
eliminates the abscissa. In the second unit class the result would be a sum
of three real squares equal to −343. -/
namespace CyclotomicForms.Sept
open Section6.SevenSymmetry
noncomputable section

private theorem vv : (θ^2-2)*(1-θ-θ^2)*θ = 1 := by
  linear_combination (1-θ^2)*cubicθ

private theorem sigma_eq {x : ℚ} {a : K} {k : ℕ}
    (ha : (x:K) - R₀ = (θ^2-2)^k * a^2) :
    (x:K) - R₁ = (1-θ-θ^2)^k * (sigma a)^2 ∧
    (x:K) - R₂ = θ^k * (sigma (sigma a))^2 := by
  have hb := congrArg sigma ha
  rw [map_sub,map_ratCast,sigma_R₀,map_mul,map_pow,sigma_v,map_pow] at hb
  have hc := congrArg sigma hb
  rw [map_sub,map_ratCast,sigma_R₁,map_mul,map_pow,sigma_u,map_pow] at hc
  exact ⟨hb,hc⟩

/-- The three square roots have rational product up to sign. As their
complex-conjugation signs coincide, all three are real. -/
private theorem is_real {x y : ℚ} {a : K} {k : ℕ} (h : y^2 = E x)
    (ha : (x:K)-R₀ = (θ^2-2)^k * a^2) : kappa a = a := by
  obtain ⟨hb,hc⟩ := sigma_eq ha
  have hp : (a*sigma a*sigma (sigma a))^2 = (y:K)^2 := by
    rw [← Rat.cast_pow,h,← evalR,ha,hb,hc]
    have hv := congrArg (fun z : K => z^k) vv
    simp only [mul_pow,one_pow] at hv
    linear_combination -a^2*(sigma a)^2*(sigma (sigma a))^2*hv
  have hr : kappa (a*sigma a*sigma (sigma a)) = a*sigma a*sigma (sigma a) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hp with e|e <;> rw [e] <;> simp
  have hk := congrArg kappa ha
  rw [map_sub,map_ratCast,kappa_R₀,map_mul,map_pow,map_sub,map_pow,kappa_theta,
    map_ofNat,map_pow,ha] at hk
  have hn : θ^2-2 ≠ 0 := by intro hz; have h₁ := vv; rw [hz,zero_mul,zero_mul] at h₁; exact zero_ne_one h₁
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀ (pow_ne_zero k hn) hk.symm) with h'|h'
  · exact h'
  rw [map_mul,map_mul,commute,commute,commute,h',map_neg,map_neg] at hr
  have hz : a*sigma a*sigma (sigma a) = 0 := by
    linear_combination (-1/2:K)*hr
  have hy : y^2 = 0 := by
    rw [hz,zero_pow (by decide)] at hp
    exact_mod_cast hp.symm
  exact (E_ne h (h.symm.trans hy)).elim

set_option maxHeartbeats 1000000
private theorem bad_sign {x a b c : K}
    (ha : x-R₀ = (θ^2-2)*a^2) (hb : x-R₁ = (1-θ-θ^2)*b^2) (hc : x-R₂ = θ*c^2) :
    ((θ^2-θ-2)*a)^2 + ((-2*θ^2-θ+3)*b)^2 + ((θ^2+2*θ-1)*c)^2 = -343 := by
  rw [R₀_eq] at ha
  rw [R₁_eq] at hb
  rw [R₂_eq] at hc
  linear_combination -(θ^2-4*θ-3)*ha - (-5*θ^2-θ+8)*hb - (4*θ^2+5*θ-5)*hc +
    (2*a^2+(-θ-1)*b^2+(θ-1)*c^2-(7*θ^3-91*θ^2+84*θ+91))*cubicθ

theorem real_sqrt {x y : ℚ} {a : K} {k : ℕ} (h : y^2 = E x)
    (hk : k < 2) (ha : (x:K)-R₀ = (θ^2-2)^k * a^2) :
    kappa a = a ∧ (x:K)-R₀ = a^2 := by
  have hr := is_real h ha
  refine ⟨hr,?_⟩
  rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
  · simpa using ha
  obtain ⟨hb,hc⟩ := sigma_eq ha
  rw [pow_one] at ha hb hc
  exfalso
  refine positive ?_ ?_ ?_ (bad_sign ha hb hc) <;>
    simp only [map_mul,map_pow,map_sub,map_neg,map_add,map_ofNat,map_one,kappa_theta,commute,hr]

end
end CyclotomicForms.Sept

import CyclotomicForms.Section4.SeptDefs
import CyclotomicForms.Section4.SeptRatDefs

/-! The roots in the real cubic subfield and the two actions used for descent. -/
namespace CyclotomicForms.Sept
open NumberField Section6.SevenSymmetry
local instance : IsCyclotomicExtension {7} ℚ K := CyclotomicField.isCyclotomicExtension 7 ℚ
noncomputable section

def θ : K := t
def R₀ : K := alpha t
def R₁ : K := alpha (t^2-2)
def R₂ : K := alpha (1-t-t^2)

theorem sumR : R₀ + R₁ + R₂ = -98 := by
  simpa only [R₀,R₁,R₂,map_add,map_neg,map_ofNat] using
    congrArg (algebraMap (𝓞 K) K) roots_sum

theorem pairR : R₀*R₁ + R₁*R₂ + R₂*R₀ = 2401 := by
  simpa only [R₀,R₁,R₂,map_add,map_mul,map_ofNat] using
    congrArg (algebraMap (𝓞 K) K) roots_pair

theorem prodR : R₀*R₁*R₂ = -16807 := by
  simpa only [R₀,R₁,R₂,map_mul,map_neg,map_ofNat] using
    congrArg (algebraMap (𝓞 K) K) roots_prod

theorem discR : (R₀-R₁)*(R₁-R₂)*(R₂-R₀) ≠ 0 := by
  have h : (R₀-R₁)*(R₁-R₂)*(R₂-R₀) = (7:K)^5 := by
    simpa only [R₀,R₁,R₂,map_sub,map_mul,map_pow,map_ofNat] using
      congrArg (algebraMap (𝓞 K) K) disc_eq
  rw [h]
  norm_num

theorem evalR (x : ℚ) : ((x:K)-R₀)*(x-R₁)*(x-R₂) = (E x : K) := by
  unfold E
  push_cast
  linear_combination -(x:K)^2*sumR + (x:K)*pairR - prodR

theorem cubicθ : θ^3+θ^2-2*θ-1 = 0 := by
  simpa only [θ,map_add,map_sub,map_mul,map_pow,map_ofNat,map_one,map_zero] using
    congrArg (algebraMap (𝓞 K) K) t_cubic

theorem R₀_eq : R₀ = -7*(θ^2+3*θ+4) := by
  change algebraMap (𝓞 K) K (alpha t) = _
  simp only [alpha,map_add,map_mul,map_neg,map_pow,map_ofNat,θ]

theorem R₁_eq : R₁ = -7*((θ^2-2)^2+3*(θ^2-2)+4) := by
  change algebraMap (𝓞 K) K (alpha (t^2-2)) = _
  simp only [alpha,map_add,map_mul,map_neg,map_pow,map_ofNat,map_sub,θ]

theorem R₂_eq : R₂ = -7*((1-θ-θ^2)^2+3*(1-θ-θ^2)+4) := by
  change algebraMap (𝓞 K) K (alpha (1-t-t^2)) = _
  simp only [alpha,map_add,map_mul,map_neg,map_pow,map_ofNat,map_sub,map_one,θ]

theorem sigma_cube (a : K) : sigma (sigma (sigma a)) = a := by
  have h : sigma.toAlgHom.comp (sigma.toAlgHom.comp sigma.toAlgHom) = AlgHom.id ℚ K := by
    apply (primitive.powerBasis ℚ).algHom_ext
    rw [primitive.powerBasis_gen ℚ]
    change sigma (sigma (sigma root)) = root
    rw [sigma_apply,map_pow,sigma_apply,map_pow,map_pow,sigma_apply,← pow_mul,← pow_mul,
      show 2*2*2 = 7+1 by decide, pow_succ,primitive.pow_eq_one,one_mul]
  exact DFunLike.congr_fun h a

theorem commute (a : K) : kappa (sigma a) = sigma (kappa a) := by
  have h : kappa.toAlgHom.comp sigma.toAlgHom = sigma.toAlgHom.comp kappa.toAlgHom := by
    apply (primitive.powerBasis ℚ).algHom_ext
    rw [primitive.powerBasis_gen ℚ]
    change kappa (sigma root) = sigma (kappa root)
    rw [sigma_apply,kappa_apply,map_pow,map_pow,kappa_apply,sigma_apply,← pow_mul,← pow_mul]
  exact DFunLike.congr_fun h a

theorem theta_eq : θ = root+root^6 := by
  change algebraMap (𝓞 K) K (w+w^6) = _
  rw [map_add,map_pow]
  rfl

theorem kappa_theta : kappa θ = θ := by
  rw [theta_eq,map_add,map_pow,kappa_apply,← pow_mul,
    show 6*6 = 7*5+1 by decide, pow_succ root (7*5),pow_mul,primitive.pow_eq_one,one_pow,one_mul,add_comm]

theorem sigma_theta : sigma θ = θ^2-2 := by
  rw [theta_eq,map_add,map_pow,sigma_apply]
  linear_combination -2 * primitive.pow_eq_one

theorem sigma_v : sigma (θ^2-2) = 1-θ-θ^2 := by
  rw [map_sub,map_pow,map_ofNat,sigma_theta]
  linear_combination (θ-1)*cubicθ

theorem sigma_u : sigma (1-θ-θ^2) = θ := by
  rw [← sigma_v,← sigma_theta,sigma_cube]

theorem sigma_R₀ : sigma R₀ = R₁ := by
  simp only [R₀_eq,R₁_eq,map_mul,map_neg,map_add,map_pow,map_ofNat,sigma_theta]

theorem sigma_R₁ : sigma R₁ = R₂ := by
  rw [R₁_eq,R₂_eq,map_mul,map_neg,map_ofNat,map_add,map_add,map_pow,sigma_v,
    map_mul,map_ofNat,sigma_v,map_ofNat]

theorem kappa_R₀ : kappa R₀ = R₀ := by
  simp only [R₀_eq,map_mul,map_neg,map_add,map_pow,map_ofNat,kappa_theta]

end
end CyclotomicForms.Sept

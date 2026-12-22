import CyclotomicForms.Section6.SevenUnit
import CyclotomicForms.Section6.SevenFilter
import CyclotomicForms.Section6.SevenSymmetry
import CyclotomicForms.Section6.SevenDiagonal

/-! §6. The three permitted combinations of the unit exponent and
ramification, together with the conditional conclusion on each branch. -/
namespace CyclotomicForms.Section6
open NumberField
variable {x y z : ℤ} {ε : ℕ}

theorem cube_unit_seven {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {7} ℚ K]
    {ξ : K} (hs : IsSolution 7 x y z ε 3) (hξ : IsPrimitiveRoot ξ 7) :
    ∃ (h : ℕ) (d : ℚ) (β : K), (h=0 ∨ (ε=0 ∧ h=1)) ∧ d ≠ 0 ∧ β ≠ 0 ∧
      (x:K)+ξ*y = (1-ξ)^ε * (d:K) * (1+ξ)^h * β^3 := by
  obtain ⟨u,c,hc⟩ := hs.cyclotomic_factor_seven hξ
  obtain ⟨a,b,g,ha,hb,hg⟩ := seven_cube_units hξ u
  rw [hg] at hc
  have he : (x:K)+ξ*y = (1-ξ)^ε * ((1+ξ)^a * (1+ξ+ξ^2)^b) * ((g*c:𝓞 K):K)^3 := by
    have ht := congrArg (algebraMap (𝓞 K) K) hc
    simp only [map_add,map_sub,map_mul,map_intCast,map_one,map_pow] at ht
    rw [mul_comm ξ]
    change (x:K)+(y:K)*((hξ.toInteger:𝓞 K):K) = _
    rw [show ((hξ.toInteger:𝓞 K):K) = algebraMap (𝓞 K) K hξ.toInteger from rfl,ht]
    change ((1+ξ)^a * (1+ξ+ξ^2)^b * (g:K)^3 * (c:K)^3) * (1-ξ)^ε = _
    rw [show ((g*c:𝓞 K):K) = (g:K)*(c:K) from rfl,mul_pow]
    ring
  exact seven_scale hs hξ ha hb (seven_cube_filter hs hξ ha hb he) he

open SevenSymmetry
local instance : IsCyclotomicExtension {7} ℚ SevenSymmetry.K :=
  CyclotomicField.isCyclotomicExtension 7 ℚ

theorem trivial_seven_cube_of_minor (hr : SevenReality) (hf : FixedMinor)
    (hs : IsSolution 7 x y z ε 3) : IsTrivialSolution x y z ε 3 := by
  obtain ⟨h,d,β,hh,hd,hb,he⟩ := cube_unit_seven hs primitive
  by_cases h₀ : ε=0 ∧ h=0
  · obtain ⟨rfl,rfl⟩ := h₀
    rw [pow_zero,pow_zero,one_mul,mul_one] at he
    exact (cube_seven_zero hs.x_ne_zero hs.y_ne_zero primitive sigma kappa
      sigma_apply kappa_apply hf hd hb he).elim
  have hc : (ε=0 ∧ h=1) ∨ (ε=1 ∧ h=0) := by have := hs.hε; omega
  exact hs.trivial_of_abs_eq (cube_seven_diagonal primitive sigma kappa sigma_apply
    kappa_apply kappa_kappa hr hd hb hc he)
end CyclotomicForms.Section6

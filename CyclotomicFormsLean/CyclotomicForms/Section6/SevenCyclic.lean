import CyclotomicForms.Section6.SevenCyclicMap
import CyclotomicForms.Section6.SevenCyclicCoeff
import CyclotomicForms.Section6.SevenExceptional
import CyclotomicForms.Section6.CubeSevenCurves

/-! A coordinate proof of the cyclic step in §6. The Fermat cubic is
obtained by an explicit rational map. Its two coordinates recover the
minor needed in the original equation, including the exceptional locus. -/
namespace CyclotomicForms.Section6
open SevenCyclicMap
variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {7} ℚ K]
  {ξ u A B C Q : K}

private theorem cyclic_minor (hξ : IsPrimitiveRoot ξ 7) (σ : K ≃ₐ[ℚ] K)
    (hr : ∀ a b : K, a^3+b^3 = 49 → σ a = a)
    (hu : u ≠ 0) (hu' : u ≠ 1) (hcu : ∀ a : K, a^3 ≠ u)
    (hs : σ u = (u-1)/u) (hq : Q^3*(u*(u-1))=49)
    (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0) (h : u*A^3+(1-u)*B^3=C^3) :
    σ A*C = B*σ B := by
  by_cases hd : A*C = B^2
  · obtain ⟨h₁,h₂⟩ := SevenCyclic.exceptional hξ hcu ha hb h hd
    rw [h₁,h₂,mul_comm]
  have hd' : σ A*σ C ≠ (σ B)^2 := by
    rw [← map_mul,← map_pow]
    exact σ.injective.ne hd
  obtain ⟨hn,hq'⟩ := SevenCyclic.scale_action hξ σ hu hu' hs hq
  have he : (Q*f u A B C)^3 + (Q*g u A B C)^3 = 49 := by
    rw [mul_pow,mul_pow,← mul_add,SevenCyclicMap.norm_eq hd h,hq]
  have hf := hr _ _ he
  have hg := hr (Q*g u A B C) (Q*f u A B C) (by rw [add_comm]; exact he)
  have h' := congrArg σ h
  simp only [map_add,map_sub,map_mul,map_pow,map_one,hs] at h'
  apply SevenCyclicMap.recover hu hcu hc hd hd' h'
  · apply mul_left_cancel₀ hn
    rw [← hf,map_mul,hq',mul_comm (-u) Q,mul_assoc]
    simp only [f,map_div₀,map_sub,map_neg,map_pow,map_mul,hs]
  · apply mul_left_cancel₀ hn
    rw [← hg,map_mul,hq',mul_comm (-u) Q,mul_assoc]
    simp only [g,map_div₀,map_sub,map_add,map_pow,map_mul,hs]

theorem seven_fixed_of_fermat (hξ : IsPrimitiveRoot ξ 7) (σ : K ≃ₐ[ℚ] K)
    (hσ : σ ξ = ξ^2) (hr : ∀ a b : K, a^3+b^3 = 49 → σ a = a) :
    SevenFixedMinor ξ σ := by
  intro X Y Z hX hY hZ he
  obtain ⟨hu,hu',hcu,hs,Q,hq⟩ := seven_cyclic_coeff hξ σ hσ
  have hn := hξ.ne_zero (by decide)
  have hm := cyclic_minor hξ σ hr hu hu' hcu hs hq
    (div_ne_zero hX hn) (mul_ne_zero hY hn) (div_ne_zero hZ (pow_ne_zero 2 hn))
    (seven_cyclic_equation hξ he)
  rw [map_div₀,map_mul,hσ] at hm
  field_simp at hm
  linear_combination hm + Y*σ Y*hξ.pow_eq_one

namespace SevenSymmetry
def Fixed49 : Prop :=
  ∀ a b : SevenSymmetry.K, a^3+b^3 = 49 → sigma a = a
end SevenSymmetry

open SevenSymmetry
local instance : IsCyclotomicExtension {7} ℚ SevenSymmetry.K :=
  CyclotomicField.isCyclotomicExtension 7 ℚ

theorem trivial_seven_cube_of_curves (h₇ : SevenReality) (h₄₉ : Fixed49)
    {x y z : ℤ} {ε : ℕ} (hs : IsSolution 7 x y z ε 3) :
    IsTrivialSolution x y z ε 3 :=
  trivial_seven_cube_of_minor h₇ (seven_fixed_of_fermat primitive sigma sigma_apply h₄₉) hs

end CyclotomicForms.Section6

import CyclotomicForms.Section6.TwentyOnePID
import CyclotomicForms.Section6.TwentyOneBasis

/-!
# Extracting the cube in the twenty-first cyclotomic field

After removing the factor 27 the equation splits into H and two
conjugate factors. Coprimality with 3 separates the conjugate factors
because the square of their root difference is -3.
-/
namespace CyclotomicForms.Section6.TwentyOneExtract
open NumberField SevenSymmetry TwentyOneBasis

local instance : IsCyclotomicExtension {21} ℚ L := CyclotomicField.isCyclotomicExtension 21 ℚ

variable {H B c d : 𝓞 K}

theorem cop_three (h3 : IsCoprime (3:𝓞 K) B) :
    IsCoprime (3:𝓞 L) (3*f H*(2+w)-f B) := by
  have hm := h3.map f
  rw [map_ofNat] at hm
  rw [sub_eq_add_neg,mul_assoc]
  exact hm.neg_right.mul_add_left_right _

private theorem cop_factors (hHB : IsCoprime H B) (h3 : IsCoprime (3:𝓞 K) B) :
    IsCoprime (3*f H*(2+w)-f B) (f H * (3*f H*(1-w)-f B)) := by
  let T := 3*f H*(2+w)-f B
  have hT : IsCoprime T (3:𝓞 L) := (cop_three h3).symm
  have hh : IsCoprime T (f H) := by
    unfold T
    rw [mul_comm 3, mul_assoc, sub_eq_add_neg]
    exact ((hHB.map f).neg_right.mul_add_left_right _).symm
  have hω : IsCoprime T (1+2*w) := by
    apply (IsCoprime.pow_right_iff (by decide : 0 < 2)).mp
    rw [show (1+2*w)^2 = -3 by linear_combination 4*w_poly]
    exact hT.neg_right
  have ht := ((hT.mul_right hh).mul_right hω).neg_right.add_mul_right_right 1
  rw [show -(3*f H*(1+2*w))+1*T = 3*f H*(1-w)-f B by unfold T; ring] at ht
  exact hh.mul_right ht

private theorem split (h : (9*H-B)^3+B^3=d*(3*c)^3) :
    (3*f H*(2+w)-f B) * (f H * (3*f H*(1-w)-f B)) = f d * (f c)^3 := by
  have he := congrArg f h
  simp only [map_add,map_mul,map_sub,map_pow,map_ofNat] at he
  apply mul_left_cancel₀ (by norm_num : (27:𝓞 L) ≠ 0)
  linear_combination he - 243*(f H)^3*w_poly

/-- The first conjugate factor is a cube up to an integral unit. -/
theorem extract (hd : IsUnit d) (h : (9*H-B)^3+B^3=d*(3*c)^3)
    (hHB : IsCoprime H B) (h3 : IsCoprime (3:𝓞 K) B) :
    ∃ (u : (𝓞 L)ˣ) (v : 𝓞 L), 3*f H*(2+w)-f B = (u : 𝓞 L)*v^3 := by
  let : IsPrincipalIdealRing (𝓞 L) :=
    classNumber_eq_one_iff.mp (classNumber_twentyone L)
  have hu := hd.map f
  have ha : Associated ((f c)^3) ((3*f H*(2+w)-f B) * (f H * (3*f H*(1-w)-f B))) := by
    rw [split h]
    exact ⟨hu.unit,by rw [hu.unit_spec,mul_comm]⟩
  obtain ⟨v,u,he⟩ := exists_associated_pow_of_associated_pow_mul (cop_factors hHB h3) ha
  exact ⟨u,v,he.symm.trans (mul_comm _ _)⟩

end CyclotomicForms.Section6.TwentyOneExtract

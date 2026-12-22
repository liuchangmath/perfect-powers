module

public import CyclotomicForms.Squares.SevenSquareKummer
import all CyclotomicForms.Squares.SevenSquareHalf
import Mathlib.Tactic.LinearCombination

/-! Explicit chord formula used in the dyadic estimates. -/
public section
namespace CyclotomicForms.SquareDescent
open SevenSquareHalf SevenSquareKummer WeierstrassCurve.Affine

variable {K : Type*} [Field K] [DecidableEq K] {a b x y u w : K}

theorem ordinate_ne_of_double (h : (E a b).Nonsingular x y)
    (hd : (2:ℕ) • Point.some x y h ≠ 0) : y ≠ 0 := by
  rintro rfl
  apply hd
  rw [two_nsmul]
  apply Point.add_self_of_Y_eq
  simp [negY,E]

theorem chord (hU : (E a b).Nonsingular u w) (hV : (E a b).Nonsingular x y)
    (hu : w^2=u*(u+a)*(u+b)) (hx : y^2=x*(x+a)*(x+b)) (hne : u ≠ x) :
    ∃ z t : K, ∃ h : (E a b).Nonsingular z t,
      Point.some u w hU + Point.some x y hV = Point.some z t h ∧
      (z-u)*(x-u)^2=deriv a b u*(x-u)+2*w^2-2*w*y := by
  refine ⟨_,_,_,Point.add_of_X_ne hne,?_⟩
  rw [addX_of_X_ne hne]
  simp only [deriv,E,zero_mul,add_zero]
  have hn := sub_ne_zero.mpr hne
  rw [← neg_sub u x,neg_sq]
  field_simp
  linear_combination hx - hu

end CyclotomicForms.SquareDescent

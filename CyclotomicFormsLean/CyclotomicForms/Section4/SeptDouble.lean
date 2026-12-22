import CyclotomicForms.Section4.SeptRatDefs
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Algebraic verification of halving on the twisted seventh-form curve. -/
namespace CyclotomicForms.Sept

/-- Once the two symmetric expressions are rational, they give a rational
point whose double has the original abscissa. -/
theorem half_formula {L : Type*} [Field L] [CharZero L] {x a b c : L} {u v : ℚ}
    (hs : (x-a^2)+(x-b^2)+(x-c^2) = -98)
    (hp : (x-a^2)*(x-b^2)+(x-b^2)*(x-c^2)+(x-c^2)*(x-a^2) = 2401)
    (hr : (x-a^2)*(x-b^2)*(x-c^2) = -16807)
    (hu : x+a*b+b*c+c*a = (u:L))
    (hv : (a+b)*(b+c)*(c+a) = (v:L))
    (hd : (a+b)*(b+c)*(c+a) ≠ 0) :
    v^2 = E u ∧ x = ((dbl u : ℚ) : L) := by
  have hE : (v:L)^2 = (u:L)*((u:L)+49)^2 + 16807 := by
    calc
      (v:L)^2 = ((u:L)-(x-a^2))*((u:L)-(x-b^2))*((u:L)-(x-c^2)) := by
        rw [← hu,← hv]
        ring
      _ = _ := by linear_combination -(u:L)^2 * hs + (u:L) * hp - hr
  have he : v^2 = E u := by
    apply Rat.cast_injective (α := L)
    unfold E
    push_cast
    exact hE
  have hD : 3*(u:L)^2 + 196*(u:L) + 2401 = 2*(a+b+c)*(v:L) := by
    rw [← hu,← hv]
    linear_combination 2*(x+a*b+b*c+c*a)*hs - hp
  have hS : (a+b+c)^2 = x + 98 + 2*(u:L) := by
    rw [← hu]
    linear_combination -hs
  have hv0 : (v:L) ≠ 0 := by rwa [← hv]
  refine ⟨he,?_⟩
  rw [dbl, ← he]
  push_cast
  rw [hD, mul_pow, mul_pow, hS]
  field_simp
  ring

end CyclotomicForms.Sept

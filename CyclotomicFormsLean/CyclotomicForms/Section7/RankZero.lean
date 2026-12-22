import CyclotomicForms.Section7.Halving
import CyclotomicForms.Section7.SquareClass
import CyclotomicForms.Section7.DualSign
import CyclotomicForms.Section7.TwoAdic
import CyclotomicForms.Section7.QuinticSquare
import CyclotomicForms.Section12.Reduction

/-!
# E₁ has no rational point of nonzero abscissa

On either side of the isogeny, flipping the abscissa by x ↦ 125/x
allows one to choose the square class 1. Inverting both isogenies
produces a nonzero abscissa of strictly smaller absolute 2-adic valuation.
-/
namespace CyclotomicForms
namespace Quintic

private lemma square_lift {x y : ℚ} (hx : x ≠ 0) (h : y^2 = x*(x^2-25*x+125))
    (hs : IsSquare x) :
    ∃ t w : ℚ, t ≠ 0 ∧ w^2 = t*(t^2-25*t+125) ∧ depth t < depth x := by
  obtain ⟨u, v, hu, hv, he⟩ := toDual hx h hs
  have hc := class125 (c := 50) (y := v) hu (by norm_num; exact hv)
  have hs' := hc.imp_right (fun h' ↦ h'.resolve_right (dualSign hu hv))
  obtain ⟨t, w, ht, hw, hd, hh⟩ :
      ∃ t w : ℚ, t ≠ 0 ∧ w^2 = t*(t^2-25*t+125) ∧ t^2-25*t+125 ≠ 0 ∧
        (t^2-125)^2 / (4*t*(t^2-25*t+125)) = x := by
    rcases hs' with h₁|h₂
    · exact fromDual hu hv he h₁
    · exact fromDual (div_ne_zero (by norm_num) hu) (flip125 hu hv) (flip_dual_lift hu he) h₂
  have hl := depth_double ht hd
  rw [hh] at hl
  exact ⟨t, w, ht, hw, hl⟩

private lemma lower_depth {x y : ℚ} (hx : x ≠ 0) (h : y^2 = x*(x^2-25*x+125)) :
    ∃ t w : ℚ, t ≠ 0 ∧ w^2 = t*(t^2-25*t+125) ∧ depth t < depth x := by
  have hp : 0 < x := by
    by_contra! h'
    have hn := lt_of_le_of_ne h' hx
    have hpos : 0 < x^2-25*x+125 := by nlinarith
    exact (not_lt.mpr (sq_nonneg y)) (h.symm ▸ mul_neg_of_neg_of_pos hn hpos)
  have hc := class125 (c := -25) (y := y) hx (by push_cast; rw [h]; ring)
  rcases hc with hs | hs | hs | hs
  · exact square_lift hx h hs
  · have hf : (125*y/x^2)^2 = (125/x)*((125/x)^2-25*(125/x)+125) := by
      simpa only [neg_mul, ← sub_eq_add_neg] using flip125 (c := -25) hx
        (show y^2 = x*(x^2+(-25)*x+125) by rw [h]; ring)
    rw [← depth_flip hx]
    exact square_lift (div_ne_zero (by norm_num) hx) hf hs
  · linarith [hs.nonneg]
  · linarith [hs.nonneg, show (0:ℚ) < 125 / x by positivity]

theorem E1_abscissa_zero {x y : ℚ} (h : y^2 = x*(x^2-25*x+125)) : x = 0 := by
  by_contra hx
  obtain ⟨t, w, ht, hw, hl⟩ := lower_depth hx h
  exact ht (E1_abscissa_zero hw)
termination_by depth x

end Quintic

theorem E1_rational_points (Q : E1.Point) : Q = 0 ∨ Q = E1_T := by
  cases Q with
  | zero => exact Or.inl rfl
  | some x y hs =>
    have h := (E1_nonsingular_iff x y).mp hs
    have hx := Quintic.E1_abscissa_zero (x := x) (y := y) (by rw [h]; ring)
    subst x
    have hy : y = 0 := by nlinarith
    subst y
    exact Or.inr rfl

theorem noTwistedSquare_five : NoTwistedSquare :=
  fun h ↦ no_twisted_square E1_rational_points h

end CyclotomicForms

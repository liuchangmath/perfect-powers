import CyclotomicForms.Section1.Exponent
import CyclotomicForms.Section6.FiveSymmetry
import CyclotomicForms.Section6.CubeFiveOne
import CyclotomicForms.Section6.CubeFiveZero

/-! §6. Both unit classes for p = 5 follow from two point statements on
explicit curves. The two point statements remain hypotheses. -/
namespace CyclotomicForms.Section6
open FiveSymmetry
local instance instCubeFiveField : IsCyclotomicExtension {5} ℚ FiveSymmetry.K :=
  CyclotomicField.isCyclotomicExtension 5 ℚ

theorem trivial_five_cube_of_curves (h₀ : RealFifthCurve) (h₁ : FermatReality)
    {x y z : ℤ} {ε : ℕ} (hs : IsSolution 5 x y z ε 3) :
    IsTrivialSolution x y z ε 3 := by
  obtain ⟨h,β,hh,hb,he⟩ := cube_unit_five hs primitive
  rcases hh with rfl | rfl
  · rw [pow_zero, one_mul] at he
    exact (no_cube_five_zero hs primitive sigma kappa sigma_apply kappa_apply kappa_kappa
      h₀ hb he).elim
  · exact hs.trivial_of_abs_eq (cube_five_one_of_fermat primitive sigma kappa sigma_apply
      kappa_apply kappa_kappa h₁ hb he)

end CyclotomicForms.Section6

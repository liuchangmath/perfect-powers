import CyclotomicForms.Section7.Orbit
import CyclotomicForms.Section7.Height
import CyclotomicForms.Section12.Reduction

/-!
# The fourth-power branch, with the three remaining mathematical inputs exposed

The point Q below is the actual lift of an untwisted square under (9).
The height bound is for Q itself; replacing Q by mP inside the naïve height
would in general disregard translation by torsion.
-/
namespace CyclotomicForms.Fourth

open WeierstrassCurve.Affine

/-- Generation clause of Lemma 7.1, with the sign separated from the natural index. -/
def Generated : Prop := ∀ Q : E0.Point, ∃ m : ℕ, Related Q (m • E0_P)

/-- Consequence of the canonical height comparison and the lower bound for P. -/
def Growth : Prop :=
  ∀ (Q : E0.Point) (m : ℕ), Related Q (m • E0_P) → 2 ≤ m →
    0.258 * (m : ℝ) ^ 2 ≤ logRatHeight (coords Q).1 + Real.log 44 / 3

/-- The part of Proposition 5.1 needed for this application. -/
def SmallFieldBound : Prop := ∀ {x y z : ℤ}, IsSolution 5 x y z 0 4 →
  |x| ≠ |y| → Real.log (max |(x : ℝ)| |(y : ℝ)|) < 400

theorem lift {x y z : ℤ} (h : IsSolution 5 x y z 0 2) (hne : |x| ≠ |y|) :
    ∃ Q : E0.Point, ratio Q = ((x : ℚ) - y) / (x + y) ∧
      ordinate (coords Q) = 4 * z / ((x : ℚ) + y) ^ 2 ∧
      ratio Q ≠ 0 ∧ |ratio Q| ≠ 1 ∧
      logRatHeight (coords Q).1 ≤ Real.log 34 + 2 * Real.log (max |(x : ℝ)| |(y : ℝ)|) := by
  obtain ⟨U, V, he, hu, hv, hr, hw⟩ := h.to_E0 hne
  refine ⟨Point.some U V he, hr, hw, div_ne_zero hu hv, ?_, abscissa_height h hne hr hw⟩
  change |U / V| ≠ 1
  have hs : (x : ℚ) + y ≠ 0 := by exact_mod_cast h.add_ne_zero
  rw [hr]
  intro ha
  rcases abs_eq_abs.mp (ha.trans (abs_one : |(1 : ℚ)| = 1).symm) with ha | ha
  · rw [div_eq_iff hs] at ha
    exact (show (y : ℚ) ≠ 0 by exact_mod_cast h.y_ne_zero) (by linarith)
  · rw [div_eq_iff hs] at ha
    exact (show (x : ℚ) ≠ 0 by exact_mod_cast h.x_ne_zero) (by linarith)

/-- Reduction to the explicit sequence, using only the displayed inputs.
The finite obstruction itself is unconditional. -/
theorem exclude_bounded (gen : Generated) (growth : Growth) {x y z : ℤ}
    (h : IsSolution 5 x y z 0 4) (hne : |x| ≠ |y|)
    (small : Real.log (max |(x : ℝ)| |(y : ℝ)|) < 400) : False := by
  have hs : IsSolution 5 x y (z ^ 2) 0 2 := h.reduceExponent (d := 2) (by decide) (by decide)
  obtain ⟨Q, _, hw, h0, h1, hH⟩ := lift hs hne
  obtain ⟨m, hm⟩ := gen Q
  have hl := hm.index_ge_two h0 h1
  have hu : m ≤ 55 := index_le_55 small (by linarith [growth Q m hm hl])
  apply hm.obstruction hl hu (2 * z / ((x : ℚ) + y))
  rw [hw, div_pow]
  push_cast
  ring

theorem exclude (gen : Generated) (growth : Growth) (small : SmallFieldBound) :
    NoFourth := by
  intro x y z h hne
  exact exclude_bounded gen growth h hne (small h hne)

end CyclotomicForms.Fourth

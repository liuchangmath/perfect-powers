import CyclotomicForms.Section3.LocalScores
import CyclotomicForms.Section5.Constants

/-! The exact short and long score sum of the fourth-power cover. -/
namespace CyclotomicForms.Section5
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Section3 Real

theorem fourth_gain {a : ℝ} (ha : 4 ≤ a) :
    4 * gain rhoHex 4 4 2 * a ≤
      Shape.score 4 (Shape.hex.weightLog true) a (3*a/4) +
      Shape.score 4 (Shape.hex.weightLog false) a (3*a/4) := by
  have hr : rhoHex = shortRho + longRho := by
    unfold rhoHex shortRho longRho
    rw [rpow_neg (by norm_num : (0 : ℝ) ≤ 12), one_div (12 : ℝ),
      inv_rpow (by norm_num : (0 : ℝ) ≤ 12)]
  rw [hex_score_short (by norm_num), hex_score_long (by norm_num), hr]
  unfold flagScore gain
  push_cast
  have hs : √(4 * (3*a/4) * (2*a-3*a/4)) = √(4 * (1 - 1 / (4:ℝ)^2)) * a := by
    rw [show 4 * (3*a/4) * (2*a-3*a/4) = 4 * (1 - 1 / (4:ℝ)^2) * a^2 by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by linarith only [ha])]
  rw [hs]
  exact le_of_eq (by ring)

end CyclotomicForms.Section5

import CyclotomicForms.Section7.FourthReduction
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Numerical canonical-height estimates in Section 7

All numerical bounds use rational inequalities. The two-sided comparison with
the canonical height is a hypothesis here; no instance is postulated.
-/
namespace CyclotomicForms.Fourth

structure HeightComparison (H : E0.Point → ℝ) : Prop where
  quadratic : ∀ n : ℕ, ∀ Q, H (n • Q) = (n : ℝ) ^ 2 * H Q
  neg : ∀ Q, H (-Q) = H Q
  lower : ∀ Q, logRatHeight (coords Q).1 - Real.log 1600 / 3 ≤ H Q
  upper : ∀ Q, H Q ≤ logRatHeight (coords Q).1 + Real.log 44 / 3

variable {H : E0.Point → ℝ}

lemma HeightComparison.add_T (h : HeightComparison H) (Q : E0.Point) :
    H (Q + E0_T) = H Q := by
  open WeierstrassCurve.Affine in
    have ht : (2 : ℕ) • E0_T = 0 := by
      rw [two_nsmul, E0_T, Point.add_self_of_Y_eq (by norm_num [negY, E0])]
    have hs : (2 : ℕ) • (Q + E0_T) = (2 : ℕ) • Q := by
      simp [ht]
    have he := congrArg H hs
    rw [h.quadratic, h.quadratic] at he
    norm_num at he
    linarith

theorem height_eight :
    logRatHeight (coords ((8 : ℕ) • E0_P)).1 = Real.log 178516321 := by
  rw [multiple_coords (k := 6) (by decide)]
  have hc : (step^[6] seed).1 = 178516321 / 48330304 := by decide +kernel
  have hs : ratHeight (step^[6] seed).1 = 178516321 := by rw [hc]; decide +kernel
  unfold logRatHeight
  rw [hs]
  norm_num

private lemma lower_num :
    (0.258 : ℝ) * 64 < Real.log 178516321 - Real.log 1600 / 3 := by
  have h := Real.log_le_log (show 0 < (2:ℝ)^143 * 1600^2 by positivity)
    (show (2:ℝ)^143 * 1600^2 ≤ 178516321^6 by norm_num)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_pow] at h
  push_cast at h
  linarith [Real.log_two_gt_d9]

private lemma upper_num :
    Real.log 178516321 + Real.log 44 / 3 < (0.317 : ℝ) * 64 := by
  have h := Real.log_le_log (show 0 < (178516321:ℝ)^12 * 44^4 by positivity)
    (show (178516321:ℝ)^12 * 44^4 ≤ 2^351 by exact_mod_cast (show (178516321:ℕ)^12 * 44^4 ≤ 2^351 by decide +kernel))
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_pow] at h
  push_cast at h
  linarith [Real.log_two_lt_d9]

theorem HeightComparison.generator (h : HeightComparison H) :
    0.258 < H E0_P ∧ H E0_P < 0.317 := by
  have hl := h.lower ((8 : ℕ) • E0_P)
  have hu := h.upper ((8 : ℕ) • E0_P)
  rw [height_eight, h.quadratic] at hl hu
  norm_num at hl hu
  constructor <;> linarith [lower_num, upper_num]

theorem HeightComparison.growth (h : HeightComparison H) : Growth := by
  intro Q m hQ _
  have he : H Q = (m : ℝ)^2 * H E0_P := by
    rcases hQ with rfl | rfl | rfl | rfl <;> simp [h.add_T, h.neg, h.quadratic]
  apply le_trans _ (h.upper Q)
  rw [he, mul_comm (0.258 : ℝ)]
  exact mul_le_mul_of_nonneg_left h.generator.1.le (sq_nonneg _)

end CyclotomicForms.Fourth

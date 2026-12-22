import CyclotomicForms.Section7.Canonical

/-!
# Passage from a rank-one description to a generator

A generator R is initially unspecified. This module proves the logarithmic
cutoff for divisibility of P and the elementary orbit manipulations.
-/

namespace CyclotomicForms.Fourth
open WeierstrassCurve.Affine

def RankOne : Prop := ∃ R : E0.Point, ∀ Q : E0.Point, ∃ m : ℕ, Related Q (m • R)

lemma T_double : E0_T + E0_T = 0 := by
  rw [E0_T, Point.add_self_of_Y_eq (by norm_num [negY, E0])]

lemma T_neg : -E0_T = E0_T := neg_eq_of_add_eq_zero_left T_double

lemma Related.neg_left {Q R : E0.Point} (h : Related Q R) : Related (-Q) R := by
  unfold Related at *
  rcases h with rfl | rfl | rfl | rfl <;> simp only [neg_add, T_neg, neg_neg, eq_self, or_true, true_or]

lemma Related.add_T_left {Q R : E0.Point} (h : Related Q R) : Related (Q + E0_T) R := by
  unfold Related at *
  rcases h with rfl | rfl | rfl | rfl <;> simp [add_assoc, T_double]

lemma Related.symm {Q R : E0.Point} (h : Related Q R) : Related R Q := by
  unfold Related at *
  rcases h with rfl | rfl | rfl | rfl <;> simp only [neg_add, T_neg, neg_neg, add_assoc, T_double, add_zero, eq_self, or_true, true_or]

lemma Related.trans {Q R S : E0.Point} (h : Related Q R) (g : Related R S) :
    Related Q S := by
  rcases h with rfl | rfl | rfl | rfl
  · exact g
  · exact g.neg_left
  · exact g.add_T_left
  · exact g.neg_left.add_T_left

lemma Related.smul {Q R : E0.Point} (h : Related Q R) (n : ℕ) :
    Related (n • Q) (n • R) := by
  have hT : n • E0_T = 0 ∨ n • E0_T = E0_T := by
    induction n with
    | zero => exact .inl (zero_nsmul _)
    | succ n ih =>
      rw [succ_nsmul]
      rcases ih with e | e <;> simp [e, T_double]
  have hneg : n • (-R) = -(n • R) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← nsmul_add, neg_add_cancel, nsmul_zero]
  unfold Related at *
  rcases h with rfl | rfl | rfl | rfl <;>
    rcases hT with e | e <;> simp only [nsmul_add, hneg, e, add_zero, eq_self, or_true, true_or]

variable {H : E0.Point → ℝ}

lemma HeightComparison.related (h : HeightComparison H) {Q R : E0.Point}
    (hr : Related Q R) : H Q = H R := by
  rcases hr with rfl | rfl | rfl | rfl <;> simp [h.neg, h.add_T]

lemma HeightComparison.height_zero (h : HeightComparison H) : H 0 = 0 := by
  simpa using h.quadratic 0 E0_P

lemma HeightComparison.index_height (h : HeightComparison H) {Q : E0.Point} {m : ℕ}
    (hr : Related E0_P (m • Q)) : H E0_P = (m:ℝ)^2 * H Q :=
  (h.related hr).trans (h.quadratic m Q)

theorem HeightComparison.small_height (h : HeightComparison H) {Q : E0.Point}
    {m : ℕ} (hm : 2 ≤ m) (hr : Related E0_P (m • Q)) :
    0 < H Q ∧ H Q < 0.317 / 4 ∧ ratHeight (coords Q).1 ≤ 12 := by
  have he := h.index_height hr
  have hp := h.generator
  have hl : 0 < H Q := by
    by_contra! hh
    linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (m:ℝ)) hh]
  have hu : H Q < 0.317 / 4 := by
    have h4 : (2:ℝ) ^ 2 ≤ (m:ℝ) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hm) 2
    linarith [mul_le_mul_of_nonneg_right h4 hl.le]
  refine ⟨hl, hu, ?_⟩
  have hn := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1600 / 13 ^ 3 by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hn
  push_cast at hn
  have hc : logRatHeight (coords Q).1 < Real.log 13 := by linarith [h.lower Q]
  by_contra! hgt
  have h13 : (13:ℝ) ≤ ratHeight (coords Q).1 := by
    exact_mod_cast (show 13 ≤ ratHeight (coords Q).1 by omega)
  exact hc.not_ge (Real.log_le_log (by norm_num) h13)

end CyclotomicForms.Fourth

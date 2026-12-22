import CyclotomicForms.Section7.Saturation

/-!
# A cutoff for the descent with coefficient three

The ratio 2⁵ · 1600¹¹ / 13³³ is close to one. The tangent bound for its
logarithm is strong enough to separate 3 log 13 - log 1600 from 0.317.
-/
namespace CyclotomicForms.Fourth

lemma log_thirteen_cutoff :
    (0.317 : ℝ) < 3 * Real.log 13 - Real.log 1600 := by
  have h := Real.log_le_sub_one_of_pos
    (show (0 : ℝ) < 1600 ^ 11 * 2 ^ 5 / 13 ^ 33 by positivity)
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow] at h
  norm_num at h
  linarith only [h, Real.log_two_gt_d9]

/-- Under the comparison bound, this height range fits in the certified enumeration. -/
lemma HeightComparison.height_le_twelve {H : E0.Point → ℝ} (h : HeightComparison H)
    {Q : E0.Point} (hs : 3 * H Q ≤ H E0_P) : ratHeight (coords Q).1 ≤ 12 := by
  have hc : logRatHeight (coords Q).1 < Real.log 13 := by
    linarith only [hs, h.generator.2, h.lower Q, log_thirteen_cutoff]
  by_contra! hgt
  have h13 : (13 : ℝ) ≤ ratHeight (coords Q).1 := by
    exact_mod_cast (show 13 ≤ ratHeight (coords Q).1 by omega)
  exact hc.not_ge (Real.log_le_log (by norm_num) h13)

/-- Every point in the small-height range belongs to the span of P and T. -/
theorem HeightComparison.in_span_of_small {H : E0.Point → ℝ} (h : HeightComparison H)
    {Q : E0.Point} (hs : 3 * H Q ≤ H E0_P) : ∃ m : ℕ, Related Q (m • E0_P) := by
  have hh := h.height_le_twelve hs
  cases Q with
  | zero =>
    refine ⟨0, Or.inl ?_⟩
    rw [zero_nsmul]
    rfl
  | some U V hns =>
    by_cases hu : U = 0
    · subst U
      have hv : V = 0 := by
        have he := (E0_nonsingular_iff 0 V).mp hns
        nlinarith
      subst V
      refine ⟨0, Or.inr (Or.inr (Or.inl ?_))⟩
      rw [zero_nsmul, zero_add]
      rfl
    · obtain ⟨k, _, _, hk⟩ := Quintic.small_height_points hns hu hh
      exact ⟨k, hk⟩

end CyclotomicForms.Fourth

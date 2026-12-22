import CyclotomicForms.Section3.SquareBounds

/-! A sharper integral bound for the square at index 23. -/
namespace CyclotomicForms.Section3
open Real

theorem sharper_bound23 {X : ℤ} (h : SquareBound 23 X) : log X < 19.36 := by
  have hc := square_cost_small
  norm_num [SquareBound, squareT, squareRate] at h
  rcases h with h|h
  · linarith only [h,log_two_gt_d9]
  · linarith only [h,hc]

theorem square_23_small {x y z : ℤ} {ε : ℕ} (hs : IsSolution 23 x y z ε 2)
    (hy : |y| < x) : x < 2^28 := by
  have hb := sharper_bound23 (square_23_bound hs hy)
  rw [abs_of_pos ((abs_nonneg y).trans_lt hy),max_eq_left hy.le] at hb
  by_contra! hl
  have hr : (2:ℝ)^28 ≤ x := by exact_mod_cast hl
  have hh := log_le_log (by positivity) hr
  rw [log_pow] at hh
  push_cast at hh
  linarith only [hh, hb, log_two_gt_d9]

end CyclotomicForms.Section3

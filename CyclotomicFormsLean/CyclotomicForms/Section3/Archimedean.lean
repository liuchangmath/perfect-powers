import CyclotomicForms.Section3.Cutoff

/-!
# The rational covers at the infinite place

The analytic estimates are stated for nonnegative absolute values or real
embeddings. Identifying those quantities with an algebraic cover is separate.
-/

namespace CyclotomicForms.Section3

open Real

noncomputable section

private theorem rpow_two_thirds_cube {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (2 / 3 : ℝ)) ^ 3 = x ^ 2 := by
  rw [← rpow_mul_natCast hx, show (2 / 3 : ℝ) * (↑(3 : ℕ) : ℝ) = ↑(2 : ℕ) by norm_num,
    rpow_natCast]

private theorem rpow_four_thirds_cube :
    ((2 : ℝ) ^ (4 / 3 : ℝ)) ^ 3 = 16 := by
  rw [← rpow_mul_natCast (by norm_num),
    show (4 / 3 : ℝ) * (↑(3 : ℕ) : ℝ) = ↑(4 : ℕ) by norm_num, rpow_natCast]
  norm_num

private theorem tangent_two_thirds {x : ℝ} (hx : 0 ≤ x) :
    x ^ (2 / 3 : ℝ) ≤ (2 * x + 1) / 3 := by
  apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
  rw [rpow_two_thirds_cube hx]
  have hh := mul_nonneg (sq_nonneg (x - 1)) (show 0 ≤ 8 * x + 1 by positivity)
  linarith only [hh]

private theorem small_factor {u : ℝ} (hu : 0 ≤ u) (h : u^2 ≤ 2) :
    |u + 1| ^ (2 / 3 : ℝ) + |u - 1| ^ (2 / 3 : ℝ) ≤ 5 / 2 := by
  rw [abs_of_nonneg (by positivity : 0 ≤ u + 1)]
  rcases le_total u 1 with hl | hl
  · rw [abs_of_nonpos (sub_nonpos.mpr hl)]
    linarith only [tangent_two_thirds (show 0 ≤ u + 1 by positivity),
      tangent_two_thirds (neg_nonneg.mpr (sub_nonpos.mpr hl))]
  · rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    have hb : u ≤ 23 / 16 :=
      le_of_pow_le_pow_left₀ (n := 2) (by decide) (by norm_num) (h.trans (by norm_num))
    have hp : (u + 1) ^ (2 / 3 : ℝ) ≤ 15 / 8 := by
      apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by norm_num)
      rw [rpow_two_thirds_cube (by positivity)]
      linarith only [h, hb]
    have hm : (u - 1) ^ (2 / 3 : ℝ) ≤ 5 / 8 := by
      apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by norm_num)
      rw [rpow_two_thirds_cube (sub_nonneg.mpr hl)]
      have hb' : u - 1 ≤ 7 / 16 := by linarith only [hb]
      exact (pow_le_pow_left₀ (sub_nonneg.mpr hl) hb' 2).trans (by norm_num)
    linarith only [hp, hm]

/-- The estimate for every real value of s₀/t₀, including negative signs. -/
theorem square_real_factor {u : ℝ} (h : u^2 ≤ 2) :
    |u + 1| ^ (2 / 3 : ℝ) + |u - 1| ^ (2 / 3 : ℝ) ≤ (2 : ℝ) ^ (4 / 3 : ℝ) := by
  have hh : (5 : ℝ) / 2 ≤ (2 : ℝ) ^ (4 / 3 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
    rw [rpow_four_thirds_cube]
    norm_num
  rcases le_total 0 u with hu | hu
  · exact (small_factor hu h).trans hh
  have hv := small_factor (neg_nonneg.mpr hu) (by rwa [neg_sq])
  rw [show -u + 1 = -(u - 1) by ring, show -u - 1 = -(u + 1) by ring,
    abs_neg, abs_neg, add_comm] at hv
  exact hv.trans hh

private theorem power_height {x t : ℝ} {p : ℕ} (ht : t^2 = x^p) (ht' : 0 < t) :
    log (t ^ (2 / 3 : ℝ)) = p / 3 * log x := by
  have h := congrArg log ht
  rw [log_pow, log_pow] at h
  push_cast at h
  rw [log_rpow ht']
  linarith only [h]

/-- Archimedean estimate for the odd cover. Here a and b are the two
absolute values. -/
theorem odd_archimedean {x a b : ℝ} {p : ℕ} (hx : 0 < x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : a^2 = x^p) (hb' : b^2 ≤ x^p) :
    log (a ^ (2 / 3 : ℝ) + b ^ (2 / 3 : ℝ)) ≤ (p : ℝ) * log x / 3 + log 2 := by
  have ha0 : 0 < a := ha.lt_of_ne (by
    intro h
    have hv := pow_pos hx p
    rw [← h, zero_pow (by decide : 2 ≠ 0)] at ha'
    exact hv.ne ha')
  have hba : b ≤ a := le_of_pow_le_pow_left₀ (n := 2) (by decide) ha (hb'.trans_eq ha'.symm)
  have hv := rpow_le_rpow hb hba (show (0 : ℝ) ≤ 2 / 3 by norm_num)
  have h := log_le_log (show 0 < a ^ (2 / 3 : ℝ) + b ^ (2 / 3 : ℝ) by positivity)
    (show a ^ (2 / 3 : ℝ) + b ^ (2 / 3 : ℝ) ≤ 2 * a ^ (2 / 3 : ℝ) by
      rw [two_mul]
      exact add_le_add_right hv _)
  rw [log_mul (by norm_num) (by positivity), power_height ha' ha0] at h
  linarith only [h]

/-- Archimedean estimate for the square cover with real square roots
s and t of X^p + y^p and X^p, allowing either sign of either root. -/
theorem square_archimedean {x s t : ℝ} {p : ℕ} (hx : 0 < x) (ht : t^2 = x^p)
    (hs : s^2 ≤ 2 * x^p) :
    log (|s + t| ^ (2 / 3 : ℝ) + |s - t| ^ (2 / 3 : ℝ)) ≤
      (p : ℝ) / 3 * log x + 4 / 3 * log 2 := by
  have ht' : 0 < t^2 := ht.symm ▸ pow_pos hx p
  have ht0 : t ≠ 0 := by
    intro he
    rw [he] at ht'
    norm_num at ht'
  have hu : (s / t)^2 ≤ 2 := by
    rw [div_pow, div_le_iff₀ ht', ht]
    exact hs
  have hh := mul_le_mul_of_nonneg_right (square_real_factor hu)
    (rpow_nonneg (abs_nonneg t) (2 / 3 : ℝ))
  rw [add_mul, ← mul_rpow (abs_nonneg _) (abs_nonneg t),
    ← mul_rpow (abs_nonneg _) (abs_nonneg t), ← abs_mul, ← abs_mul, add_mul, sub_mul,
    div_mul_cancel₀ _ ht0, one_mul] at hh
  have hl : 0 < |s + t| ^ (2 / 3 : ℝ) + |s - t| ^ (2 / 3 : ℝ) := by
    by_cases he : s + t = 0
    · have hst : s - t ≠ 0 := by intro h; apply ht0; linarith only [h, he]
      exact add_pos_of_nonneg_of_pos (rpow_nonneg (abs_nonneg _) _)
        (rpow_pos_of_pos (abs_pos.mpr hst) _)
    · exact add_pos_of_pos_of_nonneg (rpow_pos_of_pos (abs_pos.mpr he) _)
        (rpow_nonneg (abs_nonneg _) _)
  have hv := log_le_log hl hh
  have ht_abs : |t|^2 = x^p := by rwa [sq_abs]
  rw [log_mul (by positivity) (by positivity), log_rpow (by norm_num),
    power_height ht_abs (abs_pos.mpr ht0), add_comm (4 / 3 * log 2)] at hv
  exact hv


theorem square_archimedean_of_roots {x y s t : ℝ} {p : ℕ} (hy : |y| < x)
    (ht : t^2 = x^p) (hs : s^2 = x^p + y^p) :
    log (|s + t| ^ (2 / 3 : ℝ) + |s - t| ^ (2 / 3 : ℝ)) ≤
      (p : ℝ) / 3 * log x + 4 / 3 * log 2 := by
  apply square_archimedean ((abs_nonneg _).trans_lt hy) ht
  rw [hs, two_mul]
  apply add_le_add_right
  apply (le_abs_self _).trans
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg y) hy.le p

end
end CyclotomicForms.Section3

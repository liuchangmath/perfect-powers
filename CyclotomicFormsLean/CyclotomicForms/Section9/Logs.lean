import CyclotomicForms.Section3.Cutoff

/-!
# Section 9. Certified logarithm intervals

Use rational tangents at products of powers of 2, 3 and 5.
All interval endpoints are checked in Lean as exact real inequalities.
-/

namespace CyclotomicForms.Section9

open Real

private theorem smooth_log (a b c : ℕ) :
    a * (0.6931471803 : ℝ) + b * (1.0986122885 : ℝ) + c * (1.6094379123 : ℝ)
      ≤ log (2^a * 3^b * 5^c) ∧
    log (2^a * 3^b * 5^c) ≤
      a * (0.6931471808 : ℝ) + b * (1.0986122888 : ℝ) + c * (1.6094379126 : ℝ) := by
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_pow]
  constructor
  · exact add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left log_three_gt_d9.le (Nat.cast_nonneg _)))
      (mul_le_mul_of_nonneg_left log_five_gt_d9.le (Nat.cast_nonneg _))
  · exact add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left log_three_lt_d9.le (Nat.cast_nonneg _)))
      (mul_le_mul_of_nonneg_left log_five_lt_d9.le (Nat.cast_nonneg _))

/-- Two rational tangent bounds on log y, using t = 2^(a-d) 3^(b-e) 5^(c-f). -/
theorem log_interval {y lo hi : ℝ} (a b c d e f : ℕ) (hy : 0 < y)
    (hl : lo ≤ a * (0.6931471803 : ℝ) + b * (1.0986122885 : ℝ) + c * (1.6094379123 : ℝ)
      - (d * (0.6931471808 : ℝ) + e * (1.0986122888 : ℝ) + f * (1.6094379126 : ℝ))
      + 1 - (2^a * 3^b * 5^c / (2^d * 3^e * 5^f)) / y)
    (hh : a * (0.6931471808 : ℝ) + b * (1.0986122888 : ℝ) + c * (1.6094379126 : ℝ)
      - (d * (0.6931471803 : ℝ) + e * (1.0986122885 : ℝ) + f * (1.6094379123 : ℝ))
      + y / (2^a * 3^b * 5^c / (2^d * 3^e * 5^f)) - 1 ≤ hi) :
    lo ≤ log y ∧ log y ≤ hi := by
  have ht : 0 < (2 : ℝ)^a * 3^b * 5^c / (2^d * 3^e * 5^f) := by positivity
  have h1 := log_le_sub_one_of_pos (div_pos ht hy)
  have h2 := log_le_sub_one_of_pos (div_pos hy ht)
  rw [log_div ht.ne' hy.ne', log_div (by positivity) (by positivity)] at h1
  rw [log_div hy.ne' ht.ne', log_div (by positivity) (by positivity)] at h2
  constructor
  · linarith only [hl, h1, (smooth_log a b c).1, (smooth_log d e f).2]
  · linarith only [hh, h2, (smooth_log a b c).2, (smooth_log d e f).1]

theorem log_31_10 : (1.1313697 : ℝ) ≤ log (31 / 10) ∧ log (31 / 10) ≤ 1.1314343 :=
  log_interval 0 0 2 3 0 0 (by norm_num) (by norm_num) (by norm_num)

theorem log_17_4 : (1.4469113 : ℝ) ≤ log (17 / 4) ∧ log (17 / 4) ≤ 1.4469267 :=
  log_interval 6 0 0 0 1 1 (by norm_num) (by norm_num) (by norm_num)

theorem log_73_20 : (1.2947262 : ℝ) ≤ log (73 / 20) ∧ log (73 / 20) ≤ 1.2947282 :=
  log_interval 0 6 0 3 0 2 (by norm_num) (by norm_num) (by norm_num)

theorem log_27_8 : (1.2163953 : ℝ) ≤ log (27 / 8) ∧ log (27 / 8) ≤ 1.2163954 :=
  log_interval 0 3 0 3 0 0 (by norm_num) (by norm_num) (by norm_num)

theorem log_13_4 : (1.1786502 : ℝ) ≤ log (13 / 4) ∧ log (13 / 4) ≤ 1.1786598 :=
  log_interval 0 4 0 0 0 2 (by norm_num) (by norm_num) (by norm_num)

theorem log_53_20 : (0.9745399 : ℝ) ≤ log (53 / 20) ∧ log (53 / 20) ≤ 0.9745793 :=
  log_interval 3 0 0 0 1 0 (by norm_num) (by norm_num) (by norm_num)

theorem log_19_8 : (0.8649424 : ℝ) ≤ log (19 / 8) ∧ log (19 / 8) ≤ 0.8650521 :=
  log_interval 2 1 0 0 0 1 (by norm_num) (by norm_num) (by norm_num)

theorem log_9_4 : (0.8109302 : ℝ) ≤ log (9 / 4) ∧ log (9 / 4) ≤ 0.8109303 :=
  log_interval 0 2 0 2 0 0 (by norm_num) (by norm_num) (by norm_num)

theorem log_ten : log 10 = log 2 + log 5 := by
  rw [← log_mul (by norm_num) (by norm_num)]
  norm_num

theorem log_twelve : log 12 = 2 * log 2 + log 3 := by
  rw [show (12 : ℝ) = 2^2 * 3 by norm_num, log_mul (by norm_num) (by norm_num), log_pow]
  norm_num

open CyclotomicForms.Section3

private theorem cost_le {T x H : ℝ} (hx : T - 1 = x) (hh : 0 ≤ H)
    {l u : ℝ} (ht : log T ≤ u) (hl : l ≤ log x) (hs : 0 ≤ T / x)
    (hb : 2 * 0.6931471808 + 1.0986122888 +
      (2 * u + 2 * (T / x * u - l) - 4.83) ≤ H) :
    max 0 (log 12 + B T) ≤ H := by
  apply max_le hh
  unfold B
  rw [hx, log_twelve]
  linarith only [log_two_lt_d9, log_three_lt_d9, hb, ht, hl,
    mul_le_mul_of_nonneg_left ht hs]

theorem cost_5 : max 0 (log 12 + B (17 / 4)) ≤ 1.975730 :=
  cost_le (by norm_num) (by norm_num) log_17_4.2 log_13_4.1 (by norm_num) (by norm_num)

theorem cost_7 : max 0 (log 12 + B (73 / 20)) ≤ 1.861894 :=
  cost_le (by norm_num) (by norm_num) log_73_20.2 log_53_20.1 (by norm_num) (by norm_num)

theorem cost_11 : max 0 (log 12 + B (27 / 8)) ≤ 1.814937 :=
  cost_le (by norm_num) (by norm_num) log_27_8.2 log_19_8.1 (by norm_num) (by norm_num)

theorem cost_13 : max 0 (log 12 + B (13 / 4)) ≤ 1.795384 :=
  cost_le (by norm_num) (by norm_num) log_13_4.2 log_9_4.1 (by norm_num) (by norm_num)

end CyclotomicForms.Section9

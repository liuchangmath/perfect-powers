import CyclotomicForms.Section9.Logs
import CyclotomicForms.Section9.Table

/-!
# Section 9. From the global comparison to the eight strict height bounds

The comparison below starts with the two measured norm contributions and
the losses at 3 and 5. The algebraic cover and the local estimates leading
to that comparison are separate from this implication.
-/

namespace CyclotomicForms.Section9

open Real
open CyclotomicForms.Section3

noncomputable section

structure HeightRow where
  Q : ℕ
  T : ℝ
  b₀ : ℝ
  b₁ : ℝ

def HeightRow.rate (r : HeightRow) : ℝ := r.b₀ + r.b₁

def row (q : ℕ) : HeightRow :=
  if 61 ≤ q then ⟨61, 13 / 4, 0.32807, 0.14254⟩ else
  if 31 ≤ q then ⟨31, 13 / 4, 0.32687, 0.14163⟩ else
  if 23 ≤ q then ⟨23, 13 / 4, 0.32556, 0.14063⟩ else
  if 17 ≤ q then ⟨17, 13 / 4, 0.32312, 0.13877⟩ else
  if 13 ≤ q then ⟨13, 13 / 4, 0.31928, 0.13586⟩ else
  if 11 ≤ q then ⟨11, 27 / 8, 0.31271, 0.13648⟩ else
  if 7 ≤ q then ⟨7, 73 / 20, 0.28912, 0.12906⟩ else
  ⟨5, 17 / 4, 0.25314, 0.11844⟩

/-- The two-branch bound, including the determinant and both local losses.
Here H = log X and L = q log |z| / 4. -/
def HeightRow.comparison (r : HeightRow) (H L : ℝ) : Prop :=
  r.rate * L - log 3 / 2 - 3 / 4 * log 5 ≤
    max 9 (log 2 + (log (31 / 10) + H) / 3) +
    log (√3) + max 0 (log 12 + B r.T)

def Comparison (q : ℕ) (X z : ℤ) : Prop :=
  (row q).comparison (log X) (q * log (|z| : ℤ) / 4)

private theorem row_bound {r : HeightRow} {H L U C : ℝ}
    (hc : r.comparison H L) (hL : H - log 10 / 4 ≤ L)
    (hcost : max 0 (log 12 + B r.T) ≤ C) (hb : 1 / 3 ≤ r.rate)
    (hU : 25 ≤ U)
    (hm : 0.6931471808 + 1.1314343 / 3 + 1.0986122888 + 3 / 4 * 1.6094379126 +
      r.rate / 4 * (0.6931471808 + 1.6094379126) + C < (r.rate - 1 / 3) * U) : H < U := by
  by_contra! hH
  have ha : 9 ≤ log 2 + (log (31 / 10) + H) / 3 := by
    linarith only [log_two_gt_d9, log_31_10.1, hU, hH]
  unfold HeightRow.comparison at hc
  rw [max_eq_right ha, log_sqrt (by norm_num)] at hc
  have hn : 0 ≤ r.rate := by linarith only [hb]
  rw [log_ten] at hL
  have hl := mul_le_mul_of_nonneg_left hL hn
  have ht := mul_le_mul_of_nonneg_left (add_le_add log_two_lt_d9.le log_five_lt_d9.le) hn
  have hu := mul_le_mul_of_nonneg_left hH (sub_nonneg.mpr hb)
  linarith only [hc, hl, ht, hu, hm, hcost, log_two_lt_d9, log_three_lt_d9,
    log_five_lt_d9, log_31_10.2]

theorem log_height_of_comparison {q : ℕ} {H L : ℝ}
    (h : (row q).comparison H L) (hL : H - log 10 / 4 ≤ L) : H < logCap q := by
  unfold row at h
  unfold logCap
  by_cases h61 : 61 ≤ q
  · rw [ite_eq_left h61] at h ⊢
    exact row_bound h hL cost_13 (by norm_num [HeightRow.rate])
      (by norm_num) (by norm_num [HeightRow.rate])
  rw [ite_eq_right h61] at h ⊢
  by_cases h31 : 31 ≤ q
  · rw [ite_eq_left h31] at h ⊢
    exact row_bound h hL cost_13 (by norm_num [HeightRow.rate])
      (by norm_num) (by norm_num [HeightRow.rate])
  rw [ite_eq_right h31] at h ⊢
  by_cases h23 : 23 ≤ q
  · rw [ite_eq_left h23] at h ⊢
    exact row_bound h hL cost_13 (by norm_num [HeightRow.rate])
      (by norm_num) (by norm_num [HeightRow.rate])
  rw [ite_eq_right h23] at h ⊢
  by_cases h17 : 17 ≤ q
  · rw [ite_eq_left h17] at h ⊢
    exact row_bound h hL cost_13 (by norm_num [HeightRow.rate])
      (by norm_num) (by norm_num [HeightRow.rate])
  rw [ite_eq_right h17] at h ⊢
  by_cases h13 : 13 ≤ q
  · rw [ite_eq_left h13] at h ⊢
    exact row_bound h hL cost_13 (by norm_num [HeightRow.rate])
      (by norm_num) (by norm_num [HeightRow.rate])
  rw [ite_eq_right h13] at h ⊢
  by_cases h11 : 11 ≤ q
  · rw [ite_eq_left h11] at h ⊢
    exact row_bound h hL cost_11 (by norm_num [HeightRow.rate])
      (by norm_num) (by norm_num [HeightRow.rate])
  rw [ite_eq_right h11] at h ⊢
  by_cases h7 : 7 ≤ q
  · rw [ite_eq_left h7] at h ⊢
    exact row_bound h hL cost_7 (by norm_num [HeightRow.rate])
      (by norm_num) (by norm_num [HeightRow.rate])
  rw [ite_eq_right h7] at h ⊢
  exact row_bound h hL cost_5 (by norm_num [HeightRow.rate])
    (by norm_num) (by norm_num [HeightRow.rate])

theorem measured_lower {q ε : ℕ} {x y z : ℤ}
    (hs : IsSolution 5 x y z ε q) (hn : |x| ≠ |y|) :
    log (max |x| |y| : ℤ) - log 10 / 4 ≤ q * log (|z| : ℤ) / 4 := by
  have h := log_power_lower hs hn
  rw [log_ten]
  rcases hs.hε with he | he <;> rw [he] at h <;> push_cast at h ⊢ <;>
    linarith only [h, log_five_gt_d9]

theorem log_height {q ε : ℕ} {x y z : ℤ}
    (hs : IsSolution 5 x y z ε q) (hn : |x| ≠ |y|) (_hq : 5 ≤ q)
    (hc : Comparison q (max |x| |y|) z) :
    log (max |x| |y| : ℤ) < logCap q :=
  log_height_of_comparison hc (measured_lower hs hn)

end
end CyclotomicForms.Section9

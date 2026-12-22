import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Exact real constants in Proposition 5.1

Each score uses both multipliers from the table in Section 2. The bounds below
also include the logarithmic determinant term and the full frame correction.
-/
namespace CyclotomicForms.Section5

open Real

noncomputable section

def rhoHex : ℝ := (3 / 4 : ℝ) ^ (1 / 8 : ℝ) + (12 : ℝ) ^ (-(1 / 8 : ℝ))

def rhoSquare : ℝ := 1 + (2 : ℝ) ^ (-(1 / 4 : ℝ))

/-- Average of the two measured flags per unit of contact, with the two
extra inactive rotations in the fourth-power case accounted for by k = 2. -/
def gain (ρ T : ℝ) (q k : ℕ) : ℝ :=
  (ρ * √(T * (1 - 1 / (q : ℝ) ^ 2)) - 2) / ((T - 1) * k)

/-- Frame term for N = nₛ · #R / 2, with B(T) from (4). -/
def frame (T N : ℝ) : ℝ :=
  max 0 (log N + 2 * log T + 2 * (T / (T - 1) * log T - log (T - 1)) - 4.83)

def lossFive : ℝ := 2 * log 2 + log 3 / 2 + log 5

def lossSeven : ℝ := log 2 + 5 / 6 * log 7

theorem frame_mono (T : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    frame T a ≤ frame T b := by
  unfold frame
  exact max_le_max le_rfl (by linarith only [log_le_log ha hab])

theorem rhoHex_lower : 0.96467 + 0.73299 ≤ rhoHex := by
  apply add_le_add
  · apply le_of_pow_le_pow_left₀ (n := 8) (by decide) (by positivity)
    rw [← rpow_mul_natCast (by norm_num)]
    norm_num
  · apply le_of_pow_le_pow_left₀ (n := 8) (by decide) (by positivity)
    rw [← rpow_mul_natCast (by norm_num)]
    norm_num

theorem rhoSquare_lower : 1 + 0.84089 ≤ rhoSquare := by
  apply add_le_add le_rfl
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
  rw [← rpow_mul_natCast (by norm_num)]
  norm_num

theorem gainFive_lower : 0.21 ≤ gain rhoHex 4 4 2 := by
  have hs : (1.93649 : ℝ) ≤ √(4 * (1 - 1 / (4 : ℝ) ^ 2)) :=
    (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hh := mul_le_mul rhoHex_lower hs (by norm_num) (by linarith only [rhoHex_lower])
  unfold gain
  push_cast
  apply (le_div_iff₀ (by norm_num)).mpr
  linarith only [hh]

theorem gainSeven_square_lower : 0.567 ≤ gain rhoSquare (5 / 2) 5 1 := by
  have hs : (1.54919 : ℝ) ≤ √(5 / 2 * (1 - 1 / (5 : ℝ) ^ 2)) :=
    (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hh := mul_le_mul rhoSquare_lower hs (by norm_num) (by linarith only [rhoSquare_lower])
  unfold gain
  push_cast
  apply (le_div_iff₀ (by norm_num)).mpr
  linarith only [hh]

theorem gainSeven_hex_lower {q : ℕ} (hq : 7 ≤ q) :
    0.4573 ≤ gain rhoHex (13 / 4) q 1 := by
  have hq' : (7 : ℝ) ≤ q := by exact_mod_cast hq
  have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 7) hq' 2
  have hv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 7 ^ 2) hsq
  have hs : (1.78428 : ℝ) ≤ √(13 / 4 * (1 - 1 / (q : ℝ) ^ 2)) :=
    (le_sqrt (by norm_num) (by linarith only [hv])).mpr (by linarith only [hv])
  have hh := mul_le_mul rhoHex_lower hs (by norm_num) (by linarith only [rhoHex_lower])
  unfold gain
  push_cast
  apply (le_div_iff₀ (by norm_num)).mpr
  linarith only [hh]

lemma log_seven_upper : log 7 < 1.94592 := by
  have h := log_le_sub_one_of_pos (show (0 : ℝ) < 7 ^ 4 / (2 ^ 5 * 3 * 5 ^ 2) by positivity)
  rw [log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow] at h
  norm_num at h
  linarith only [h, log_two_lt_d9, log_three_lt_d9, log_five_lt_d9]

lemma log_thirteen_upper : log 13 < 2.56496 := by
  have h := log_le_sub_one_of_pos (show (0 : ℝ) < 13 ^ 3 / 3 ^ 7 by positivity)
  rw [log_div (by positivity) (by positivity), log_pow, log_pow] at h
  norm_num at h
  linarith only [h, log_three_lt_d9]

lemma log_fourteen_upper : log 14 < 2.64 := by
  rw [show (14 : ℝ) = 2 * 7 by norm_num, log_mul (by norm_num) (by norm_num)]
  linarith only [log_two_lt_d9, log_seven_upper]

lemma lossFive_upper : lossFive ≤ 3.55 := by
  unfold lossFive
  linarith only [log_two_lt_d9, log_three_lt_d9, log_five_lt_d9]

lemma lossSeven_square_upper : lossSeven ≤ 2.640 := by
  unfold lossSeven
  linarith only [log_two_lt_d9, log_seven_upper]

lemma lossSeven_hex_upper : lossSeven + log 3 / 2 ≤ 2.865 := by
  unfold lossSeven
  linarith only [log_two_lt_d9, log_seven_upper, log_three_lt_d9]

lemma determinant_hex : log (√3) < 0.55 := by
  rw [log_sqrt (by norm_num)]
  linarith only [log_three_lt_d9]

lemma frameFive_upper : frame 4 48 ≤ 4 := by
  unfold frame
  apply max_le (by norm_num)
  rw [show (48 : ℝ) = 2 ^ 4 * 3 by norm_num, log_mul (by norm_num) (by norm_num),
    log_pow, show (4 : ℝ) - 1 = 3 by norm_num, show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
  norm_num
  linarith only [log_two_lt_d9, log_three_gt_d9]

lemma frameSeven_square_upper : log 2 + frame (5 / 2) 24 ≤ 3.118 := by
  unfold frame
  rw [add_max]
  apply max_le (by linarith only [log_two_lt_d9])
  rw [show (24 : ℝ) = 2 ^ 3 * 3 by norm_num, log_mul (by norm_num) (by norm_num),
    log_pow, show (5 : ℝ) / 2 - 1 = 3 / 2 by norm_num, log_div (by norm_num) (by norm_num),
    log_div (by norm_num) (by norm_num)]
  norm_num
  linarith only [log_two_gt_d9, log_two_lt_d9, log_three_gt_d9, log_five_lt_d9]

lemma frameSeven_hex_upper : log (√3) + frame (13 / 4) 36 ≤ 3.444 := by
  unfold frame
  rw [add_max]
  apply max_le (by linarith only [determinant_hex])
  rw [log_sqrt (by norm_num), show (36 : ℝ) = 2 ^ 2 * 3 ^ 2 by norm_num,
    log_mul (by norm_num) (by norm_num), log_pow, log_pow,
    show (13 : ℝ) / 4 - 1 = 3 ^ 2 / 4 by norm_num,
    log_div (by norm_num) (by norm_num), log_div (by norm_num) (by norm_num),
    log_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
  norm_num
  linarith only [log_two_gt_d9, log_two_lt_d9, log_three_gt_d9, log_thirteen_upper]

end
end CyclotomicForms.Section5

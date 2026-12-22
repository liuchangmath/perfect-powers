import CyclotomicForms.Section1.Size
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Section 3. Explicit cutoffs for rational covers

These implications start from the displayed real height inequalities.
The global comparison and its local inputs are separate obligations.
The logarithm bounds use tangents at products of powers of 2, 3 and 5.
All numerical inequalities are checked in Lean.
-/

namespace CyclotomicForms.Section3

open Real

noncomputable section

private theorem log_lower {y L : ℝ} (a b c : ℕ) (hy : 0 < y)
    (hL : L ≤ a * (0.6931471803 : ℝ) + b * (1.0986122885 : ℝ) +
      c * (1.6094379123 : ℝ) + 1 - (2^a * 3^b * 5^c) / y) :
    L ≤ log y := by
  have ht : 0 < (2 : ℝ)^a * 3^b * 5^c := by positivity
  have h := log_le_sub_one_of_pos (div_pos ht hy)
  rw [log_div ht.ne' hy.ne', log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow] at h
  linarith only [hL, h, mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg a),
    mul_le_mul_of_nonneg_left log_three_gt_d9.le (Nat.cast_nonneg b),
    mul_le_mul_of_nonneg_left log_five_gt_d9.le (Nat.cast_nonneg c)]

def oddRate (q : ℕ) : ℝ := if q = 3 then 0.400 else if q = 4 then 0.429 else 0.442

/-- Equation labeled rational-odd in the manuscript. -/
def OddBound (p q : ℕ) (X : ℤ) : Prop :=
  oddRate q * (((p : ℝ) - 1) * log X - log 2) ≤
    max 9 (p * log X / 3 + log 2) + 3.026

private theorem odd_step {p P : ℕ} {X Y : ℤ} {g : ℝ}
    (h : g * (((p : ℝ) - 1) * log X - log 2) ≤
      max 9 (p * log X / 3 + log 2) + 3.026)
    (hp : P ≤ p) {L : ℝ} (hY : 0 < Y) (hL : L ≤ log Y)
    (hg : 1 / 3 ≤ g) (hl : 0 ≤ L)
    (hw : 0 ≤ g * (P - 1 : ℝ) - P / 3)
    (h₁ : 12.026 + g * 0.6931471808 < g * (P - 1 : ℝ) * L)
    (h₂ : 3.026 + (1 + g) * 0.6931471808 < (g * (P - 1 : ℝ) - P / 3) * L) :
    X < Y := by
  by_contra! hx
  have hH := hL.trans (log_le_log (by exact_mod_cast hY) (by exact_mod_cast hx : (Y : ℝ) ≤ X))
  have hp' : (P : ℝ) ≤ p := by exact_mod_cast hp
  have hgm := mul_nonneg (sub_nonneg.mpr hg) (sub_nonneg.mpr hp')
  have hm : g * (P - 1 : ℝ) - P / 3 ≤ g * (p - 1 : ℝ) - p / 3 := by
    linarith only [hgm]
  have hn : 0 ≤ (P : ℝ) := by positivity
  have hg' : 0 ≤ g := by linarith only [hg]
  have hlog := mul_le_mul_of_nonneg_left log_two_lt_d9.le hg'
  rcases max_choice (9 : ℝ) (p * log X / 3 + log 2) with he | he <;> rw [he] at h
  · have ha : g * (P - 1 : ℝ) * L ≤ g * (p - 1 : ℝ) * log X :=
      mul_le_mul (mul_le_mul_of_nonneg_left (sub_le_sub_right hp' 1) hg') hH hl
        (by linarith only [hw, hm, hn, hp'])
    linarith only [h, ha, hlog, h₁]
  · have hb := mul_le_mul hm hH hl (hw.trans hm)
    linarith only [h, hb, hlog, log_two_lt_d9, h₂]



private theorem log_lb_2 : (0.693147 : ℝ) ≤ log ((2 : ℤ) : ℝ) := by
  push_cast
  exact log_lower 1 0 0 (by norm_num) (by norm_num)

private theorem log_lb_3 : (1.098612 : ℝ) ≤ log ((3 : ℤ) : ℝ) := by
  push_cast
  exact log_lower 0 1 0 (by norm_num) (by norm_num)

private theorem log_lb_4 : (1.386294 : ℝ) ≤ log ((4 : ℤ) : ℝ) := by
  push_cast
  exact log_lower 2 0 0 (by norm_num) (by norm_num)

private theorem log_lb_5 : (1.609437 : ℝ) ≤ log ((5 : ℤ) : ℝ) := by
  push_cast
  exact log_lower 0 0 1 (by norm_num) (by norm_num)

private theorem log_lb_6 : (1.776104 : ℝ) ≤ log ((6 : ℤ) : ℝ) := by
  push_cast
  exact log_lower 0 0 1 (by norm_num) (by norm_num)

private theorem log_lb_7 : (1.934616 : ℝ) ≤ log ((7 : ℤ) : ℝ) := by
  push_cast
  exact log_lower 1 1 0 (by norm_num) (by norm_num)

private theorem log_lb_8 : (1.984437 : ℝ) ≤ log ((8 : ℤ) : ℝ) := by
  push_cast
  exact log_lower 0 0 1 (by norm_num) (by norm_num)

private theorem log_lb_10 : (2.302585 : ℝ) ≤ log ((10 : ℤ) : ℝ) := by
  push_cast
  exact log_lower 1 0 1 (by norm_num) (by norm_num)

private theorem log_lb_12 : (2.484906 : ℝ) ≤ log ((12 : ℤ) : ℝ) := by
  push_cast
  exact log_lower 2 1 0 (by norm_num) (by norm_num)

private theorem log_lb_14 : (2.636621 : ℝ) ≤ log ((14 : ℤ) : ℝ) := by
  push_cast
  exact log_lower 0 1 1 (by norm_num) (by norm_num)

private theorem log_lb_18 : (2.874716 : ℝ) ≤ log ((18 : ℤ) : ℝ) := by
  push_cast
  exact log_lower 0 1 1 (by norm_num) (by norm_num)

private theorem log_lb_19 : (2.918576 : ℝ) ≤ log ((19 : ℤ) : ℝ) := by
  push_cast
  exact log_lower 0 1 1 (by norm_num) (by norm_num)

private theorem log_lb_29 : (3.356806 : ℝ) ≤ log ((29 : ℤ) : ℝ) := by
  push_cast
  exact log_lower 0 0 2 (by norm_num) (by norm_num)

private theorem log_lb_35 : (3.544054 : ℝ) ≤ log ((35 : ℤ) : ℝ) := by
  push_cast
  exact log_lower 1 1 1 (by norm_num) (by norm_num)

private theorem log_lb_55 : (4.002932 : ℝ) ≤ log ((55 : ℤ) : ℝ) := by
  push_cast
  exact log_lower 1 0 2 (by norm_num) (by norm_num)

private theorem log_lb_64 : (4.158883 : ℝ) ≤ log ((64 : ℤ) : ℝ) := by
  push_cast
  exact log_lower 6 0 0 (by norm_num) (by norm_num)

private theorem log_lb_101 : (4.615071 : ℝ) ≤ log ((101 : ℤ) : ℝ) := by
  push_cast
  exact log_lower 2 0 2 (by norm_num) (by norm_num)

private theorem log_lb_139 : (4.934051 : ℝ) ≤ log ((139 : ℤ) : ℝ) := by
  push_cast
  exact log_lower 0 3 1 (by norm_num) (by norm_num)

private theorem log_lb_182 : (5.203945 : ℝ) ≤ log ((182 : ℤ) : ℝ) := by
  push_cast
  exact log_lower 2 2 1 (by norm_num) (by norm_num)

private theorem log_lb_210 : (5.344671 : ℝ) ≤ log ((210 : ℤ) : ℝ) := by
  push_cast
  exact log_lower 0 2 2 (by norm_num) (by norm_num)

private theorem log_lb_234 : (5.454561 : ℝ) ≤ log ((234 : ℤ) : ℝ) := by
  push_cast
  exact log_lower 0 2 2 (by norm_num) (by norm_num)

private theorem log_lb_630 : (6.445688 : ℝ) ≤ log ((630 : ℤ) : ℝ) := by
  push_cast
  exact log_lower 0 0 4 (by norm_num) (by norm_num)

private theorem log_lb_1900 : (7.549521 : ℝ) ≤ log ((1900 : ℤ) : ℝ) := by
  push_cast
  exact log_lower 0 1 4 (by norm_num) (by norm_num)

private theorem log_lb_1932 : (7.566291 : ℝ) ≤ log ((1932 : ℤ) : ℝ) := by
  push_cast
  exact log_lower 3 5 0 (by norm_num) (by norm_num)

private theorem log_lb_5300 : (8.573655 : ℝ) ≤ log ((5300 : ℤ) : ℝ) := by
  push_cast
  exact log_lower 0 2 4 (by norm_num) (by norm_num)

private theorem log_lb_162000 : (11.994706 : ℝ) ≤ log ((162000 : ℤ) : ℝ) := by
  push_cast
  exact log_lower 1 0 7 (by norm_num) (by norm_num)

private theorem cap_split {X A B : ℤ} {p P : ℕ}
    (hs : P ≤ p → X < A) (hf : X < B) : X < (if P ≤ p then A else B) := by
  split
  · exact hs ‹P ≤ p›
  · exact hf

def cubicCap (p : ℕ) : ℤ :=
  if 97 ≤ p then 2 else if 61 ≤ p then 3 else if 53 ≤ p then 4 else
  if 47 ≤ p then 5 else if 41 ≤ p then 6 else if 37 ≤ p then 7 else
  if 31 ≤ p then 12 else if 29 ≤ p then 14 else if 23 ≤ p then 35 else
  if 19 ≤ p then 101 else if 17 ≤ p then 234 else if 13 ≤ p then 5300 else 162000

private theorem cubicCap_lt {p : ℕ} {X : ℤ} (hp : 11 ≤ p) (hX : 2 ≤ X)
    (h : (0.400 : ℝ) * (((p : ℝ) - 1) * log X - log 2) ≤
      max 9 (p * log X / 3 + log 2) + 3.026) :
    p < 97 ∧ X < cubicCap p := by
  have hcap : X < cubicCap p := by
    unfold cubicCap
    refine cap_split (fun hP => odd_step h hP (by norm_num) log_lb_2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
    refine cap_split (fun hP => odd_step h hP (by norm_num) log_lb_3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
    refine cap_split (fun hP => odd_step h hP (by norm_num) log_lb_4
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
    refine cap_split (fun hP => odd_step h hP (by norm_num) log_lb_5
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
    refine cap_split (fun hP => odd_step h hP (by norm_num) log_lb_6
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
    refine cap_split (fun hP => odd_step h hP (by norm_num) log_lb_7
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
    refine cap_split (fun hP => odd_step h hP (by norm_num) log_lb_12
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
    refine cap_split (fun hP => odd_step h hP (by norm_num) log_lb_14
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
    refine cap_split (fun hP => odd_step h hP (by norm_num) log_lb_35
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
    refine cap_split (fun hP => odd_step h hP (by norm_num) log_lb_101
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
    refine cap_split (fun hP => odd_step h hP (by norm_num) log_lb_234
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
    refine cap_split (fun hP => odd_step h hP (by norm_num) log_lb_5300
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
    exact odd_step h hp (by norm_num) log_lb_162000
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, hcap⟩
  by_contra! hp'
  rw [cubicCap, ite_eq_left hp'] at hcap
  exact (not_lt_of_ge hX) hcap

def fourthCap (p : ℕ) : ℤ :=
  if 67 ≤ p then 2 else if 43 ≤ p then 3 else if 37 ≤ p then 4 else
  if 31 ≤ p then 5 else if 29 ≤ p then 6 else if 23 ≤ p then 10 else
  if 19 ≤ p then 19 else if 17 ≤ p then 29 else if 13 ≤ p then 139 else 630

private theorem fourthCap_lt {p : ℕ} {X : ℤ} (hp : 11 ≤ p) (hX : 2 ≤ X)
    (h : (0.429 : ℝ) * (((p : ℝ) - 1) * log X - log 2) ≤
      max 9 (p * log X / 3 + log 2) + 3.026) :
    p < 67 ∧ X < fourthCap p := by
  have hcap : X < fourthCap p := by
    unfold fourthCap
    refine cap_split (fun hP => odd_step h hP (by norm_num) log_lb_2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
    refine cap_split (fun hP => odd_step h hP (by norm_num) log_lb_3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
    refine cap_split (fun hP => odd_step h hP (by norm_num) log_lb_4
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
    refine cap_split (fun hP => odd_step h hP (by norm_num) log_lb_5
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
    refine cap_split (fun hP => odd_step h hP (by norm_num) log_lb_6
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
    refine cap_split (fun hP => odd_step h hP (by norm_num) log_lb_10
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
    refine cap_split (fun hP => odd_step h hP (by norm_num) log_lb_19
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
    refine cap_split (fun hP => odd_step h hP (by norm_num) log_lb_29
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
    refine cap_split (fun hP => odd_step h hP (by norm_num) log_lb_139
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
    exact odd_step h hp (by norm_num) log_lb_630
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, hcap⟩
  by_contra! hp'
  rw [fourthCap, ite_eq_left hp'] at hcap
  exact (not_lt_of_ge hX) hcap

def higherCap (p : ℕ) : ℤ :=
  if 59 ≤ p then 2 else if 41 ≤ p then 3 else if 31 ≤ p then 4 else
  if 29 ≤ p then 5 else if 23 ≤ p then 8 else if 19 ≤ p then 12 else
  if 17 ≤ p then 18 else if 13 ≤ p then 64 else 210

private theorem higherCap_lt {p : ℕ} {X : ℤ} (hp : 11 ≤ p) (hX : 2 ≤ X)
    (h : (0.442 : ℝ) * (((p : ℝ) - 1) * log X - log 2) ≤
      max 9 (p * log X / 3 + log 2) + 3.026) :
    p < 59 ∧ X < higherCap p := by
  have hcap : X < higherCap p := by
    unfold higherCap
    refine cap_split (fun hP => odd_step h hP (by norm_num) log_lb_2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
    refine cap_split (fun hP => odd_step h hP (by norm_num) log_lb_3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
    refine cap_split (fun hP => odd_step h hP (by norm_num) log_lb_4
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
    refine cap_split (fun hP => odd_step h hP (by norm_num) log_lb_5
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
    refine cap_split (fun hP => odd_step h hP (by norm_num) log_lb_8
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
    refine cap_split (fun hP => odd_step h hP (by norm_num) log_lb_12
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
    refine cap_split (fun hP => odd_step h hP (by norm_num) log_lb_18
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
    refine cap_split (fun hP => odd_step h hP (by norm_num) log_lb_64
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
    exact odd_step h hp (by norm_num) log_lb_210
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, hcap⟩
  by_contra! hp'
  rw [higherCap, ite_eq_left hp'] at hcap
  exact (not_lt_of_ge hX) hcap

/-- The lower endpoint of the excluded tail. -/
def oddLimit (q : ℕ) : ℕ := if q = 3 then 97 else if q = 4 then 67 else 59

/-- Strict upper bound for the normalized height parameter in §3.1. -/
def oddCap (p q : ℕ) : ℤ :=
  if q = 3 then cubicCap p else if q = 4 then fourthCap p else higherCap p

/-- The full table in the rational certificate for §3.1, including both
branches of the maximum. No primality assumption on either variable is needed. -/
theorem odd_cutoff {p q : ℕ} {X : ℤ} (hp : 11 ≤ p) (_hq : 3 ≤ q) (hX : 2 ≤ X)
    (h : OddBound p q X) : p < oddLimit q ∧ X < oddCap p q := by
  unfold OddBound oddRate at h
  unfold oddLimit oddCap
  by_cases h3 : q = 3
  · simp only [h3, ↓reduceIte] at h ⊢
    exact cubicCap_lt hp hX h
  by_cases h4 : q = 4
  · simp only [h4, ↓reduceIte] at h ⊢
    exact fourthCap_lt hp hX h
  · simp only [h3, h4, ↓reduceIte] at h ⊢
    exact higherCap_lt hp hX h

theorem odd_solution_cutoff {p q ε : ℕ} {x y z : ℤ}
    (hs : IsSolution p x y z ε q) (hn : |x| ≠ |y|) (hp : 11 ≤ p) (hq : 3 ≤ q)
    (h : OddBound p q (max |x| |y|)) :
    p < oddLimit q ∧ max |x| |y| < oddCap p q := by
  obtain ⟨_, _, _, _, hX, _, _, h2, _⟩ := hs.normalization hn
  rw [hX] at h2
  exact odd_cutoff hp hq h2 h

/-- The real additive term B(T) in the cyclic comparison. -/
def B (T : ℝ) : ℝ :=
  2 * log T + 2 * (T / (T - 1) * log T - log (T - 1)) - 4.83

theorem odd_cost : log 6 + max 0 (log 6 + B 4) < 3.026 := by
  have h6 : log 6 = log 2 + log 3 := by
    rw [← log_mul (by norm_num) (by norm_num)]
    norm_num
  have h4 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    norm_num
  rcases max_choice (0 : ℝ) (log 6 + B 4) with he | he <;> rw [he]
  · linarith only [h6, log_two_lt_d9, log_three_lt_d9]
  · unfold B
    rw [show (4 : ℝ) - 1 = 3 by norm_num]
    linarith only [h6, h4, log_two_lt_d9, log_three_lt_d9]

def squareCost (T : ℝ) : ℝ :=
  11 / 6 * log 2 + log 3 + max 0 (log 3 + B T)

theorem square_cost_two : squareCost 2 < 2.8 := by
  unfold squareCost
  rcases max_choice (0 : ℝ) (log 3 + B 2) with he | he <;> rw [he]
  · linarith only [log_two_lt_d9, log_three_lt_d9]
  · unfold B
    rw [show (2 : ℝ) - 1 = 1 by norm_num, log_one]
    linarith only [log_two_lt_d9, log_three_lt_d9]

theorem square_cost_small : squareCost (7 / 4) < 2.95 := by
  have h7 := log_le_sub_one_of_pos (show (0 : ℝ) < (7 / 4) / (3^2 / 5) by norm_num)
  rw [log_div (by norm_num) (by norm_num), log_div (by norm_num : (3 : ℝ) ^ 2 ≠ 0)
     (by norm_num), log_pow] at h7
  push_cast at h7
  have h4 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    norm_num
  unfold squareCost
  rcases max_choice (0 : ℝ) (log 3 + B (7 / 4)) with he | he <;> rw [he]
  · linarith only [log_two_lt_d9, log_three_lt_d9]
  · unfold B
    rw [show (7 : ℝ) / 4 - 1 = 3 / 4 by norm_num, log_div (by norm_num : (3 : ℝ) ≠ 0)
     (by norm_num), h4]
    linarith only [h7, log_two_lt_d9, log_three_lt_d9, log_five_gt_d9]

def squareT (p : ℕ) : ℝ := if 31 ≤ p then 2 else 7 / 4

def squareRate (p : ℕ) : ℝ :=
  if 41 ≤ p then 0.3626 else if 31 ≤ p then 0.3614 else if 29 ≤ p then 0.3641 else 0.3617

/-- The two possible branches of A_* in §3.2. -/
def SquareBound (p : ℕ) (X : ℤ) : Prop :=
  (p : ℝ) / 3 * log X + 4 / 3 * log 2 ≤ 9 + 2 / 3 * log 2 ∨
  ((squareRate p - 1 / 3) * p - 1 / 2) * log X ≤ squareCost (squareT p)

private theorem square_step {p P : ℕ} {X : ℤ} {b T C L : ℝ}
    (h : (p : ℝ) / 3 * log X + 4 / 3 * log 2 ≤ 9 + 2 / 3 * log 2 ∨
      ((b - 1 / 3) * p - 1 / 2) * log X ≤ squareCost T)
    (hc : squareCost T < C) (hp : P ≤ p) (hL : 0 ≤ L) (hb : 1 / 3 ≤ b)
    (hk : 0 ≤ (b - 1 / 3) * P - 1 / 2)
    (h₁ : 9 - 2 / 3 * 0.6931471803 < P / 3 * L)
    (h₂ : C < ((b - 1 / 3) * P - 1 / 2) * L) : log X < L := by
  by_contra! hH
  have hp' : (P : ℝ) ≤ p := by exact_mod_cast hp
  rcases h with h | h
  · have hm : (P : ℝ) / 3 * L ≤ (p : ℝ) / 3 * log X :=
      mul_le_mul (div_le_div_of_nonneg_right hp' (by norm_num)) hH hL (by positivity)
    linarith only [h, h₁, hm, log_two_gt_d9]
  · have hm := sub_le_sub_right (mul_le_mul_of_nonneg_left hp' (sub_nonneg.mpr hb)) (1/2)
    exact (not_lt_of_ge ((mul_le_mul hm hH hL (hk.trans hm)).trans h)) (hc.trans h₂)

private theorem lt_of_log_lower {X Y : ℤ} {L : ℝ}
    (hy : 0 < Y) (hl : L ≤ log Y) (h : log X < L) : X < Y := by
  by_contra! hxy
  exact (not_lt_of_ge (hl.trans (log_le_log (by exact_mod_cast hy)
    (by exact_mod_cast hxy : (Y : ℝ) ≤ X)))) h

theorem square_23_cutoff {X : ℤ} (h : SquareBound 23 X) : log X < 20 :=
  square_step (p := 23) (b := 0.3617) h square_cost_small le_rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def squareCap (p : ℕ) : ℤ :=
  if 157 ≤ p then 2 else if 41 ≤ p then 55 else if 37 ≤ p then 182 else
  if 31 ≤ p then 1932 else 1900

/-- The square cutoffs of §3.2. The result applies to all integers p ≥ 29 for
which the two-branch estimate holds. -/
theorem square_cutoff {p : ℕ} {X : ℤ} (hp : 29 ≤ p) (hX : 2 ≤ X) (h : SquareBound p X) :
    p < 157 ∧ X < squareCap p := by
  have hcap : X < squareCap p := by
    unfold squareCap
    unfold SquareBound squareT squareRate at h
    by_cases h41 : 41 ≤ p
    · have h31 : 31 ≤ p := by omega
      simp only [h41, h31, ↓reduceIte] at h
      refine cap_split (fun h157 => lt_of_log_lower (by norm_num) log_lb_2
        (square_step h square_cost_two h157 (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num))) ?_
      rw [ite_eq_left h41]
      exact lt_of_log_lower (by norm_num) log_lb_55 (square_step h square_cost_two h41
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    have h157 : ¬ 157 ≤ p := by omega
    simp only [h157, h41, ↓reduceIte]
    by_cases h31 : 31 ≤ p
    · simp only [h41, h31, ↓reduceIte] at h
      refine cap_split (fun h37 => lt_of_log_lower (by norm_num) log_lb_182
        (square_step h square_cost_two h37 (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num))) ?_
      rw [ite_eq_left h31]
      exact lt_of_log_lower (by norm_num) log_lb_1932 (square_step h square_cost_two h31
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    have h37 : ¬ 37 ≤ p := by omega
    simp only [h37, h31, ↓reduceIte]
    simp only [h41, h31, hp, ↓reduceIte] at h
    exact lt_of_log_lower (by norm_num) log_lb_1900 (square_step h square_cost_small hp
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  refine ⟨?_, hcap⟩
  by_contra! hp'
  rw [squareCap, ite_eq_left hp'] at hcap
  exact (not_lt_of_ge hX) hcap

theorem square_solution_cutoff {p ε : ℕ} {x y z : ℤ}
    (hs : IsSolution p x y z ε 2) (hn : |x| ≠ |y|) (hp : 29 ≤ p)
    (h : SquareBound p (max |x| |y|)) :
    p < 157 ∧ max |x| |y| < squareCap p := by
  obtain ⟨_, _, _, _, hX, _, _, h2, _⟩ := hs.normalization hn
  rw [hX] at h2
  exact square_cutoff hp h2 h

/-! ### Reducing the summed comparisons to their explicit bounds -/

/-- Elementary logarithmic lower bound for the perfect power, with absolute
value on z so that both signs of an even power are covered. -/
theorem log_power_lower {p q ε : ℕ} {x y z : ℤ} (hs : IsSolution p x y z ε q)
    (hn : |x| ≠ |y|) :
    ((p : ℝ) - 1) * log (max |x| |y| : ℤ) - log 2 ≤
      (q : ℝ) * log (|z| : ℤ) + ε * log p := by
  have hx := lt_of_lt_of_le (abs_pos.mpr hs.x_ne_zero) (le_max_left |x| |y|)
  have hp : (0 : ℝ) < p := by exact_mod_cast hs.hp.pos
  have hz : (0 : ℝ) < (|z| : ℤ) := by exact_mod_cast abs_pos.mpr hs.z_ne_zero
  have h := (hs.size_bounds hn).1
  rw [hs.heq] at h
  have h' : ((max |x| |y| : ℤ) : ℝ) ^ (p - 1) ≤
      2 * ((p : ℝ)^ε * ((|z| : ℤ) : ℝ)^q) := by
    have ha := le_abs_self (z ^ q)
    rw [abs_pow] at ha
    have hi := h.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ha (pow_nonneg (Int.natCast_nonneg p) ε)) (by decide))
    exact_mod_cast hi
  have hm := log_le_log (pow_pos (by exact_mod_cast hx) _) h'
  rw [log_pow, log_mul (by norm_num) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, Nat.cast_sub hs.hp.one_lt.le, Nat.cast_one] at hm
  linarith only [hm]

/-- The odd-cover summed inequality after inserting the local gains and
the determinant, before replacing the logarithm of the perfect power. -/
def OddComparison (p q ε : ℕ) (X z : ℤ) : Prop :=
  oddRate q * ((q : ℝ) * log (|z| : ℤ) + ε * log p) - log 2 - log 3 / 2 ≤
    max 9 (p * log X / 3 + log 2) + log (√3) + max 0 (log 6 + B 4)

theorem OddComparison.bound {p q ε : ℕ} {x y z : ℤ} (hs : IsSolution p x y z ε q)
    (hn : |x| ≠ |y|) (hc : OddComparison p q ε (max |x| |y|) z) :
    OddBound p q (max |x| |y|) := by
  have hg : 0 ≤ oddRate q := by unfold oddRate; split_ifs <;> norm_num
  have h := mul_le_mul_of_nonneg_left (log_power_lower hs hn) hg
  have hcost := odd_cost
  have h6 : log 6 = log 2 + log 3 := by
    rw [← log_mul (by norm_num) (by norm_num)]
    norm_num
  unfold OddComparison at hc
  rw [log_sqrt (by norm_num), h6] at hc
  rw [h6] at hcost
  unfold OddBound
  linarith only [h, hcost, hc]

/-- The square-cover inequality after bounding the loss from the single
valuations by log |x+y|/2, before choosing the larger branch of A_*. -/
def SquareComparison (p : ℕ) (x y : ℤ) : Prop :=
  let H := log (max |x| |y| : ℤ)
  squareRate p * p * H - log 3 / 2 - log (|x + y| : ℤ) / 2 ≤
    max ((p : ℝ) / 3 * H + 4 / 3 * log 2) (9 + 2 / 3 * log 2) +
      log (√3) + max 0 (log 3 + B (squareT p))

theorem SquareComparison.bound {p ε : ℕ} {x y z : ℤ} (hs : IsSolution p x y z ε 2)
    (hc : SquareComparison p x y) : SquareBound p (max |x| |y|) := by
  have hx := lt_of_lt_of_le (abs_pos.mpr hs.x_ne_zero) (le_max_left |x| |y|)
  have hu : (0 : ℝ) < (|x + y| : ℤ) := by exact_mod_cast abs_pos.mpr hs.add_ne_zero
  have hv : |x + y| ≤ 2 * max |x| |y| :=
    (abs_add_le x y).trans (by rw [two_mul]; exact add_le_add (le_max_left ..) (le_max_right ..))
  have hg := log_le_log hu (show ((|x + y| : ℤ) : ℝ) ≤ 2 * (max |x| |y| : ℤ)
    by exact_mod_cast hv)
  rw [log_mul (by norm_num) (by exact_mod_cast hx.ne')] at hg
  unfold SquareComparison at hc
  dsimp only at hc
  rw [log_sqrt (by norm_num)] at hc
  unfold SquareBound squareCost
  by_cases h : (p : ℝ) / 3 * log (max |x| |y| : ℤ) + 4 / 3 * log 2 ≤ 9 + 2 / 3 * log 2
  · exact .inl h
  rw [max_eq_left (le_of_not_ge h)] at hc
  right
  linarith only [hg, hc]

end
end CyclotomicForms.Section3

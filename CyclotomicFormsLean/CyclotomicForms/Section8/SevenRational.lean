import CyclotomicForms.Section2.Applications
import CyclotomicForms.Section3.OddJets
import CyclotomicForms.Section8.SevenBounds

/-!
# An unconditional rational comparison at the seventh cyclotomic form

The local estimates used in Section 3 also apply at index seven. They
give a finite box at every exponent ≥ 5, including exponent seven itself.
No small-field height comparison is required.
-/

namespace CyclotomicForms.Section8

open Real Section3 Section5 Section9

variable {x y z : ℤ} {q ε : ℕ}

theorem seven_rational_bound (hq : 3 ≤ q) (hs : IsSolution 7 x y z ε q)
    (hn : |x| ≠ |y|) : OddBound 7 q (max |x| |y|) := by
  obtain ⟨X, Y, h, _, he, _, hy, _⟩ := hs.normalization hn
  have hc := odd_comparison_local h hy (odd_local h (by decide) hq)
  rw [he] at hc
  exact hc.comparison.bound hs hn

theorem seven_rational_cube (hs : IsSolution 7 x y z ε 3) (hn : |x| ≠ |y|) :
    log (max |x| |y| : ℤ) < 60 := by
  have hc := seven_rational_bound (by decide) hs hn
  norm_num [OddBound, oddRate] at hc
  push_cast
  rcases max_choice (9 : ℝ) (7 * log (max |(x : ℝ)| |(y : ℝ)|) / 3 + log 2) with he | he <;>
    rw [he] at hc <;> linarith only [hc, log_two_lt_d9]

theorem seven_rational_fourth (hs : IsSolution 7 x y z ε 4) (hn : |x| ≠ |y|) :
    log (max |x| |y| : ℤ) < 17 := by
  have hc := seven_rational_bound (by decide) hs hn
  norm_num [OddBound, oddRate] at hc
  push_cast
  rcases max_choice (9 : ℝ) (7 * log (max |(x : ℝ)| |(y : ℝ)|) / 3 + log 2) with he | he <;>
    rw [he] at hc <;> linarith only [hc, log_two_lt_d9]

theorem seven_rational_height (h5 : 5 ≤ q) (hs : IsSolution 7 x y z ε q)
    (hn : |x| ≠ |y|) : log (max |x| |y| : ℤ) < 12.64 := by
  have hc := seven_rational_bound (by omega) hs hn
  norm_num [OddBound, oddRate, show q ≠ 3 by omega, show q ≠ 4 by omega] at hc
  push_cast
  rcases max_choice (9 : ℝ) (7 * log (max |(x : ℝ)| |(y : ℝ)|) / 3 + log 2) with he | he <;>
    rw [he] at hc <;> linarith only [hc, log_two_lt_d9]

theorem seven_rational_box (h5 : 5 ≤ q) (hs : IsSolution 7 x y z ε q)
    (hn : |x| ≠ |y|) : q ≤ 23 ∧ max |x| |y| < 330000 := by
  have hx := seven_rational_height h5 hs hn
  constructor
  · by_contra! hq
    have hb : (3.365 : ℝ) ≤ log 29 ∧ log 29 ≤ 4 :=
      log_interval 1 1 1 0 0 0 (by norm_num) (by norm_num) (by norm_num)
    have hlow := log_lower_at (show 24 ≤ q by omega) (by norm_num) (seven_base hs hn)
      (by norm_num : (0 : ℝ) ≤ 3.365) (by simpa only [Int.cast_ofNat] using hb.1)
    have hu := hs.log_power_upper (by decide) hn
    push_cast at hu hlow hx
    linarith only [hlow, hu, hx, log_seven_upper]
  · have hb : (12.64 : ℝ) ≤ log 330000 ∧ log 330000 ≤ 13 :=
      log_interval 5 4 3 0 0 0 (by norm_num) (by norm_num) (by norm_num)
    have hx0 := (abs_pos.mpr hs.x_ne_zero).trans_le (le_max_left |x| |y|)
    have hr : (0 : ℝ) < (max |x| |y| : ℤ) := by exact_mod_cast hx0
    exact_mod_cast (log_lt_log_iff hr (by norm_num : (0 : ℝ) < 330000)).mp (hx.trans_le hb.1)

end CyclotomicForms.Section8

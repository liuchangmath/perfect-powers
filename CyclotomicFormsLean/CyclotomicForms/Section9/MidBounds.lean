import CyclotomicForms.Section9.FifthComplete

/-!
# Refined quintic base bounds at exponents 14 and 15

The comparison behind the height table applies to both composite
exponents. Using their actual exponents in the power inequality gives
smaller search intervals than the bound shared with exponent 13.
-/

namespace CyclotomicForms.Section9

open Real

variable {x y z : ℤ} {ε : ℕ}

private theorem base_of_log_lower {q : ℕ} {Z : ℤ} {L : ℝ}
    (hs : IsSolution 5 x y z ε q) (hn : |x| ≠ |y|) (hq : 5 ≤ q)
    (hz : 0 < Z) (hl : 0 ≤ L) (hb : L ≤ log Z)
    (hc : 1.6094379126 + 4 * logCap q ≤ (q : ℝ) * L) : |z| ≤ Z := by
  by_contra! h
  have hlow := log_lower_at (le_refl q) hz h.le hl hb
  have hu := hs.log_power_upper (by decide) hn
  have hx := quintic_height hs hn hq
  rw [show ((5 : ℕ) : ℝ) = 5 by norm_num, show (5 : ℝ) - 1 = 4 by norm_num] at hu
  linarith only [hu, hx, hc, hlow, log_five_lt_d9]

theorem base14 (hs : IsSolution 5 x y z ε 14) (hn : |x| ≠ |y|) : |z| ≤ 400000 := by
  have hb : (12.88 : ℝ) ≤ log 400000 ∧ log 400000 ≤ 13 :=
    log_interval 7 0 5 0 0 0 (by norm_num) (by norm_num) (by norm_num)
  exact base_of_log_lower (L := 12.88) hs hn (by decide) (by norm_num) (by norm_num)
    (by simpa only [Int.cast_ofNat] using hb.1) (by norm_num [logCap])

theorem base15 (hs : IsSolution 5 x y z ε 15) (hn : |x| ≠ |y|) : |z| ≤ 170000 := by
  have hb : (12.02 : ℝ) ≤ log 170000 ∧ log 170000 ≤ 13 :=
    log_interval 11 4 0 0 0 0 (by norm_num) (by norm_num) (by norm_num)
  exact base_of_log_lower (L := 12.02) hs hn (by decide) (by norm_num) (by norm_num)
    (by simpa only [Int.cast_ofNat] using hb.1) (by norm_num [logCap])

end CyclotomicForms.Section9

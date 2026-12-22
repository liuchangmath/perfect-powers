import CyclotomicForms.Section9.FifthComplete

/-! Eliminate H directly in the comparison for the measured norm.
Keeping the twist until the last inequality gives separate base bounds. -/
namespace CyclotomicForms.Section9
open Real Section3

variable {x y z : ℤ} {q ε : ℕ}

/-- Strict upper bounds, used only for the three indicated exponents. -/
def twistCap (q ε : ℕ) : ℤ :=
  if q = 5 then (if ε = 0 then 14 * 10^48 else 23 * 10^49)
  else if q = 7 then (if ε = 0 then 31 * 10^14 else 77 * 10^14)
  else (if ε = 0 then 14280000 else 21750000)

private theorem cap {Z : ℤ} {L C : ℝ} (hs : IsSolution 5 x y z ε q)
    (hn : |x| ≠ |y|) (hq : 5 ≤ q)
    (hb : 1 / 3 ≤ (row q).rate)
    (hc : max 0 (log 12 + B (row q).T) ≤ C)
    (hz : 0 < Z) (hl : 0 ≤ L) (ht : L ≤ log Z)
    (hsmall : 9 + 1.0986122888 + 3/4 * 1.6094379126 + C <
      (row q).rate * ((q:ℝ)*L/4))
    (hlarge : 0.6931471808 + 1.1314343/3 + 1.0986122888 + 3/4 * 1.6094379126 +
      (0.6931471808 + ε * 1.6094379126)/12 + C <
      ((row q).rate - 1/3) * ((q:ℝ)*L/4)) : |z| < Z := by
  by_contra! h
  have hlow := log_lower_at (le_refl q) hz h hl ht
  have hx := log_power_lower hs hn
  rw [show ((5 : ℕ) : ℝ) = 5 by norm_num] at hx
  have hm := mul_le_mul_of_nonneg_left log_five_lt_d9.le (Nat.cast_nonneg ε)
  obtain ⟨X,Y,hs',_,hx',_,hy,_⟩ := hs.normalization hn
  have hu := (quintic_cover hs' hy hq).comparison hq
  unfold Comparison HeightRow.comparison at hu
  rw [hx',log_sqrt (by norm_num)] at hu
  have hqL : (q:ℝ)*L/4 ≤ (q:ℝ)*log (|z| : ℤ)/4 := by linarith only [hlow]
  rcases max_choice (9:ℝ) (log 2 + (log (31 / 10) + log (max |x| |y| : ℤ))/3) with ha | ha
  · rw [ha] at hu
    have h0 := mul_le_mul_of_nonneg_left hqL (le_trans (by norm_num) hb)
    linarith only [hu,h0,hc,hsmall,log_three_lt_d9,log_five_lt_d9]
  · rw [ha] at hu
    have h1 := mul_le_mul_of_nonneg_left hqL (sub_nonneg.mpr hb)
    linarith only [hu,h1,hc,hlarge,hx,hm,log_two_lt_d9,log_three_lt_d9,log_five_lt_d9,log_31_10.2]

theorem below_twistCap (hs : IsSolution 5 x y z ε q) (hn : |x| ≠ |y|)
    (hq : q = 5 ∨ q = 7 ∨ q = 11) : |z| < twistCap q ε := by
  rcases hq with rfl|rfl|rfl <;> rcases hs.hε with h|h <;> subst ε
  · have ht : (113.16 : ℝ) ≤ log 14000000000000000000000000000000000000000000000000 ∧ log 14000000000000000000000000000000000000000000000000 ≤ 120 :=
      log_interval 50 7 44 0 0 0 (by norm_num) (by norm_num) (by norm_num)
    exact cap (L := 113.16) hs hn (by decide) (by norm_num [row, HeightRow.rate])
      cost_5 (by norm_num [twistCap]) (by norm_num)
      (by norm_num [twistCap] at ht ⊢; exact ht.1)
      (by norm_num [row, HeightRow.rate]) (by norm_num [row, HeightRow.rate])
  · have ht : (115.96 : ℝ) ≤ log 230000000000000000000000000000000000000000000000000 ∧ log 230000000000000000000000000000000000000000000000000 ≤ 120 :=
      log_interval 69 21 28 0 0 0 (by norm_num) (by norm_num) (by norm_num)
    exact cap (L := 115.96) hs hn (by decide) (by norm_num [row, HeightRow.rate])
      cost_5 (by norm_num [twistCap]) (by norm_num)
      (by norm_num [twistCap] at ht ⊢; exact ht.1)
      (by norm_num [row, HeightRow.rate]) (by norm_num [row, HeightRow.rate])
  · have ht : (35.67 : ℝ) ≤ log 3100000000000000 ∧ log 3100000000000000 ≤ 120 :=
      log_interval 9 18 6 0 0 0 (by norm_num) (by norm_num) (by norm_num)
    exact cap (L := 35.67) hs hn (by decide) (by norm_num [row, HeightRow.rate])
      cost_7 (by norm_num [twistCap]) (by norm_num)
      (by norm_num [twistCap] at ht ⊢; exact ht.1)
      (by norm_num [row, HeightRow.rate]) (by norm_num [row, HeightRow.rate])
  · have ht : (36.57 : ℝ) ≤ log 7700000000000000 ∧ log 7700000000000000 ≤ 120 :=
      log_interval 29 15 0 0 0 0 (by norm_num) (by norm_num) (by norm_num)
    exact cap (L := 36.57) hs hn (by decide) (by norm_num [row, HeightRow.rate])
      cost_7 (by norm_num [twistCap]) (by norm_num)
      (by norm_num [twistCap] at ht ⊢; exact ht.1)
      (by norm_num [row, HeightRow.rate]) (by norm_num [row, HeightRow.rate])
  · have ht : (16.474 : ℝ) ≤ log 14280000 ∧ log 14280000 ≤ 120 :=
      log_interval 0 15 0 0 0 0 (by norm_num) (by norm_num) (by norm_num)
    exact cap (L := 16.474) hs hn (by decide) (by norm_num [row, HeightRow.rate])
      cost_11 (by norm_num [twistCap]) (by norm_num)
      (by norm_num [twistCap] at ht ⊢; exact ht.1)
      (by norm_num [row, HeightRow.rate]) (by norm_num [row, HeightRow.rate])
  · have ht : (16.895 : ℝ) ≤ log 21750000 ∧ log 21750000 ≤ 120 :=
      log_interval 4 7 4 0 0 0 (by norm_num) (by norm_num) (by norm_num)
    exact cap (L := 16.895) hs hn (by decide) (by norm_num [row, HeightRow.rate])
      cost_11 (by norm_num [twistCap]) (by norm_num)
      (by norm_num [twistCap] at ht ⊢; exact ht.1)
      (by norm_num [row, HeightRow.rate]) (by norm_num [row, HeightRow.rate])

end CyclotomicForms.Section9

import CyclotomicForms.Section3.Cutoff

/-!
# Section 3. Numerical certificates for the hexagon scores

The eighth-root factors are those of the two flags in the comparison.
These results bound the scores as real numbers. They make no assumption
about a local field, and do not assert admissibility of contact data.
-/

namespace CyclotomicForms.Section3

open Real

noncomputable section

def shortRho : ℝ := (3 / 4 : ℝ) ^ (1 / 8 : ℝ)

def longRho : ℝ := (1 / 12 : ℝ) ^ (1 / 8 : ℝ)

theorem shortRho_pow : shortRho ^ 8 = 3 / 4 := by
  unfold shortRho
  rw [← rpow_mul_natCast (by norm_num)]
  norm_num

theorem longRho_pow : longRho ^ 8 = 1 / 12 := by
  unfold longRho
  rw [← rpow_mul_natCast (by norm_num)]
  norm_num

theorem shortRho_lower : 0.9646786 < shortRho := by
  apply lt_of_pow_lt_pow_left₀ 8 (show 0 ≤ shortRho from rpow_nonneg (by norm_num) _)
  rw [shortRho_pow]
  norm_num

theorem longRho_lower : 0.7329972 < longRho := by
  apply lt_of_pow_lt_pow_left₀ 8 (show 0 ≤ longRho from rpow_nonneg (by norm_num) _)
  rw [longRho_pow]
  norm_num

private theorem contact_mono {p P : ℕ} (c : ℝ) (hc : 0 ≤ c) (hp : P ≤ p) (hP : 0 < P) :
    1 - c / (P : ℝ)^2 ≤ 1 - c / (p : ℝ)^2 := by
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  exact sub_le_sub_left (div_le_div_of_nonneg_left hc (by positivity)
    (pow_le_pow_left₀ hP'.le (by exact_mod_cast hp) _)) _

/-- The average rate when T=4 and d=c(1-1/q). -/
def oddFlagRate (q : ℕ) : ℝ :=
  (2 * (shortRho + longRho) * √(1 - 1 / (q : ℝ)^2) - 2) / 3

private theorem odd_rate_at {q Q : ℕ} {g : ℝ} (hq : Q ≤ q) (hQ : 0 < Q)
    (hr : 0 ≤ 1 - 1 / (Q : ℝ)^2)
    (h : (2 + 3 * g)^2 <
      (2 * (0.9646786 + 0.7329972))^2 * (1 - 1 / (Q : ℝ)^2)) :
    g < oddFlagRate q := by
  have ht := contact_mono 1 (by norm_num) hq hQ
  have ha : 2 * (0.9646786 + 0.7329972) ≤ 2 * (shortRho + longRho) := by
    linarith only [shortRho_lower, longRho_lower]
  have hb := (show (0 : ℝ) ≤ 2 * (0.9646786 + 0.7329972) by norm_num).trans ha
  have hprod := mul_le_mul (pow_le_pow_left₀ (by norm_num) ha 2) ht hr (sq_nonneg _)
  have hs : 2 + 3 * g < 2 * (shortRho + longRho) * √(1 - 1 / (q : ℝ)^2) := by
    apply lt_of_pow_lt_pow_left₀ 2 (mul_nonneg hb (sqrt_nonneg _))
    rw [mul_pow, sq_sqrt (hr.trans ht)]
    exact h.trans_le hprod
  unfold oddFlagRate
  linarith only [hs]

theorem odd_rate_two : 0.313 < oddFlagRate 2 :=
  odd_rate_at (Q := 2) le_rfl (by decide) (by norm_num) (by norm_num)

theorem odd_rate_lt {q : ℕ} (hq : 3 ≤ q) : oddRate q < oddFlagRate q := by
  unfold oddRate
  split
  · subst q
    exact odd_rate_at (Q := 3) le_rfl (by decide) (by norm_num) (by norm_num)
  split
  · subst q
    exact odd_rate_at (Q := 4) le_rfl (by decide) (by norm_num) (by norm_num)
  exact odd_rate_at (Q := 5) (by omega) (by decide) (by norm_num) (by norm_num)

theorem odd_rate_at_index {m : ℝ} (hm : 2 ≤ m) (q : ℕ) :
    oddRate q < m * oddFlagRate 2 := by
  have ht := mul_le_mul hm odd_rate_two.le (by norm_num) (by linarith only [hm])
  unfold oddRate
  split_ifs <;> linarith only [ht]

/-- The exact coefficient b(T,p) in §3.2. -/
def squareFlagRate (T : ℝ) (p : ℕ) : ℝ :=
  (√T * shortRho * √(1 - 4 / (p : ℝ)^2) - 1) / (T - 1)

private theorem pow_eight_sqrt {a : ℝ} (ha : 0 ≤ a) : (√a)^8 = a^4 := by
  rw [show (8 : ℕ) = 2 * 4 by decide, pow_mul, sq_sqrt ha]

private theorem square_rate_at {p P : ℕ} {b T : ℝ} (hp : P ≤ p) (hP : 0 < P)
    (hT : 1 < T) (hr : 0 ≤ 1 - 4 / (P : ℝ)^2)
    (h : (1 + b * (T - 1)) ^ 8 < 3 / 4 * T^4 * (1 - 4 / (P : ℝ)^2)^4) :
    b < squareFlagRate T p := by
  have ht := contact_mono 4 (by norm_num) hp hP
  have hT' : 0 ≤ T := by linarith only [hT]
  have hR : 0 ≤ shortRho := by linarith only [shortRho_lower]
  have hb : 1 + b * (T - 1) < √T * shortRho * √(1 - 4 / (p : ℝ)^2) := by
    apply lt_of_pow_lt_pow_left₀ 8 (by positivity)
    rw [mul_pow, mul_pow, pow_eight_sqrt hT', shortRho_pow, pow_eight_sqrt (hr.trans ht),
      mul_comm (T ^ 4)]
    exact h.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr ht _) (by positivity))
  unfold squareFlagRate
  rw [lt_div_iff₀ (sub_pos.mpr hT)]
  linarith only [hb]

theorem square_rate_lt {p : ℕ} (hp : 23 ≤ p) :
    squareRate p < squareFlagRate (squareT p) p := by
  unfold squareRate squareT
  by_cases h41 : 41 ≤ p
  · simp only [h41, show 31 ≤ p by omega, ↓reduceIte]
    exact square_rate_at h41 (by decide) (by norm_num) (by norm_num) (by norm_num)
  by_cases h31 : 31 ≤ p
  · simp only [h41, h31, ↓reduceIte]
    exact square_rate_at h31 (by decide) (by norm_num) (by norm_num) (by norm_num)
  by_cases h29 : 29 ≤ p
  · simp only [h41, h31, h29, ↓reduceIte]
    exact square_rate_at h29 (by decide) (by norm_num) (by norm_num) (by norm_num)
  simp only [h41, h31, h29, ↓reduceIte]
  exact square_rate_at hp (by decide) (by norm_num) (by norm_num) (by norm_num)

theorem square_rate_loss (p : ℕ) : 4 * squareRate p - 1 ≤ 1 / 2 := by
  unfold squareRate
  split_ifs <;> norm_num

theorem square_rate_at_three {p : ℕ} (hp : 23 ≤ p) {m : ℝ} (hm : 4 ≤ m) :
    squareRate p * m - 1 / 2 ≤ 1 + (m - 4) * squareFlagRate (squareT p) p := by
  have ht := mul_le_mul_of_nonneg_left (square_rate_lt hp).le (sub_nonneg.mpr hm)
  linarith only [square_rate_loss p, ht]

/-! ### Contact parameters and their real scores -/

def ContactFits (Δ c d : ℝ) : Prop := 0 ≤ d ∧ d ≤ c ∧ c ≤ Δ ∧ d ≤ Δ - 1

def flagScore (T ρ vf c d : ℝ) : ℝ :=
  2 * vf + 2 / (T - 1) * (ρ * √(T * d * (2 * c - d)) - c)

theorem odd_contact {q : ℕ} (hq : 2 ≤ q) {m : ℝ} (hm : (q : ℝ) ≤ m) :
    ContactFits m m (m * (1 - 1 / (q : ℝ))) := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hp : (0 : ℝ) < q := by linarith only [hq']
  have hu : 1 / (q : ℝ) ≤ 1 := (div_le_iff₀ hp).mpr (by linarith only [hq'])
  have hd : m * (1 - 1 / (q : ℝ)) ≤ m - 1 := by
    rw [mul_sub, mul_one, ← mul_div_assoc, mul_one]
    exact sub_le_sub_left ((le_div_iff₀ hp).mpr (by simpa using hm)) _
  exact ⟨mul_nonneg (hp.le.trans hm) (sub_nonneg.mpr hu),
    hd.trans (by linarith), le_rfl, hd⟩

theorem square_contact {p : ℕ} (hp : 23 ≤ p) {m : ℝ} (hm : (p : ℝ) ≤ m) :
    ContactFits (m / 2) (m / 2) (m / 2 * (1 - 2 / (p : ℝ))) := by
  have hp' : (23 : ℝ) ≤ p := by exact_mod_cast hp
  have hpos : (0 : ℝ) < p := by linarith only [hp']
  have hu : 2 / (p : ℝ) ≤ 1 := (div_le_iff₀ hpos).mpr (by linarith only [hp'])
  have hd : m / 2 * (1 - 2 / (p : ℝ)) ≤ m / 2 - 1 := by
    rw [mul_sub, mul_one, ← mul_div_assoc]
    exact sub_le_sub_left ((le_div_iff₀ hpos).mpr (by linarith only [hm])) _
  exact ⟨mul_nonneg (by linarith only [hpos, hm]) (sub_nonneg.mpr hu),
    hd.trans (by linarith), le_rfl, hd⟩

theorem square_contact_three {p : ℕ} (hp : 23 ≤ p) {m : ℝ} (hm : (p : ℝ) ≤ m) :
    ContactFits (m / 2 - 3 / 2) (m / 2 - 2) ((m / 2 - 2) * (1 - 2 / (p : ℝ))) := by
  have hp' : (23 : ℝ) ≤ p := by exact_mod_cast hp
  have hpos : (0 : ℝ) < p := by linarith only [hp']
  have hu : 2 / (p : ℝ) ≤ 1 := (div_le_iff₀ hpos).mpr (by linarith only [hp'])
  have hd : (m / 2 - 2) * (1 - 2 / (p : ℝ)) ≤ m / 2 - 2 - 1 / 2 := by
    rw [mul_sub, mul_one, ← mul_div_assoc]
    exact sub_le_sub_left ((le_div_iff₀ hpos).mpr (by linarith only [hp', hm])) _
  exact ⟨mul_nonneg (by linarith only [hp', hm]) (sub_nonneg.mpr hu),
    hd.trans (by linarith), by linarith, by linarith only [hd]⟩

private theorem sqrt_contact {T c : ℝ} (hT : 0 ≤ T) (hc : 0 ≤ c) (s : ℝ) :
    √(T * (c * (1 - s)) * (2 * c - c * (1 - s))) = √T * c * √(1 - s^2) := by
  rw [show T * (c * (1 - s)) * (2 * c - c * (1 - s)) = T * c^2 * (1 - s^2) by ring,
    sqrt_mul (by positivity), sqrt_mul hT, sqrt_sq hc]

theorem odd_flag_average (q : ℕ) {m : ℝ} (hm : 0 ≤ m) :
    let d := m * (1 - 1 / (q : ℝ))
    (flagScore 4 shortRho 0 m d + flagScore 4 longRho 0 m d) / 2 = m * oddFlagRate q := by
  dsimp only [flagScore, oddFlagRate]
  rw [sqrt_contact (by norm_num) hm, div_pow, one_pow,
      show √(4 : ℝ) = 2 by norm_num]
  ring

theorem square_flag_score {T c : ℝ} (hT : 0 ≤ T) (hc : 0 ≤ c) (vf : ℝ) (p : ℕ) :
    flagScore T shortRho vf c (c * (1 - 2 / (p : ℝ))) =
      2 * vf + 2 * c * squareFlagRate T p := by
  unfold flagScore squareFlagRate
  rw [sqrt_contact hT hc, div_pow, show (2 : ℝ)^2 = 4 by norm_num]
  ring

theorem square_flag_bound {p : ℕ} (hp : 23 ≤ p) {m : ℝ} (hm : (p : ℝ) ≤ m) :
    squareRate p * m ≤ flagScore (squareT p) shortRho 0 (m / 2)
      (m / 2 * (1 - 2 / (p : ℝ))) := by
  have hT : 0 ≤ squareT p := by unfold squareT; split <;> norm_num
  have hn := (Nat.cast_nonneg (α := ℝ) p).trans hm
  rw [square_flag_score hT (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (square_rate_lt hp).le hn]

theorem square_flag_bound_three {p : ℕ} (hp : 23 ≤ p) {m : ℝ} (hm : (p : ℝ) ≤ m) :
    squareRate p * m - 1 / 2 ≤ flagScore (squareT p) shortRho (1 / 2) (m / 2 - 2)
      ((m / 2 - 2) * (1 - 2 / (p : ℝ))) := by
  have hT : 0 ≤ squareT p := by unfold squareT; split <;> norm_num
  have hn : 4 ≤ m := (show (4 : ℝ) ≤ p by exact_mod_cast (by omega : 4 ≤ p)).trans hm
  rw [square_flag_score hT (by linarith only [hn])]
  linarith only [square_rate_at_three hp hn]

end
end CyclotomicForms.Section3

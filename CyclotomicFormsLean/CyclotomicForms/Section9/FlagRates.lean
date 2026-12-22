import CyclotomicForms.Section9.Heights
import CyclotomicForms.Section3.Rates

/-!
# Section 9. Exact short and long flag certificates

The local contact orders are the inputs to these numerical estimates.
The admissibility of the algebraic valuations is a separate question.
-/

namespace CyclotomicForms.Section9

open Real
open CyclotomicForms.Section3

noncomputable section

theorem short_multiplier : exp (-(log (4 / 3) / 4) / 2) = shortRho := by
  unfold shortRho
  rw [rpow_def_of_pos (by norm_num), log_div (by norm_num) (by norm_num),
    log_div (by norm_num) (by norm_num)]
  congr 1
  ring

theorem long_multiplier : exp (-(log 12 / 4) / 2) = longRho := by
  unfold longRho
  rw [rpow_def_of_pos (by norm_num), log_div (by norm_num) (by norm_num), log_one]
  congr 1
  ring

structure Certified (r : HeightRow) : Prop where
  q_min : 5 ≤ r.Q
  t_gt : 1 < r.T
  short : (1 + r.b₀ * (r.T - 1)) ^ 8 <
    r.T ^ 4 * (3 / 4) * (1 - 4 / (r.Q : ℝ)^2)^4
  long : (1 + r.b₁ * (r.T - 1)) ^ 8 <
    r.T ^ 4 * (1 / 12) * (1 - 4 / (r.Q : ℝ)^2)^4

private theorem cert_5 : Certified ⟨5, 17 / 4, 0.25314, 0.11844⟩ := by
  constructor <;> norm_num

private theorem cert_7 : Certified ⟨7, 73 / 20, 0.28912, 0.12906⟩ := by
  constructor <;> norm_num

private theorem cert_11 : Certified ⟨11, 27 / 8, 0.31271, 0.13648⟩ := by
  constructor <;> norm_num

private theorem cert_13 : Certified ⟨13, 13 / 4, 0.31928, 0.13586⟩ := by
  constructor <;> norm_num

private theorem cert_17 : Certified ⟨17, 13 / 4, 0.32312, 0.13877⟩ := by
  constructor <;> norm_num

private theorem cert_23 : Certified ⟨23, 13 / 4, 0.32556, 0.14063⟩ := by
  constructor <;> norm_num

private theorem cert_31 : Certified ⟨31, 13 / 4, 0.32687, 0.14163⟩ := by
  constructor <;> norm_num

private theorem cert_61 : Certified ⟨61, 13 / 4, 0.32807, 0.14254⟩ := by
  constructor <;> norm_num

theorem row_certified (q : ℕ) : Certified (row q) := by
  unfold row
  split_ifs
  · exact cert_61
  · exact cert_31
  · exact cert_23
  · exact cert_17
  · exact cert_13
  · exact cert_11
  · exact cert_7
  · exact cert_5

theorem row_lower {q : ℕ} (hq : 5 ≤ q) : (row q).Q ≤ q := by
  unfold row
  split_ifs <;> dsimp only <;> omega

private theorem sqrt_pow_eight {a : ℝ} (ha : 0 ≤ a) : (√a)^8 = a^4 := by
  rw [show (8 : ℕ) = 2 * 4 by decide, pow_mul, sq_sqrt ha]

private theorem multiplier_lower {m T ρ b : ℝ} {Q : ℕ}
    (hT : 1 < T) (hρ : 0 ≤ ρ) (hQ : 5 ≤ Q) (hm : (Q : ℝ) ≤ m)
    (hb : (1 + b * (T - 1))^8 < T^4 * ρ^8 * (1 - 4 / (Q : ℝ)^2)^4) :
    b < (√T * ρ * √(1 - 4 / m^2) - 1) / (T - 1) := by
  have h5 : (5 : ℝ) ≤ Q := by exact_mod_cast hQ
  have ht : 0 ≤ T := by linarith only [hT]
  have hq : (0 : ℝ) < Q := by linarith only [h5]
  have hr : 0 ≤ 1 - 4 / (Q : ℝ)^2 := by
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    nlinarith only [h5]
  have hd := sub_le_sub_left (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4)
    (by positivity) (pow_le_pow_left₀ hq.le hm 2)) 1
  have h : 1 + b * (T - 1) < √T * ρ * √(1 - 4 / m^2) := by
    apply lt_of_pow_lt_pow_left₀ 8 (by positivity)
    rw [mul_pow, mul_pow, sqrt_pow_eight ht, sqrt_pow_eight (hr.trans hd)]
    exact hb.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hd _) (by positivity))
  rw [lt_div_iff₀ (sub_pos.mpr hT)]
  linarith only [h]

theorem row_rates {q : ℕ} (hq : 5 ≤ q) {m : ℝ} (hm : (q : ℝ) ≤ m) :
    let r := row q
    r.b₀ < (√r.T * shortRho * √(1 - 4 / m^2) - 1) / (r.T - 1) ∧
    r.b₁ < (√r.T * longRho * √(1 - 4 / m^2) - 1) / (r.T - 1) := by
  have hc := row_certified q
  have hQ : ((row q).Q : ℝ) ≤ m :=
    le_trans (by exact_mod_cast row_lower hq : ((row q).Q : ℝ) ≤ q) hm
  constructor
  · apply multiplier_lower hc.t_gt (by linarith only [shortRho_lower]) hc.q_min hQ
    rw [shortRho_pow]
    exact hc.short
  · apply multiplier_lower hc.t_gt (by linarith only [longRho_lower]) hc.q_min hQ
    rw [longRho_pow]
    exact hc.long

theorem contact_fits {q : ℕ} (hq : 5 ≤ q) {m : ℝ} (hm : (q : ℝ) ≤ m) :
    ContactFits (m / 2) (m / 2) (m / 2 - 1) := by
  have h5 : (5 : ℝ) ≤ m := le_trans (by exact_mod_cast hq : (5 : ℝ) ≤ q) hm
  exact ⟨by linarith only [h5], by linarith, le_rfl, le_rfl⟩

private theorem flag_score_eq {m T : ℝ} (hT : 1 < T) (hm : 0 < m) (ρ : ℝ) :
    flagScore T ρ 0 (m / 2) (m / 2 - 1) =
      m * ((√T * ρ * √(1 - 4 / m^2) - 1) / (T - 1)) := by
  have ht : 0 ≤ T := by linarith only [hT]
  have he : T * (m / 2 - 1) * (2 * (m / 2) - (m / 2 - 1)) =
      T * (m / 2)^2 * (1 - 4 / m^2) := by
    field_simp
    ring
  unfold flagScore
  rw [he, sqrt_mul (by positivity), sqrt_mul ht, sqrt_sq (by positivity)]
  ring

/-- Strict inequalities for both raw scores at every admissible m.
The two flag-row valuations vanish at the tame primes. -/
theorem row_score_bounds {q : ℕ} (hq : 5 ≤ q) {m : ℝ} (hm : (q : ℝ) ≤ m) :
    let r := row q
    r.b₀ * m < flagScore r.T shortRho 0 (m / 2) (m / 2 - 1) ∧
    r.b₁ * m < flagScore r.T longRho 0 (m / 2) (m / 2 - 1) := by
  have hc := row_certified q
  have h5 : (5 : ℝ) ≤ m := le_trans (by exact_mod_cast hq : (5 : ℝ) ≤ q) hm
  have hp : 0 < m := by linarith only [h5]
  dsimp only
  rw [flag_score_eq hc.t_gt hp, flag_score_eq hc.t_gt hp, mul_comm _ m, mul_comm _ m]
  exact ⟨mul_lt_mul_of_pos_left (row_rates hq hm).1 hp,
    mul_lt_mul_of_pos_left (row_rates hq hm).2 hp⟩

end
end CyclotomicForms.Section9

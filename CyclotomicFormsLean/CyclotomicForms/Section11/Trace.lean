import CyclotomicForms.Section1.CyclotomicProduct
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# §11. Fourier inversion at the four nontrivial fifth roots

The trace is written as the explicit sum over the four embeddings. The
weight ξ^(-j)-ξ^(-4) is represented by ξ^(5-j)-ξ.
-/
namespace CyclotomicForms.Section11

def evalBeta (a : Fin 4 → ℤ) (z : ℂ) : ℂ := ∑ j, (a j : ℂ) * z ^ j.val

def weight (j : Fin 4) (z : ℂ) : ℂ := z ^ (5 - j.val) - z

variable {ζ : ℂ}

theorem root_trace (h : IsPrimitiveRoot ζ 5) (n : ℕ) :
    ∑ i : Fin 4, (ζ ^ (i.val + 1)) ^ n = if 5 ∣ n then 4 else -1 := by
  have he (i : ℕ) : (ζ ^ (i + 1)) ^ n = (ζ ^ n) ^ (i + 1) := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
  simp_rw [he]
  split
  next hn =>
    rw [(h.pow_eq_one_iff_dvd n).mpr hn]
    simp
  next hn =>
    have hp := h.pow_of_coprime n ((Nat.coprime_comm).mp
      ((Nat.prime_five.coprime_iff_not_dvd).mpr hn))
    have ht := hp.geom_sum_eq_zero (by decide)
    rw [Finset.sum_range_succ', pow_zero] at ht
    rw [Fin.sum_univ_eq_sum_range (fun i => (ζ ^ n) ^ (i + 1))]
    exact eq_neg_of_add_eq_zero_left ht

private lemma basis_trace (h : IsPrimitiveRoot ζ 5) (j k : Fin 4) :
    ∑ i : Fin 4, weight j (ζ ^ (i.val + 1)) * (ζ ^ (i.val + 1)) ^ k.val =
      if k = j then 5 else 0 := by
  unfold weight
  simp_rw [sub_mul, ← pow_add, ← pow_succ']
  rw [Finset.sum_sub_distrib, root_trace h, root_trace h]
  fin_cases j <;> fin_cases k <;> norm_num

theorem coefficient_trace (h : IsPrimitiveRoot ζ 5) (a : Fin 4 → ℤ) (j : Fin 4) :
    (5 : ℂ) * a j =
      ∑ i : Fin 4, weight j (ζ ^ (i.val + 1)) * evalBeta a (ζ ^ (i.val + 1)) := by
  unfold evalBeta
  simp_rw [Finset.mul_sum, mul_left_comm (weight j _) (↑(a _))]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, basis_trace h]
  simp [mul_comm]

private lemma inverse_norm {u v : ℂ} (hu : ‖u‖ = 1) (huv : u * v = 1) :
    ‖1 - u‖ = ‖1 - v‖ := by
  have he : u * (1 - v) = -(1 - u) := by linear_combination -huv
  have he' := congrArg norm he
  rw [norm_mul, hu, one_mul, norm_neg] at he'
  exact he'.symm

private lemma norm_data (h : IsPrimitiveRoot ζ 5) :
    ‖1 - ζ‖ = ‖1 - ζ ^ 4‖ ∧ ‖1 - ζ ^ 2‖ = ‖1 - ζ ^ 3‖ ∧
    ‖1 - ζ‖ ^ 2 + ‖1 - ζ ^ 2‖ ^ 2 = 5 ∧ ‖1 - ζ‖ ^ 2 * ‖1 - ζ ^ 2‖ ^ 2 = 5 := by
  have hz := h.norm'_eq_one (by decide)
  have h₁ := inverse_norm (v := ζ ^ 4) hz (by rw [← pow_succ']; exact h.pow_eq_one)
  have h₂ := inverse_norm (u := ζ ^ 2) (v := ζ ^ 3) (by rw [norm_pow, hz, one_pow])
    (by rw [← pow_add]; exact h.pow_eq_one)
  refine ⟨h₁, h₂, ?_, ?_⟩
  · have hs := congrArg Complex.re (h.geom_sum_eq_zero (by decide))
    norm_num [Finset.sum_range_succ] at hs
    have he (m : ℕ) : ‖1 - ζ ^ m‖ ^ 2 = 2 - 2 * (ζ ^ m).re := by
      rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq (ζ ^ m), norm_pow, hz, one_mul, Complex.conj_re]
      simp
      ring
    have he₁ := he 1
    rw [pow_one] at he₁
    linarith only [he₁, he 2, he 3, he 4, hs, congrArg (· ^ 2) h₁, congrArg (· ^ 2) h₂]
  · have hp := cyclotomic_product_one (by decide : Nat.Prime 5) (by decide) h
    change (∏ i : Fin 4, (1 - ζ ^ (i.val + 1))) = _ at hp
    rw [Fin.prod_univ_four] at hp
    have he := congrArg norm hp
    norm_num only [norm_mul, Nat.cast_ofNat, Complex.norm_ofNat, Fin.val_zero,
      Fin.val_one, Fin.val_ofNat, Nat.zero_add, pow_one] at he
    norm_num at he
    rw [← h₁, ← h₂] at he
    linear_combination he

/-- The four trace weights are two equal pairs of absolute values. -/
theorem trace_weight_bound (h : IsPrimitiveRoot ζ 5) (j : Fin 4) :
    ∑ i : Fin 4, ‖weight j (ζ ^ (i.val + 1))‖ < 37 / 6 := by
  let w := ζ ^ (4 - j.val)
  have hw : IsPrimitiveRoot w 5 := h.pow_of_coprime _ (by fin_cases j <;> decide)
  have he (i : Fin 4) : ‖weight j (ζ ^ (i.val + 1))‖ = ‖1 - w ^ (i.val + 1)‖ := by
    have he' : weight j (ζ ^ (i.val + 1)) = ζ ^ (i.val + 1) * (w ^ (i.val + 1) - 1) := by
      unfold weight
      dsimp [w]
      rw [show 5 - j.val = 4 - j.val + 1 by omega, pow_succ', ← pow_mul,
        Nat.mul_comm (i.val + 1) (4 - j.val), pow_mul, mul_sub, mul_one]
    rw [he', norm_mul, norm_pow, h.norm'_eq_one (by decide), one_pow, one_mul, norm_sub_rev]
  simp_rw [he]
  obtain ⟨h₁, h₂, hs, hp⟩ := norm_data hw
  rw [Fin.sum_univ_four]
  norm_num
  rw [← h₁, ← h₂]
  have hmul : ‖1 - w‖ * ‖1 - w ^ 2‖ < 2.24 := by
    rw [← mul_pow] at hp
    nlinarith only [hp]
  apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : (2 : ℕ) ≠ 0)).mp
  nlinarith only [hmul, hs]

theorem factor_bounds (h : IsPrimitiveRoot ζ 5) :
    1 < ‖1 - ζ‖ ∧ (1.619 : ℝ)⁻¹ ≤ ‖1 + ζ‖ ∧ ‖1 + ζ‖ ≤ 1.619 := by
  obtain ⟨_, _, hs, hp⟩ := norm_data h
  have hsq : (2 * ‖1 - ζ‖ ^ 2 - 5) ^ 2 = 5 := by
    linear_combination 4 * ‖1 - ζ‖ ^ 2 * hs - 4 * hp
  have hlu : -2.2365 < 2 * ‖1 - ζ‖ ^ 2 - 5 ∧ 2 * ‖1 - ζ‖ ^ 2 - 5 < 2.2365 := by
    constructor <;> nlinarith only [hsq]
  have hadd : ‖1 - ζ‖ ^ 2 + ‖1 + ζ‖ ^ 2 = 4 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub, Complex.normSq_add,
      Complex.normSq_one, Complex.normSq_eq_norm_sq ζ, h.norm'_eq_one (by decide)]
    ring
  refine ⟨?_, le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (norm_nonneg _) ?_,
    le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by norm_num) ?_⟩
  · apply (pow_lt_pow_iff_left₀ (by norm_num) (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp
    linarith only [hlu.1]
  · linarith only [hlu.2, hadd]
  · linarith only [hlu.1, hadd]

/-- The coefficient box follows by the triangle inequality, including signs. -/
theorem trace_box (h : IsPrimitiveRoot ζ 5) (a : Fin 4 → ℤ)
    (hb : ∀ i : Fin 4, ‖evalBeta a (ζ ^ (i.val + 1))‖ < 15000) (j : Fin 4) :
    |a j| < 18500 := by
  have hi : ‖(5 : ℂ) * a j‖ ≤ (∑ i : Fin 4, ‖weight j (ζ ^ (i.val + 1))‖) * 15000 := by
    rw [coefficient_trace h, Finset.sum_mul]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb i).le (norm_nonneg _)
  rw [norm_mul, Complex.norm_ofNat, Complex.norm_intCast] at hi
  have hlt : |(a j : ℝ)| < 18500 := by linarith only [hi, trace_weight_bound h j]
  exact_mod_cast hlt

private theorem unit_bound {B : ℝ} (hB : (1.619 : ℝ)⁻¹ ≤ B) (hB' : B ≤ 1.619)
    {k : ℤ} (hl : -3 ≤ k) (hu : k ≤ 3) : B ^ (-k) ≤ 4.25 := by
  have hb : 0 < B := lt_of_lt_of_le (by norm_num) hB
  have hh {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1.619) {j : ℤ} (hj : 0 ≤ j) (hj' : j ≤ 3) :
      u ^ j ≤ 4.25 := by
    calc
      u ^ j ≤ (1.619 : ℝ) ^ j := zpow_le_zpow_left₀ hj hu.le hu'
      _ ≤ (1.619 : ℝ) ^ (3 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hj'
      _ ≤ 4.25 := by norm_num
  rcases le_total 0 k with hk | hk
  · rw [zpow_neg, ← inv_zpow]
    exact hh (inv_pos.mpr hb) ((inv_le_comm₀ hb (by norm_num)).mpr hB) hk hu
  · exact hh hb hB' (by omega) (by omega)

open Real in
private theorem height_bound {X : ℝ} (hx : 0 ≤ X) (h : log X < 64.58) :
    X < 2 * 10 ^ 28 := by
  rcases hx.eq_or_lt with he | hp
  · rw [← he]
    norm_num
  apply (log_lt_log_iff hp (by norm_num)).mp
  rw [show (10 : ℝ) = 2 * 5 by norm_num, log_mul (by norm_num) (by positivity),
    log_pow, log_mul (by norm_num) (by norm_num)]
  norm_num
  linarith only [h, log_two_gt_d9, log_five_gt_d9]

/-- The bound on a single conjugate, valid also for negative unit exponents. -/
theorem beta_bound {x y k : ℤ} {ε : ℕ} {β : ℂ} (h : IsPrimitiveRoot ζ 5)
    (hl : -3 ≤ k) (hu : k ≤ 3) (hx : Real.log (max |(x : ℝ)| |(y : ℝ)|) < 64.58)
    (he : (x : ℂ) + ζ * y = (1 - ζ) ^ ε * (1 + ζ) ^ k * β ^ 7) :
    ‖β‖ < 15000 := by
  let X := max |(x : ℝ)| |(y : ℝ)|
  have hx' : |(x : ℝ)| ≤ X := le_max_left _ _
  have hy' : |(y : ℝ)| ≤ X := le_max_right _ _
  have hX := height_bound ((abs_nonneg _).trans hx') hx
  have hxy : ‖(x : ℂ) + ζ * y‖ < 4 * 10 ^ 28 := by
    apply (norm_add_le _ _).trans_lt
    rw [Complex.norm_intCast, norm_mul, h.norm'_eq_one (by decide), one_mul, Complex.norm_intCast]
    linarith only [hx', hy', hX]
  obtain ⟨h₁, h₂, h₃⟩ := factor_bounds h
  have hp : 0 < ‖1 + ζ‖ := lt_of_lt_of_le (by norm_num) h₂
  have hb : ‖β‖ ^ 7 ≤ ‖(x : ℂ) + ζ * y‖ * ‖1 + ζ‖ ^ (-k) := by
    rw [he, norm_mul, norm_mul, norm_pow, norm_zpow, norm_pow, zpow_neg,
      mul_right_comm _ (‖β‖ ^ 7), mul_assoc (‖1 - ζ‖ ^ ε), mul_inv_cancel₀
        (zpow_ne_zero k hp.ne'), mul_one]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ h₁.le)
  apply (pow_lt_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by decide : (7 : ℕ) ≠ 0)).mp
  have ht := mul_le_mul hxy.le (unit_bound h₂ h₃ hl hu) (by positivity) (by positivity)
  exact hb.trans_lt (ht.trans_lt (by norm_num))

/-- The full coefficient box given the seven-power descent at the four
embeddings. No class-number or unit-generation result is postulated. -/
theorem coefficient_box {x y k : ℤ} {ε : ℕ} {a : Fin 4 → ℤ} (h : IsPrimitiveRoot ζ 5)
    (hl : -3 ≤ k) (hu : k ≤ 3) (hx : Real.log (max |(x : ℝ)| |(y : ℝ)|) < 64.58)
    (he : ∀ i : Fin 4, let w := ζ ^ (i.val + 1)
      (x : ℂ) + w * y = (1 - w) ^ ε * (1 + w) ^ k * evalBeta a w ^ 7) :
    ∀ j : Fin 4, |a j| < 18500 := by
  apply trace_box h
  intro i
  exact beta_bound (h.pow_of_coprime (i.val + 1) (by fin_cases i <;> decide)) hl hu hx (he i)

/-- The five main residue tables specify at most one integer vector in the box. -/
theorem crt_box_unique {a b : Fin 4 → ℤ} (ha : ∀ j, |a j| ≤ 18500)
    (hb : ∀ j, |b j| ≤ 18500)
    (he : ∀ j, a j ≡ b j [ZMOD 7 * 2 * 3 * 17 * 53]) : a = b := by
  funext j
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (Int.modEq_iff_dvd.mp (he j).symm)
  rw [← Nat.cast_lt (α := ℤ), Int.natCast_natAbs, Int.natCast_natAbs]
  exact (abs_sub _ _).trans_lt ((add_le_add (ha j) (hb j)).trans_lt (by norm_num))

end CyclotomicForms.Section11

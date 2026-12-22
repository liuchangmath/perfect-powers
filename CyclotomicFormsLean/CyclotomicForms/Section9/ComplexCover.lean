import CyclotomicForms.Section9.Archimedean

/-!
# §9. Complex embeddings of the fifth-index cover

The conjugate sizes are determined from a primitive fifth root itself.
The two square roots can be chosen independently, with either sign.
-/
namespace CyclotomicForms.Section9

open Real

private lemma conjugate_re {w z : ℂ} (hw : ‖w‖ = 1) (hz : w * z = 1) : z.re = w.re := by
  have he : z = starRingEnd ℂ w := by
    apply mul_left_cancel₀ (show w ≠ 0 by intro h; simp [h] at hw)
    rw [hz, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]
    norm_num
  rw [he, Complex.conj_re]

/-- The two possible real parts and unit lengths, with the ramified
factor bounded at both pairs of embeddings. -/
theorem fifth_root_sizes {w : ℂ} (hw : IsPrimitiveRoot w 5) :
    1 ≤ ‖1 - w‖ ∧ (w ^ 3).re = (w ^ 2).re ∧
      ((2 * w.re = phi - 1 ∧ 2 * (w ^ 2).re = -phi ∧ ‖1 + w‖ = phi) ∨
       (2 * w.re = -phi ∧ 2 * (w ^ 2).re = phi - 1 ∧ ‖1 + w‖ = phi - 1)) := by
  have h1 := hw.norm'_eq_one (by decide)
  have h4 : (w ^ 4).re = w.re := conjugate_re h1 (by rw [← pow_succ']; exact hw.pow_eq_one)
  have h3 : (w ^ 3).re = (w ^ 2).re :=
    conjugate_re (by rw [norm_pow, h1, one_pow]) (by rw [← pow_add]; exact hw.pow_eq_one)
  have ht := congrArg Complex.re (hw.geom_sum_eq_zero (by decide))
  norm_num [Finset.sum_range_succ] at ht
  rw [h4, h3] at ht
  have hnorm : Complex.normSq w = 1 := by rw [Complex.normSq_eq_norm_sq, h1, one_pow]
  have h2 : (w ^ 2).re = 2 * w.re ^ 2 - 1 := by
    rw [pow_two, Complex.mul_re]
    rw [Complex.normSq_apply] at hnorm
    linear_combination -hnorm
  have hphi : phi ^ 2 - phi = 1 := by
    unfold phi
    linear_combination sq_sqrt (by norm_num : (0 : ℝ) ≤ 5) / 4
  have hroots : (2 * w.re - (phi - 1)) * (2 * w.re + phi) = 0 := by
    linear_combination ht - 2 * h2 - hphi
  have hm : ‖1 - w‖ ^ 2 = 2 - 2 * w.re := by
    rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_one, hnorm, one_mul,
      Complex.conj_re]
    ring
  have hp : ‖1 + w‖ ^ 2 = 2 + 2 * w.re := by
    rw [Complex.sq_norm, Complex.normSq_add, Complex.normSq_one, hnorm, one_mul,
      Complex.conj_re]
    ring
  have hφ : 1 ≤ phi := by linarith only [phi_interval.1]
  rcases mul_eq_zero.mp hroots with h | h
  · refine ⟨?_, h3, .inl ⟨by linarith only [h], by linarith only [h, ht], ?_⟩⟩
    · apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (norm_nonneg _)
      linarith only [hm, h, phi_interval.2]
    · apply (sq_eq_sq₀ (norm_nonneg _) (by linarith only [hφ])).mp
      linarith only [hp, h, hphi]
  · refine ⟨?_, h3, .inr ⟨by linarith only [h], by linarith only [h, ht], ?_⟩⟩
    · apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (norm_nonneg _)
      linarith only [hm, h, hφ]
    · apply (sq_eq_sq₀ (norm_nonneg _) (sub_nonneg.mpr hφ)).mp
      linarith only [hp, h, hphi]

private lemma size_linear (X y : ℤ) {w : ℂ} (hw : ‖w‖ = 1) :
    ‖(X : ℂ) + y * w‖ ^ 2 =
      (X : ℝ) ^ 2 + (y : ℝ) ^ 2 + (2 * w.re) * ((X : ℝ) * y) := by
  rw [Complex.sq_norm, Complex.normSq_add, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, norm_mul, hw, mul_one, Complex.norm_intCast,
    Complex.norm_intCast, sq_abs, sq_abs, Complex.mul_re, Complex.intCast_re,
    Complex.intCast_im, Complex.conj_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im]
  ring

private lemma linear_pos {X y : ℤ} {w : ℂ} (hy : |y| < X) (hw : ‖w‖ = 1) :
    0 < ‖(X : ℂ) + y * w‖ := by
  apply norm_pos_iff.mpr
  intro he
  have ht := congrArg norm (eq_neg_of_add_eq_zero_left he)
  rw [Complex.norm_intCast, norm_neg, norm_mul, Complex.norm_intCast, hw, mul_one] at ht
  have hn : |X| = |y| := by exact_mod_cast ht
  exact (hy.trans_le (le_abs_self X)).ne' hn

/-- The product of the two cover coordinates recovers A. -/
theorem fifth_cover_product {X y : ℤ} {ε : ℕ} {w u v : ℂ}
    (hu : u^2 = -(w * (1+w) * ((X:ℂ)+y*w^2) / (1-w)^ε))
    (hv : v^2 = -w * ((X:ℂ)+y*w^3) / (1-w)^ε) :
    (v + u) * (v - u) = w ^ 2 * ((X : ℂ) + y * w) / (1 - w) ^ ε := by
  rw [show (v + u) * (v - u) = v ^ 2 - u ^ 2 by ring, hu, hv]
  simp only [div_eq_mul_inv]
  ring

theorem arch_fifth_strict {X y : ℤ} {ε : ℕ} {w u v : ℂ}
    (hy : |y| < X) (hw : IsPrimitiveRoot w 5)
    (hu : u^2 = -(w * (1+w) * ((X:ℂ)+y*w^2) / (1-w)^ε))
    (hv : v^2 = -w * ((X:ℂ)+y*w^3) / (1-w)^ε) :
    Real.log (‖v+u‖ ^ (2/3:ℝ)+‖v-u‖ ^ (2/3:ℝ)) <
      Real.log 2 + (Real.log (31/10) + Real.log X) / 3 := by
  have h1 := hw.norm'_eq_one (by decide)
  obtain ⟨hd, he, hcases⟩ := fifth_root_sizes hw
  have hw2 : ‖w ^ 2‖ = 1 := by rw [norm_pow, h1, one_pow]
  have hw3 : ‖w ^ 3‖ = 1 := by rw [norm_pow, h1, one_pow]
  have ha := size_linear X y h1
  have hb := size_linear X y hw2
  have hc := size_linear X y hw3
  rw [he, ← hb] at hc
  have hcb := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hc
  let d := ‖1 - w‖ ^ ε
  have hd1 : 1 ≤ d := one_le_pow₀ hd
  have hd0 : 0 < d := zero_lt_one.trans_le hd1
  have hA : ‖v + u‖ * ‖v - u‖ * d = ‖(X : ℂ) + y * w‖ := by
    rw [← norm_mul, fifth_cover_product hu hv, norm_div, norm_mul, hw2, one_mul, norm_pow]
    exact div_mul_cancel₀ _ hd0.ne'
  have hB : ‖u‖ ^ 2 * d = ‖1 + w‖ * ‖(X : ℂ) + y * w ^ 2‖ := by
    rw [← norm_pow, hu, norm_neg, norm_div, norm_mul, norm_mul, h1, one_mul, norm_pow]
    exact div_mul_cancel₀ _ hd0.ne'
  have hC : ‖v‖ ^ 2 * d = ‖(X : ℂ) + y * w ^ 2‖ := by
    rw [← norm_pow, hv, norm_div, norm_mul, norm_neg, h1, one_mul, hcb, norm_pow]
    exact div_mul_cancel₀ _ hd0.ne'
  have hpos : 0 < ‖v + u‖ := by
    by_contra! h
    rw [le_antisymm h (norm_nonneg _), zero_mul, zero_mul] at hA
    exact (linear_pos hy h1).ne hA
  have hsum : ‖v + u‖ ^ 2 + ‖v - u‖ ^ 2 = 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    simp only [Complex.sq_norm, Complex.normSq_add, Complex.normSq_sub]
    ring
  have hy' : |(y : ℝ)| < X := by exact_mod_cast hy
  rcases hcases with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
  · rw [h₁] at ha
    rw [h₂, neg_mul, ← sub_eq_add_neg] at hb
    rw [h₃] at hB
    exact archimedean hy' (norm_nonneg _) (norm_nonneg _) ha hb
      ⟨d, hd1, .inl ⟨hA, hB, hC⟩⟩ hpos (norm_nonneg _) rfl hsum
  · rw [h₂] at hb
    rw [h₁, neg_mul, ← sub_eq_add_neg] at ha
    have hphi : phi - 1 = phi⁻¹ := by
      symm
      apply inv_eq_of_mul_eq_one_right
      unfold phi
      linear_combination sq_sqrt (by norm_num : (0 : ℝ) ≤ 5) / 4
    rw [h₃, hphi, mul_comm (phi⁻¹), ← div_eq_mul_inv] at hB
    exact archimedean hy' (norm_nonneg _) (norm_nonneg _) hb ha
      ⟨d, hd1, .inr ⟨hA, hB, hC⟩⟩ hpos (norm_nonneg _) rfl hsum

theorem arch_fifth {X y : ℤ} {ε : ℕ} {w u v : ℂ}
    (hy : |y| < X) (hw : IsPrimitiveRoot w 5)
    (hu : u^2 = -(w * (1+w) * ((X:ℂ)+y*w^2) / (1-w)^ε))
    (hv : v^2 = -w * ((X:ℂ)+y*w^3) / (1-w)^ε) :
    Real.log (‖v+u‖ ^ (2/3:ℝ)+‖v-u‖ ^ (2/3:ℝ)) ≤
      Real.log 2 + (Real.log (31/10) + Real.log X) / 3 :=
  (arch_fifth_strict hy hw hu hv).le

end CyclotomicForms.Section9

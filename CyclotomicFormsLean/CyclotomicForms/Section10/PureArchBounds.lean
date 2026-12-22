import CyclotomicForms.Section10.NormProduct
import CyclotomicForms.Section9.ComplexCover

/-!
# Two archimedean values in the pure fifth-power case

The factors A and B are squared lengths. Their product gives the
logarithmic average. A rational exponent with denominator 10000
balances the two complementary embeddings to within 0.0001.
-/

namespace CyclotomicForms.Section10.PureArch
open Real

noncomputable section

variable {X y z : ℤ}

def rising (X y : ℤ) := log (B X y) / 4 + log (1 + √phi)
def falling (X y : ℤ) := log (A X y) / 4 + log (1 + √(phi⁻¹))

private theorem phi_pos : 0 < phi := by unfold phi; positivity

private theorem phi_inv : phi⁻¹ = phi - 1 := by
  apply inv_eq_of_mul_eq_one_right
  unfold phi
  linear_combination sq_sqrt (by norm_num : (0 : ℝ) ≤ 5) / 4

private theorem root_sum :
    (1 + √phi) * (1 + √(phi⁻¹)) ≤ 4.0584 := by
  have hm : √phi * √(phi⁻¹) = 1 := by
    rw [← Real.sqrt_mul phi_pos.le, mul_inv_cancel₀ phi_pos.ne', sqrt_one]
  have hs : √(5 : ℝ) ≤ 2.237 := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by norm_num)
    rw [sq_sqrt (by norm_num)]
    norm_num
  have hh : √phi + √(phi⁻¹) ≤ 2.0584 := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by norm_num)
    rw [add_sq, sq_sqrt phi_pos.le, sq_sqrt (inv_nonneg.mpr phi_pos.le), mul_assoc, hm, phi_inv]
    unfold phi
    linarith only [hs]
  linarith only [hm,hh]

private theorem log_fee :
    log (1 + √phi) + log (1 + √(phi⁻¹)) ≤ 2 * log 2 + 0.0146 := by
  have ha : 0 < 1 + √phi := by positivity
  have hb : 0 < 1 + √(phi⁻¹) := by positivity
  have h := log_le_sub_one_of_pos (show 0 < (1 + √phi)*(1 + √(phi⁻¹)) / (2^2)
    from div_pos (mul_pos ha hb) (by norm_num))
  rw [log_div (mul_pos ha hb).ne' (by norm_num), log_mul ha.ne' hb.ne', log_pow] at h
  push_cast at h
  linarith only [root_sum, h]

private theorem logs_add (hs : IsSolution 5 X y z 0 5) :
    rising X y + falling X y ≤ 2 * (5 * log (|z| : ℤ) / 8 + log 2 + 0.0073) := by
  obtain ⟨ha,hb⟩ := AB_pos hs.x_ne_zero y
  have hp : A X y * B X y = (z:ℝ)^5 := by
    rw [AB_product, hs.heq]
    norm_num
  have hl : log (A X y) + log (B X y) = 5 * log (|z| : ℤ) := by
    rw [← log_mul ha.ne' hb.ne', hp, log_pow]
    push_cast
    rw [log_abs]
  unfold rising falling
  linarith only [hl,log_fee]

theorem rounded (hs : IsSolution 5 X y z 0 5) :
    ∃ k : ℤ,
      rising X y + k * log phi / 10000 ≤ 5 * log (|z| : ℤ) / 8 + log 2 + 0.0074 ∧
      falling X y - k * log phi / 10000 ≤ 5 * log (|z| : ℤ) / 8 + log 2 + 0.0074 := by
  have hi : 1.618 ≤ phi ∧ phi ≤ 1.62 := Section9.phi_interval
  have hl : 0 < log phi := log_pos (by linarith only [hi])
  have hu : log phi < 1 := by linarith only [hi,log_le_sub_one_of_pos phi_pos]
  let t := 5000 * (falling X y - rising X y) / log phi
  have h1 : (⌊t⌋ : ℝ) * log phi ≤ 5000 * (falling X y - rising X y) :=
    (le_div_iff₀ hl).mp (Int.floor_le t)
  have h2 : 5000 * (falling X y - rising X y) < ((⌊t⌋ : ℝ) + 1) * log phi :=
    (div_lt_iff₀ hl).mp (Int.lt_floor_add_one t)
  exact ⟨⌊t⌋, by linarith only [h1,logs_add hs], by linarith only [h2,logs_add hs,hu]⟩

private theorem size_linear (X y : ℤ) {w : ℂ} (hw : ‖w‖ = 1) :
    ‖(X : ℂ) + y*w‖^2 =
      (X : ℝ)^2 + (y : ℝ)^2 + (2*w.re) * ((X : ℝ)*y) := by
  rw [Complex.sq_norm, Complex.normSq_add, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, norm_mul, hw, mul_one, Complex.norm_intCast,
    Complex.norm_intCast, sq_abs, sq_abs, Complex.mul_re, Complex.intCast_re,
    Complex.intCast_im, Complex.conj_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im]
  ring

private theorem raw_log {L d u v : ℝ} (hv : 0 ≤ v) (hu : 0 ≤ u)
    (hL : 0 < L) (hd : 0 < d) (hv4 : v^4 = L) (hu2 : u^2 = d * v^2) :
    log (v+u) = log L / 4 + log (1 + √d) := by
  have hv' : 0 < v := lt_of_le_of_ne hv (by
    intro h
    rw [← h] at hv4
    simp at hv4
    exact hL.ne hv4)
  have he : u = √d * v := by
    apply (sq_eq_sq₀ hu (by positivity)).mp
    rw [mul_pow, sq_sqrt hd.le, hu2]
  rw [he, show v + √d*v = v*(1+√d) by ring, log_mul hv'.ne' (by positivity),
    ← hv4, log_pow]
  push_cast
  ring

theorem alternatives {w u v : ℂ} (hx : X ≠ 0) (hw : IsPrimitiveRoot w 5)
    (hu : u^2 = -(w * (1+w) * ((X:ℂ)+y*w^2)))
    (hv : v^2 = -w * ((X:ℂ)+y*w^3)) :
    0 < ‖v‖ + ‖u‖ ∧
      ((log (‖v‖ + ‖u‖) = rising X y ∧ ‖1+w‖ = phi) ∨
       (log (‖v‖ + ‖u‖) = falling X y ∧ ‖1+w‖ = phi⁻¹)) := by
  obtain ⟨ha,hb⟩ := AB_pos hx y
  have h1 := hw.norm'_eq_one (by decide)
  obtain ⟨_,hconj,hcases⟩ := Section9.fifth_root_sizes hw
  have h2 := size_linear X y (show ‖w^2‖ = 1 by rw [norm_pow,h1,one_pow])
  have h3 := size_linear X y (show ‖w^3‖ = 1 by rw [norm_pow,h1,one_pow])
  rw [hconj, ← h2] at h3
  have hc := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h3
  have hV : ‖v‖^2 = ‖(X : ℂ) + y*w^2‖ := by
    rw [← norm_pow, hv, norm_mul, norm_neg, h1, one_mul, hc]
  have hV4 : ‖v‖^4 = (X:ℝ)^2 + (y:ℝ)^2 + (2*(w^2).re) * ((X:ℝ)*y) := by
    rw [show 4 = 2*2 by rfl, pow_mul, hV, h2]
  have hU : ‖u‖^2 = ‖1+w‖ * ‖v‖^2 := by
    rw [← norm_pow, hu, norm_neg, norm_mul, norm_mul, h1, one_mul, hV]
  have hpos (h : 0 < ‖v‖^4) : 0 < ‖v‖ + ‖u‖ := by
    have hv0 : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg _) (by intro h'; rw [← h'] at h; norm_num at h)
    exact add_pos_of_pos_of_nonneg hv0 (norm_nonneg _)
  change (2*w.re = phi - 1 ∧ 2*(w^2).re = -phi ∧ ‖1+w‖ = phi) ∨
    (2*w.re = -phi ∧ 2*(w^2).re = phi-1 ∧ ‖1+w‖ = phi-1) at hcases
  rcases hcases with ⟨_,h,h'⟩ | ⟨_,h,h'⟩
  · rw [h] at hV4
    rw [h'] at hU
    have hL : ‖v‖^4 = B X y := by rw [hV4,B]; ring
    exact ⟨hpos (by rwa [hL]), .inl ⟨raw_log (norm_nonneg _) (norm_nonneg _) hb phi_pos hL hU, h'⟩⟩
  · rw [h] at hV4
    rw [← phi_inv] at h'
    rw [h'] at hU
    have hL : ‖v‖^4 = A X y := by rw [hV4,A]; ring
    exact ⟨hpos (by rwa [hL]), .inr ⟨raw_log (norm_nonneg _) (norm_nonneg _) ha
      (inv_pos.mpr phi_pos) hL hU, h'⟩⟩

end
end CyclotomicForms.Section10.PureArch


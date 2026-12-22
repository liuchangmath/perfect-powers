import CyclotomicForms.Section9.Heights

/-!
# Section 9. Real estimates for the fifth-index algebraic cover

The cosine identities and the list of conjugate sizes are inputs. We derive
the bounds for either sign of y, the factor 31/10, and the logarithmic
estimate for the two square roots in the hexagon cover.
-/

namespace CyclotomicForms.Section9

open Real

noncomputable section

def phi : ℝ := (1 + √5) / 2

theorem phi_interval : 1.618 ≤ phi ∧ phi ≤ 1.62 := by
  have hs : √(5 : ℝ)^2 = 5 := sq_sqrt (by norm_num)
  have hl : (2.236 : ℝ) ≤ √5 :=
    le_of_pow_le_pow_left₀ (n := 2) (by decide) (sqrt_nonneg _) (by rw [hs]; norm_num)
  have hu : √(5 : ℝ) ≤ 2.24 :=
    le_of_pow_le_pow_left₀ (n := 2) (by decide) (by norm_num) (by rw [hs]; norm_num)
  unfold phi
  constructor <;> linarith only [hl, hu]

theorem conjugate_size_bounds {x y u v : ℝ} (hy : |y| < x)
    (hu : u^2 = x^2 + y^2 + (phi - 1) * (x * y))
    (hv : v^2 = x^2 + y^2 - phi * (x * y)) :
    (u ≤ 1.62 * x ∧ v ≤ x) ∨ (u ≤ 1.176 * x ∧ v ≤ 1.903 * x) := by
  have hx := (abs_nonneg y).trans_lt hy
  have hsq := sq_nonneg x
  rcases le_total 0 y with hy0 | hy0
  · left
    have hyx := (le_abs_self y).trans hy.le
    have hh := mul_le_mul_of_nonneg_right hyx hy0
    have hxy := mul_nonneg hx.le hy0
    have hs : x * y ≤ x^2 := by simpa [sq] using mul_le_mul_of_nonneg_left hyx hx.le
    have h1 := mul_le_mul_of_nonneg_right phi_interval.1 hxy
    have h2 := mul_le_mul_of_nonneg_right phi_interval.2 hxy
    constructor
    · apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
      linarith only [hu, h2, hh, hs, hsq]
    · apply le_of_pow_le_pow_left₀ (n := 2) (by decide) hx.le
      linarith only [hv, h1, hh, hxy]
  · right
    have hyx := (neg_le_abs y).trans hy.le
    have hh := mul_le_mul_of_nonneg_right hyx (neg_nonneg.mpr hy0)
    have hxy := mul_nonpos_of_nonneg_of_nonpos hx.le hy0
    have hs := mul_le_mul_of_nonneg_left hyx hx.le
    have h1 := mul_le_mul_of_nonpos_right phi_interval.1 hxy
    have h2 := mul_le_mul_of_nonpos_right phi_interval.2 hxy
    constructor
    · apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
      linarith only [hu, h1, hh, hs, hsq]
    · apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
      linarith only [hv, h2, hh, hs, hsq]

/-- Either conjugate triple of unscaled sizes, divided by a factor ≥ 1. -/
def ConjugateTriple (u v A B C : ℝ) : Prop :=
  ∃ d : ℝ, 1 ≤ d ∧
    ((A * d = u ∧ B * d = phi * v ∧ C * d = v) ∨
     (A * d = v ∧ B * d = u / phi ∧ C * d = u))

theorem conjugate_size {x y u v A B C : ℝ} (hy : |y| < x)
    (hu0 : 0 ≤ u) (hv0 : 0 ≤ v)
    (hu : u^2 = x^2 + y^2 + (phi - 1) * (x * y))
    (hv : v^2 = x^2 + y^2 - phi * (x * y))
    (ht : ConjugateTriple u v A B C) :
    (A + B + C) / 2 < 31 / 10 * x := by
  have hx := (abs_nonneg y).trans_lt hy
  obtain ⟨d, hd, he⟩ := ht
  have hd0 : 0 < d := by linarith only [hd]
  have hφ : 1 ≤ phi := by linarith only [phi_interval.1]
  have hf := mul_le_mul_of_nonneg_right phi_interval.2 hv0
  have hg := div_le_self hu0 hφ
  have hb : (A + B + C) * d < 2 * (31 / 10 * x) := by
    rcases conjugate_size_bounds hy hu hv with ⟨hp, hq⟩ | ⟨hp, hq⟩ <;>
      rcases he with ⟨ha, hB, hc⟩ | ⟨ha, hB, hc⟩ <;>
        linarith only [ha, hB, hc, hf, hg, hp, hq, hx]
  have hh := mul_le_mul_of_nonneg_left hd (show 0 ≤ 2 * (31 / 10 * x) by positivity)
  apply lt_of_mul_lt_mul_right _ hd0.le
  linarith only [hb, hh]

private theorem third_powers {a : ℝ} (ha : 0 ≤ a) :
    (a ^ (1 / 3 : ℝ)) ^ 2 = a ^ (2 / 3 : ℝ) ∧
    (a ^ (1 / 3 : ℝ)) ^ 3 = a := by
  rw [← rpow_mul_natCast ha, ← rpow_mul_natCast ha,
    show (1 / 3 : ℝ) * (↑(2 : ℕ) : ℝ) = 2 / 3 by norm_num,
    show (1 / 3 : ℝ) * (↑(3 : ℕ) : ℝ) = 1 by norm_num, rpow_one]
  exact ⟨rfl, rfl⟩

/-- The two-variable concavity estimate as a polynomial inequality. -/
theorem concavity {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a ^ (2 / 3 : ℝ) + b ^ (2 / 3 : ℝ))^3 ≤ 2 * (a + b)^2 := by
  have aux (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      (u^2 + v^2)^3 ≤ 2 * (u^3 + v^3)^2 := by
    have h := mul_nonneg (sq_nonneg (u - v))
      (show 0 ≤ u^4 + 2*u^3*v + 2*u*v^3 + v^4 by positivity)
    linarith only [h]
  have h := aux (a ^ (1 / 3 : ℝ)) (b ^ (1 / 3 : ℝ))
    (rpow_nonneg ha _) (rpow_nonneg hb _)
  rw [(third_powers ha).1, (third_powers hb).1, (third_powers ha).2,
    (third_powers hb).2] at h
  exact h

theorem log_pair {x a b A B C : ℝ} (hx : 0 < x) (ha : 0 < a) (hb : 0 ≤ b)
    (hab : a * b = A) (hs : a^2 + b^2 = 2 * (B + C))
    (ht : (A + B + C) / 2 < 31 / 10 * x) :
    log (a ^ (2 / 3 : ℝ) + b ^ (2 / 3 : ℝ)) < log 2 + (log (31 / 10) + log x) / 3 := by
  have he : (a + b)^2 = 2 * (A + B + C) := by linarith only [hs, hab]
  have hk := concavity ha.le hb
  rw [he] at hk
  have hu : (a ^ (2 / 3 : ℝ) + b ^ (2 / 3 : ℝ))^3 < 2^3 * (31 / 10 * x) := by
    linarith only [hk, ht]
  have hl := log_lt_log (by positivity) hu
  rw [log_pow, log_mul (by norm_num) (by positivity), log_pow,
    log_mul (by norm_num) hx.ne'] at hl
  push_cast at hl
  linarith only [hl]

theorem archimedean {x y u v A B C a b : ℝ} (hy : |y| < x)
    (hu0 : 0 ≤ u) (hv0 : 0 ≤ v)
    (hu : u^2 = x^2 + y^2 + (phi - 1) * (x * y))
    (hv : v^2 = x^2 + y^2 - phi * (x * y))
    (ht : ConjugateTriple u v A B C) (ha : 0 < a) (hb : 0 ≤ b)
    (hab : a * b = A) (hs : a^2 + b^2 = 2 * (B + C)) :
    log (a ^ (2 / 3 : ℝ) + b ^ (2 / 3 : ℝ)) < log 2 + (log (31 / 10) + log x) / 3 :=
  log_pair ((abs_nonneg _).trans_lt hy) ha hb hab hs (conjugate_size hy hu0 hv0 hu hv ht)

end
end CyclotomicForms.Section9

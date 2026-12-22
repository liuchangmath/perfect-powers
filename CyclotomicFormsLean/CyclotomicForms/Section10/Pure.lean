import CyclotomicForms.Section10.Squares
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# §10. The pure fifth-power norm and projective slope tests

The main CRT modulus and the two auxiliary residues are checked independently
of the enumeration of the local admissible sets.
-/
namespace CyclotomicForms.Section10

variable {x y a b t p : ℤ}

theorem PureNorm.nonzero (h : PureNorm x y a b) (hx : x ≠ 0) (hy : y ≠ 0) : b ≠ 0 := by
  intro hb
  apply mul_ne_zero (mul_ne_zero (by decide : (16 : ℤ) ≠ 0) hx) hy
  rw [← h.identities.2, hb]
  simp [M₁]

theorem PureNorm.five_dvd (h : PureNorm x y a b) (ha : ¬ (5 : ℤ) ∣ a)
    (hy : 25 ∣ y) : 5 ∣ b := by
  apply (Q_coprime_five ha b).symm.dvd_of_dvd_mul_right
  apply Int.dvd_of_mul_dvd_mul_left (by decide : (5 : ℤ) ≠ 0)
  rw [← mul_assoc, show (5 : ℤ) * 5 = 25 by norm_num]
  change 25 ∣ M₁ a b
  rw [h.identities.2]
  exact dvd_mul_of_dvd_right hy _

theorem PureNorm.rational_slope (h : PureNorm x y a b) (hx : x ≠ 0) (hy : y ≠ 0) :
    let t := (x : ℚ) / y
    (M₀ a b : ℚ) / M₁ a b = (2 * (t ^ 2 + 1) - t) / t := by
  intro t
  have hx' : (x : ℚ) ≠ 0 := by exact_mod_cast hx
  have hy' : (y : ℚ) ≠ 0 := by exact_mod_cast hy
  rw [h.identities.1, h.identities.2]
  dsimp [t]
  push_cast
  field_simp

/-- A finite projective slope test, valid modulo any p for which y is invertible. -/
theorem PureNorm.slope_mod (h : PureNorm x y a b) (hy : IsCoprime p y)
    (ht : t * y ≡ x [ZMOD p]) :
    M₀ a b * t ≡ M₁ a b * (2 * (t ^ 2 + 1) - t) [ZMOD p] := by
  apply Int.modEq_iff_dvd.mpr
  apply hy.dvd_of_dvd_mul_right
  rw [h.identities.1, h.identities.2]
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp ht
  refine ⟨-32 * k * y * (x * t - y), ?_⟩
  linear_combination -32 * y * (x * t - y) * hk

theorem PureNorm.slope_infinity (h : PureNorm x y a b) (hy : p ∣ y) : p ∣ M₁ a b := by
  rw [h.identities.2]
  exact dvd_mul_of_dvd_right hy _

theorem coefficient_norm (a b : ℤ) :
    M₀ a b ^ 2 - 5 * M₁ a b ^ 2 = (a ^ 2 - 5 * b ^ 2) ^ 5 := by
  unfold M₀ M₁ Q
  ring

/-- Outside 2 and 5 the two projective coordinates do not vanish together. -/
theorem coefficients_nonzero (hp : Prime p) (h2 : ¬ p ∣ 2) (h5 : ¬ p ∣ 5)
    (hab : ¬ (p ∣ a ∧ p ∣ b)) : ¬ (p ∣ M₀ a b ∧ p ∣ M₁ a b) := by
  rintro ⟨h₀, h₁⟩
  have hd : p ∣ a ^ 2 - 5 * b ^ 2 := by
    apply hp.dvd_of_dvd_pow (n := 5)
    rw [← coefficient_norm]
    exact dvd_sub (h₀.pow (by decide)) (dvd_mul_of_dvd_right (h₁.pow (by decide)) _)
  have hd' : p ∣ 400 * b ^ 5 := by
    rw [show 400 * b ^ 5 = M₁ a b -
      5 * b * (a ^ 2 + 15 * b ^ 2) * (a ^ 2 - 5 * b ^ 2) by unfold M₁ Q; ring]
    exact dvd_sub h₁ (dvd_mul_of_dvd_right hd _)
  have hb : p ∣ b := by
    rcases hp.dvd_or_dvd hd' with h400 | hb
    · rw [show (400 : ℤ) = 2 ^ 4 * 5 ^ 2 by norm_num] at h400
      rcases hp.dvd_or_dvd h400 with h | h
      · exact (h2 (hp.dvd_of_dvd_pow h)).elim
      · exact (h5 (hp.dvd_of_dvd_pow h)).elim
    · exact hp.dvd_of_dvd_pow hb
  apply hab
  refine ⟨hp.dvd_of_dvd_pow (n := 2) ?_, hb⟩
  exact (dvd_sub_left (dvd_mul_of_dvd_right (hb.pow (by decide : (2 : ℕ) ≠ 0)) 5)).mp hd

def mainModulus : ℤ := 3 * 19 * 29 * 59 * 5 * 751 * 79 * 199 * 271 * 251 * 239 *
  109 * 101 * 349 * 37

theorem main_modulus : mainModulus = 13305491145945327898250278455 ∧
    2 * 120000000000000 * 54000000000000 < mainModulus := by decide

theorem reconstruct_pure (hx : |a| ≤ 120000000000000) (hy : |b| ≤ 54000000000000)
    (ha : 0 < a) (hb : b ≠ 0) (hg : Int.gcd a b = 1)
    (ht : 0 ≤ t) (hs : a * t ≡ b [ZMOD mainModulus]) :
    Section9.reconstruct mainModulus t 54000000000000 = (a, b) :=
  Section9.reconstruct_eq main_modulus.2 hx hy hb ha hg ht hs

theorem final_auxiliary_slopes :
    117928089449443 * 110 ≡ 13122536289585 [ZMOD 401] ∧
    74318969392261 * 347 ≡ 24838561591650 [ZMOD 401] ∧
    (110 : ℤ) ∉ [0, 52, 87, 106, 168, 191, 210, 295, 303, 331] ∧
    (347 : ℤ) ∉ [0, 52, 87, 106, 168, 191, 210, 295, 303, 331] := by decide

open Real in
theorem PureNorm.coefficient_box (h : PureNorm x y a b) (hc : Coefficients a b)
    (hX : log (max |(x : ℝ)| |(y : ℝ)|) < 78.43) :
    |a| < 120000000000000 ∧ |b| < 54000000000000 := by
  let X := max |(x : ℝ)| |(y : ℝ)|
  have ha : 0 < (a : ℝ) := by exact_mod_cast hc.pos
  have hx : |(x : ℝ)| ≤ X := le_max_left _ _
  have hy : |(y : ℝ)| ≤ X := le_max_right _ _
  have hxx : (x : ℝ) ^ 2 ≤ X ^ 2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hyy : (y : ℝ) ^ 2 ≤ X ^ 2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hy 2
  have hmin : (a : ℝ) ^ 5 ≤ M₀ a b := by
    unfold M₀
    push_cast
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  rw [h.identities.1] at hmin
  push_cast at hmin
  have hpow : (a : ℝ) ^ 5 ≤ 2 ^ 7 * X ^ 2 := by
    nlinarith only [hmin, hxx, hyy, sq_nonneg ((x : ℝ) + y), sq_nonneg X]
  have hX0 : X ≠ 0 := by
    intro e
    rw [e] at hpow
    nlinarith only [hpow, pow_pos ha 5]
  have hlog := log_le_log (pow_pos ha _) hpow
  rw [log_mul (by norm_num) (pow_ne_zero _ hX0), log_pow, log_pow, log_pow] at hlog
  norm_num at hlog
  have hl : log (a : ℝ) < log 120000000000000 := by
    rw [show (120000000000000 : ℝ) = 2 ^ 15 * 3 * 5 ^ 13 by norm_num,
      log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_pow, log_pow]
    norm_num
    change log X < 78.43 at hX
    linarith only [hX, hlog, log_two_gt_d9, log_three_gt_d9, log_five_gt_d9]
  have hb : a < 120000000000000 := by
    exact_mod_cast (log_lt_log_iff ha (by norm_num)).mp hl
  refine ⟨by rwa [abs_of_pos hc.pos], ?_⟩
  have hh := pow_lt_pow_left₀ hb hc.pos.le (by decide : (2 : ℕ) ≠ 0)
  apply (pow_lt_pow_iff_left₀ (abs_nonneg _) (by norm_num) (by decide : (2 : ℕ) ≠ 0)).mp
  rw [sq_abs]
  linarith only [hc.cone, hh]

/-- The primitive pair sits in the closed reconstruction box and is recovered
from any compatible nonnegative CRT choice s. -/
theorem PureNorm.reduced_box (h : PureNorm x y a b) (hc : Coefficients a b)
    (hx : x ≠ 0) (hy : y ≠ 0)
    (hX : Real.log (max |(x : ℝ)| |(y : ℝ)|) < 78.43) :
    ∃ u v : ℤ, 0 < u ∧ v ≠ 0 ∧ Int.gcd u v = 1 ∧
      a = scale u v * u ∧ b = scale u v * v ∧
      |u| ≤ 120000000000000 ∧ |v| ≤ 54000000000000 ∧
      ∀ s : ℤ, 0 ≤ s → u * s ≡ v [ZMOD mainModulus] →
        Section9.reconstruct mainModulus s 54000000000000 = (u, v) := by
  obtain ⟨hA, hB⟩ := h.coefficient_box hc hX
  obtain ⟨u, v, hu, hg, ha, hb⟩ := hc.reduced
  have hv : v ≠ 0 := by
    intro e
    exact h.nonzero hx hy (by rw [hb, e, mul_zero])
  have hscale : 1 ≤ |scale u v| := by unfold scale; split <;> norm_num
  rw [ha, abs_mul] at hA
  rw [hb, abs_mul] at hB
  have hU := (le_mul_of_one_le_left (abs_nonneg u) hscale).trans hA.le
  have hV := (le_mul_of_one_le_left (abs_nonneg v) hscale).trans hB.le
  exact ⟨u, v, hu, hv, hg, ha, hb, hU, hV, fun _ ht => reconstruct_pure hU hV hu hv hg ht⟩

end CyclotomicForms.Section10

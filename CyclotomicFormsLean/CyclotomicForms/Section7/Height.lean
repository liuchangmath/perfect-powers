import CyclotomicForms.Section7.QuinticSquare

/-!
# Bounds for the abscissa attached to an untwisted quintic square
-/
namespace CyclotomicForms.Fourth

lemma height_of_fraction {a b : ℤ} {u : ℚ} (hb : b ≠ 0) (hu : u = a / (b : ℚ)) :
    (ratHeight u : ℤ) ≤ max |a| |b| := by
  rw [← Rat.divInt_eq_div] at hu
  obtain ⟨c, ha, hd⟩ := Rat.num_den_mk hb hu
  have hc : 1 ≤ |c| := by
    have : c ≠ 0 := by intro h; simp [h] at hd; contradiction
    have hp := abs_pos.mpr this
    omega
  unfold ratHeight
  rw [Nat.cast_max, Int.natCast_natAbs]
  apply max_le_max
  · rw [ha, abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) hc
  · rw [hd, abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
    exact le_mul_of_one_le_left (Int.natCast_nonneg _) hc

variable {x y z : ℤ} {U V : ℚ}

/-- Numerator estimate with the constant used in the paper, for either sign of Z. -/
theorem entry_bound (h : IsSolution 5 x y z 0 2) :
    max |4*z+(x+y)^2+5*(x-y)^2| |2*(x-y)^2| ≤ 34 * (max |x| |y|) ^ 2 := by
  let X := max |x| |y|
  have hx : |x| ≤ X := le_max_left _ _
  have hy : |y| ≤ X := le_max_right _ _
  have hX : 0 ≤ X := (abs_nonneg x).trans hx
  have hx2 : x ^ 2 ≤ X ^ 2 := by simpa using pow_le_pow_left₀ (abs_nonneg x) hx 2
  have hy2 : y ^ 2 ≤ X ^ 2 := by simpa using pow_le_pow_left₀ (abs_nonneg y) hy 2
  have ha : (x + y) ^ 2 ≤ 4 * X ^ 2 := by nlinarith [sq_nonneg (x-y)]
  have hb : (x - y) ^ 2 ≤ 4 * X ^ 2 := by nlinarith [sq_nonneg (x+y)]
  have hz2 : z ^ 2 ≤ 5 * (X ^ 2) ^ 2 := by
    have he := h.heq
    rw [F_five, pow_zero, one_mul] at he
    have hx4 := pow_le_pow_left₀ (sq_nonneg x) hx2 2
    have hy4 := pow_le_pow_left₀ (sq_nonneg y) hy2 2
    have hxy := mul_le_mul hx2 hy2 (sq_nonneg y) (sq_nonneg X)
    nlinarith only [he, hx4, hy4, hxy, sq_nonneg (x^2+x*y), sq_nonneg (y^2+x*y)]
  have hz : 4 * |z| ≤ 10 * X ^ 2 := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [hz2, sq_abs z, sq_nonneg (X^2)]
  change _ ≤ 34 * X ^ 2
  apply max_le
  · apply abs_le.mpr
    constructor <;> nlinarith [le_abs_self z, neg_le_abs z, sq_nonneg (x+y), sq_nonneg (x-y)]
  · rw [abs_of_nonneg (by positivity)]
    nlinarith

lemma abscissa_formula (h : IsSolution 5 x y z 0 2) (hne : |x| ≠ |y|)
    (hr : U / V = ((x : ℚ) - y) / (x + y))
    (hw : (2 * U - 5) * (U / V) ^ 2 - 1 = 4 * z / ((x : ℚ) + y) ^ 2) :
    U = ((4*z+(x+y)^2+5*(x-y)^2 : ℤ) : ℚ) / ((2*(x-y)^2 : ℤ) : ℚ) := by
  have hs : (x : ℚ) + y ≠ 0 := by exact_mod_cast h.add_ne_zero
  have hd : (x : ℚ) - y ≠ 0 := by
    exact_mod_cast sub_ne_zero.mpr (fun e ↦ hne (congrArg abs e))
  rw [hr] at hw
  push_cast
  field_simp at hw ⊢
  linarith

theorem abscissa_height (h : IsSolution 5 x y z 0 2) (hne : |x| ≠ |y|)
    (hr : U / V = ((x : ℚ) - y) / (x + y))
    (hw : (2 * U - 5) * (U / V) ^ 2 - 1 = 4 * z / ((x : ℚ) + y) ^ 2) :
    logRatHeight U ≤ Real.log 34 + 2 * Real.log (max |(x : ℝ)| |(y : ℝ)|) := by
  have hd : x - y ≠ 0 := sub_ne_zero.mpr (fun e ↦ hne (congrArg abs e))
  have hb : (2:ℤ)*(x-y)^2 ≠ 0 := by positivity
  have hH := (height_of_fraction hb (abscissa_formula h hne hr hw)).trans (entry_bound h)
  let X := max |(x : ℝ)| |(y : ℝ)|
  have hX : 0 < X :=
    (abs_pos.mpr (show (x : ℝ) ≠ 0 by exact_mod_cast h.x_ne_zero)).trans_le (le_max_left _ _)
  have hR : (ratHeight U : ℝ) ≤ 34 * X ^ 2 := by
    unfold X
    exact_mod_cast hH
  have hlog := Real.log_le_log (by exact_mod_cast ratHeight_pos U) hR
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Nat.cast_ofNat] at hlog
  exact hlog

private lemma log_at_most_six {t : ℝ} (ht : 0 < t) (hu : t ≤ 64) : Real.log t ≤ 6 := by
  have h := Real.log_le_log ht (show t ≤ 2 ^ 6 by norm_num; exact hu)
  rw [Real.log_pow] at h
  norm_num at h
  linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]

theorem index_le_55 {m : ℕ} {X : ℝ} (hX : Real.log X < 400)
    (hb : 0.258 * (m : ℝ)^2 ≤ 2 * Real.log X + Real.log 34 + Real.log 44 / 3) :
    m ≤ 55 := by
  by_contra! hm
  have h56 : (56 : ℝ) ≤ m := by exact_mod_cast (show 56 ≤ m by omega)
  have h34 := log_at_most_six (t := 34) (by norm_num) (by norm_num)
  have h44 := log_at_most_six (t := 44) (by norm_num) (by norm_num)
  nlinarith [pow_le_pow_left₀ (by norm_num) h56 2]

end CyclotomicForms.Fourth

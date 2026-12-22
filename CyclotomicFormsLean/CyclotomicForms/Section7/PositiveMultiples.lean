import CyclotomicForms.Section7.NonTorsion

/-!
# Arbitrarily large positive indices with U > 5

This replaces the compactness argument for E₀(ℝ) by an explicit rational
estimate. For any positive index n, either 2n or a neighbouring index
gives a multiple of P with x-coordinate greater than five.
-/

namespace CyclotomicForms
open WeierstrassCurve.Affine

namespace Quintic

/-- A nonzero multiple of P is affine and its ordinate cannot vanish. -/
lemma multiple_affine {j : ℕ} (hj : 0 < j) :
    ∃ x y : ℚ, ∃ h : E0.Nonsingular x y, j • E0_P = Point.some x y h ∧ y ≠ 0 := by
  cases he : j • E0_P with
  | zero => exact (E0_P_nontorsion j hj.ne' he).elim
  | some x y h =>
    refine ⟨x, y, h, rfl, ?_⟩
    intro hy
    apply E0_P_nontorsion (2 * j) (by omega)
    rw [mul_smul, he, two_nsmul, Point.add_self_of_Y_eq (by simp [negY, E0, hy])]

lemma multiple_x_ne_five {j : ℕ} (hj : 2 ≤ j) {x y : ℚ} {h : E0.Nonsingular x y}
    (he : j • E0_P = Point.some x y h) : x ≠ 5 := by
  intro hx
  have hpm : Point.some x y h = E0_P ∨ Point.some x y h = -E0_P := Point.X_eq_iff.mp hx
  rw [← he] at hpm
  rcases hpm with ht|ht
  · apply E0_P_nontorsion (j - 1) (by omega)
    apply add_right_cancel (b := E0_P)
    rw [← succ_nsmul, Nat.sub_add_cancel (by omega : 1 ≤ j), ht, zero_add]
  · apply E0_P_nontorsion (j + 1) (by omega)
    rw [succ_nsmul, ht, neg_add_cancel]

lemma double_x_lower {x y : ℚ} (h : E0.Nonsingular x y) (hy : y ≠ 0) :
    7 / 2 ≤ xCoord ((2 : ℕ) • Point.some x y h) := by
  have he := (E0_nonsingular_iff _ _).mp h
  have hd := double_formula h hy
  have hpos : 0 < 4 * x * (x ^ 2 - 5 * x + 5) := by
    rw [show 4 * x * (x ^ 2 - 5 * x + 5) = 4 * y ^ 2 by rw [he]; ring]
    positivity
  apply (mul_le_mul_iff_left₀ hpos).mp
  rw [hd]
  nlinarith only [sq_nonneg (x ^ 2 - 7 * x + 5), sq_nonneg x]

/-- Adding one of ±P uses a chord of slope with square greater than ten. -/
lemma neighbor_x_large {x y t : ℚ} (h : E0.Nonsingular x y)
    (ht : E0.Nonsingular 5 t) (hx : 7 / 2 ≤ x) (hx5 : x < 5) (hyt : 25 ≤ (y - t) ^ 2) :
    5 < xCoord (Point.some x y h + Point.some 5 t ht) := by
  have hsl : 10 < ((y - t) / (x - 5)) ^ 2 := by
    rw [div_pow, lt_div_iff₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr hx5.ne))]
    nlinarith only [hyt, mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hx5.le)]
  rw [Point.add_of_X_ne hx5.ne]
  simp only [xCoord, addX, slope_of_X_ne hx5.ne]
  simp [E0]
  linarith

lemma nearby_multiple {m : ℕ} (hm : 4 ≤ m) (hl : 7 / 2 ≤ xCoord (m • E0_P)) :
    ∃ j : ℕ, m - 1 ≤ j ∧ j ≤ m + 1 ∧ 5 < xCoord (j • E0_P) := by
  obtain ⟨x,y,h,he,_⟩ := multiple_affine (by omega : 0 < m)
  rw [he] at hl
  change 7 / 2 ≤ x at hl
  rcases lt_or_gt_of_ne (multiple_x_ne_five (by omega : 2 ≤ m) he) with hx|hx
  · rcases le_total y 0 with hy|hy
    · refine ⟨m + 1, by omega, le_rfl, ?_⟩
      rw [succ_nsmul, he, E0_P]
      apply neighbor_x_large h E0_P_ns hl hx
      nlinarith [sq_nonneg y]
    · refine ⟨m - 1, le_rfl, by omega, ?_⟩
      have ht : (m - 1) • E0_P = m • E0_P + -E0_P := by
        rw [← sub_eq_add_neg, eq_sub_iff_add_eq, ← succ_nsmul, Nat.sub_add_cancel (by omega)]
      rw [ht, he, E0_P, Point.neg_some]
      apply neighbor_x_large h _ hl hx
      simp [negY, E0]
      nlinarith [sq_nonneg y]
  · exact ⟨m, by omega, by omega, by rw [he]; exact hx⟩

end Quintic

/-- There are multiples at arbitrarily large indices with U > 5. -/
theorem large_positive_multiples (N : ℕ) :
    ∃ m : ℕ, N ≤ m ∧ 2 ≤ m ∧ ∃ U V : ℚ, ∃ hns : E0.Nonsingular U V,
      m • E0_P = Point.some U V hns ∧ 5 < U := by
  obtain ⟨x,y,h,he,hy⟩ := Quintic.multiple_affine (by omega : 0 < N + 2)
  have hd := Quintic.double_x_lower h hy
  rw [← he, ← mul_smul] at hd
  obtain ⟨m, hm, _, hu⟩ := Quintic.nearby_multiple (by omega : 4 ≤ 2 * (N + 2)) hd
  obtain ⟨U,V,hns,heq,_⟩ := Quintic.multiple_affine (by omega : 0 < m)
  rw [heq] at hu
  exact ⟨m, by omega, by omega, U, V, hns, heq, hu⟩

end CyclotomicForms

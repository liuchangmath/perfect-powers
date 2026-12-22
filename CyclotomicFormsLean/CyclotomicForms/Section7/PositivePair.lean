import CyclotomicForms.Section7.Orbit

/-!
# Positive solutions from points on the rank-one curve

The rational formula for the square root is integral since its square is
the original quintic. For U > 5 the ratio has absolute value below 1,
so division by the positive gcd of the two numerators gives a positive pair.
-/

namespace CyclotomicForms
namespace Quintic

/-- A rational square root of an integer has denominator one. -/
lemma integral_of_sq {Z : ℚ} {m : ℤ} (h : Z ^ 2 = m) : (Z.num : ℚ) = Z := by
  have hd : Z.den ^ 2 = 1 := by rw [← Rat.den_pow, h, Rat.den_intCast]
  exact (Rat.den_eq_one_iff Z).mp ((Nat.pow_eq_one.mp hd).resolve_right (by decide))

/-- Section 7.2, the step from a rational ordinate to an integral root. -/
theorem integral_ordinate {U V : ℚ} {x y : ℤ} (h : E0.Nonsingular U V)
    (hV : V ≠ 0) (hD : (x : ℚ) - y = (x + y) * (U / V)) :
    ∃ z : ℤ, (|z| : ℚ) = ((x + y : ℚ) ^ 2 / 4) * |(2 * U - 5) * (U / V) ^ 2 - 1| := by
  let Z : ℚ := ((x + y : ℚ) ^ 2 / 4) * |(2 * U - 5) * (U / V) ^ 2 - 1|
  have hq := ec_to_quartic (A := 10) (B := 5) (U := U) hV (by
    norm_num
    exact (E0_nonsingular_iff _ _).mp h)
  dsimp only at hq
  norm_num at hq
  have hsym : (16 : ℚ) * F 5 x y =
      ((x : ℚ) + y) ^ 4 + 10 * (x + y) ^ 2 * (x - y) ^ 2 + 5 * (x - y) ^ 4 := by
    exact_mod_cast quintic_sym x y
  have hsq : Z ^ 2 = F 5 x y := by
    dsimp only [Z]
    rw [mul_pow, sq_abs, hq.2.1]
    rw [hD] at hsym
    linear_combination -1 / 16 * hsym
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  refine ⟨Z.num, ?_⟩
  rw [integral_of_sq hsq, abs_of_nonneg hZ]

/-- The formula with b > 0 has positive coordinates when |r| < 1. -/
theorem positive_coordinates {r : ℚ} {x y : ℤ} (hr : |r| < 1)
    (hx : x = (r.den + r.num : ℤ) / (Int.gcd (r.den + r.num) (r.den - r.num) : ℤ))
    (hy : y = (r.den - r.num : ℤ) / (Int.gcd (r.den + r.num) (r.den - r.num) : ℤ)) :
    0 < x ∧ 0 < y := by
  have hb : (0 : ℚ) < r.den := by exact_mod_cast r.den_pos
  have hn : |(r.num : ℚ)| < r.den := by
    have he : |(r.num : ℚ) / r.den| < 1 := by rw [r.num_div_den]; exact hr
    rwa [abs_div, abs_of_pos hb, div_lt_iff₀ hb, one_mul] at he
  have ha : |r.num| < (r.den : ℤ) := by exact_mod_cast hn
  let g : ℤ := Int.gcd (r.den + r.num) (r.den - r.num)
  have hg : 0 ≤ g := by unfold g; positivity
  have hgx : g * x = r.den + r.num := by
    rw [hx]; exact Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)
  have hgy : g * y = r.den - r.num := by
    rw [hy]; exact Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)
  have hlim := abs_lt.mp ha
  exact ⟨pos_of_mul_pos_right (hgx.symm ▸ (by omega)) hg,
    pos_of_mul_pos_right (hgy.symm ▸ (by omega)) hg⟩

/-- Factor V² - U² as U(U - 1)(U - 5). -/
theorem ratio_small {U V : ℚ} (h : E0.Nonsingular U V) (hu : 5 < U) :
    V ≠ 0 ∧ |U / V| < 1 := by
  have heq := (E0_nonsingular_iff _ _).mp h
  have hp : 0 < U * (U - 1) * (U - 5) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hlt : |U| < |V| := sq_lt_sq.mp (by linarith)
  have hV := lt_of_le_of_lt (abs_nonneg _) hlt
  exact ⟨abs_pos.mp hV, by rw [abs_div, div_lt_iff₀ hV, one_mul]; exact hlt⟩

end Quintic

/-- Every affine point with U > 5 yields a positive primitive pair in the
parametrization of Theorem 1.1(3). -/
theorem positive_pair_of_point {U V : ℚ} (h : E0.Nonsingular U V) (hu : 5 < U) :
    ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ QuinticSquareOfPoint U V x y z := by
  obtain ⟨hV, hr⟩ := Quintic.ratio_small h hu
  let r := U / V
  let g : ℤ := Int.gcd (r.den + r.num) (r.den - r.num)
  let x : ℤ := (r.den + r.num) / g
  let y : ℤ := (r.den - r.num) / g
  obtain ⟨hx, hy⟩ := Quintic.positive_coordinates (x := x) (y := y) hr rfl rfl
  obtain ⟨_, _, hd⟩ := Quintic.primitive_pair (x := x) (y := y) (r := r) rfl rfl
  obtain ⟨z, hz⟩ := Quintic.integral_ordinate h hV hd
  exact ⟨x, y, z, hx, hy, hV, rfl, rfl, hz⟩

end CyclotomicForms

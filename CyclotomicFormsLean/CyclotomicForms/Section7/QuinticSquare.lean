import CyclotomicForms.Defs

/-!
# Quintic squares and the two quartic models

Section 7, equations (8) and (9). The statements for the twisted square
use the rational point condition on E₁ as an explicit hypothesis.
-/

namespace CyclotomicForms

/-- Equation (8), with integer coefficients. -/
theorem quintic_sym (x y : ℤ) :
    16 * F 5 x y =
      (x + y) ^ 4 + 10 * (x + y) ^ 2 * (x - y) ^ 2 + 5 * (x - y) ^ 4 := by
  rw [F_five]
  ring

namespace Quintic

/-- The forward change of coordinates in (9), including its inverse identities. -/
theorem quartic_to_ec {r w A B : ℚ} (hr : r ≠ 0) (hAB : A ^ 2 - 4 * B ≠ 0)
    (hw : w ^ 2 = 1 + A * r ^ 2 + B * r ^ 4) :
    let U := (w + 1) / (2 * r ^ 2) + A / 4
    let V := U / r
    V ^ 2 = U ^ 3 - A / 2 * U ^ 2 + (A ^ 2 - 4 * B) / 16 * U ∧
      U ≠ 0 ∧ V ≠ 0 ∧ U / V = r ∧ (2 * U - A / 2) * r ^ 2 - 1 = w := by
  intro U V
  have hwr : (2 * U - A / 2) * r ^ 2 - 1 = w := by
    dsimp [U]
    field_simp
    ring
  have hq : 16 * U = r ^ 2 * (16 * U ^ 2 - 8 * A * U + A ^ 2 - 4 * B) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hr)
    rw [← hwr] at hw
    linear_combination -4 * hw
  have hU : U ≠ 0 := by
    intro h
    rw [h] at hq
    exact (mul_ne_zero (pow_ne_zero 2 hr) hAB) (by simpa using hq.symm)
  have hV : V ≠ 0 := div_ne_zero hU hr
  refine ⟨?_, hU, hV, ?_, hwr⟩
  · dsimp [V]
    clear_value U
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hr)]
    linear_combination U / 16 * hq
  · dsimp [V]
    field_simp

/-- The inverse change of coordinates in (9) on the locus V ≠ 0. -/
theorem ec_to_quartic {U V A B : ℚ} (hV : V ≠ 0)
    (he : V ^ 2 = U ^ 3 - A / 2 * U ^ 2 + (A ^ 2 - 4 * B) / 16 * U) :
    let r := U / V
    let w := (2 * U - A / 2) * r ^ 2 - 1
    r ≠ 0 ∧ w ^ 2 = 1 + A * r ^ 2 + B * r ^ 4 ∧
      (w + 1) / (2 * r ^ 2) + A / 4 = U ∧ U / r = V := by
  intro r w
  have hU : U ≠ 0 := by
    intro h
    rw [h] at he
    exact (pow_ne_zero 2 hV) (by simpa using he)
  have hr : r ≠ 0 := div_ne_zero hU hV
  refine ⟨hr, ?_, ?_, ?_⟩
  · dsimp [w, r]
    field_simp
    linear_combination -16 * U ^ 3 * he
  · dsimp [w]
    field_simp
    ring
  · dsimp [r]
    field_simp

end Quintic

/-- The rational form of the identity used in both rows of the table. -/
theorem IsSolution.quintic_sym_rat {x y z : ℤ} {ε : ℕ} (h : IsSolution 5 x y z ε 2) :
    16 * (5 : ℚ) ^ ε * z ^ 2 =
      ((x : ℚ) + y) ^ 4 + 10 * (x + y) ^ 2 * (x - y) ^ 2 + 5 * (x - y) ^ 4 := by
  have hi := quintic_sym x y
  rw [h.heq, ← mul_assoc] at hi
  exact_mod_cast hi

theorem IsSolution.to_E0 {x y z : ℤ} (h : IsSolution 5 x y z 0 2) (hnt : |x| ≠ |y|) :
    ∃ U V : ℚ, E0.Nonsingular U V ∧ U ≠ 0 ∧ V ≠ 0 ∧
      U / V = ((x : ℚ) - y) / (x + y) ∧ (2 * U - 5) * (U / V) ^ 2 - 1 =
        4 * z / ((x : ℚ) + y) ^ 2 := by
  have hS : (x : ℚ) + y ≠ 0 := by exact_mod_cast h.add_ne_zero
  have hD : (x : ℚ) - y ≠ 0 := by
    exact_mod_cast sub_ne_zero.mpr (fun he ↦ hnt (congrArg abs he))
  have hw : (4 * z / ((x : ℚ) + y) ^ 2) ^ 2 =
      1 + 10 * (((x : ℚ) - y) / (x + y)) ^ 2 + 5 * ((x - y) / (x + y)) ^ 4 := by
    field_simp
    linear_combination h.quintic_sym_rat
  obtain ⟨he, hU, hV, hr, hwr⟩ :=
    Quintic.quartic_to_ec (div_ne_zero hD hS) (by norm_num) hw
  refine ⟨_, _, (E0_nonsingular_iff _ _).mpr ?_, hU, hV, hr, ?_⟩
  · norm_num at he ⊢
    exact he
  · rw [hr]
    norm_num at hwr ⊢
    exact hwr

theorem IsSolution.to_E1 {x y z : ℤ} (h : IsSolution 5 x y z 1 2) :
    ∃ U V : ℚ, E1.Nonsingular U V ∧ U ≠ 0 ∧ V ≠ 0 ∧
      U / V = ((x : ℚ) + y) / (5 * (x - y)) ∧ (2 * U - 25) * (U / V) ^ 2 - 1 =
        4 * z / ((x : ℚ) - y) ^ 2 := by
  have hS : (x : ℚ) + y ≠ 0 := by exact_mod_cast h.add_ne_zero
  have hD : (x : ℚ) - y ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    have hxy : x = y := by exact_mod_cast he
    subst y
    have hx := h.hcop
    simp at hx
    have heq := h.heq
    rcases (show x = 1 ∨ x = -1 by omega) with rfl|rfl <;>
      norm_num [F_five] at heq <;> omega
  have hw : (4 * z / ((x : ℚ) - y) ^ 2) ^ 2 =
      1 + 50 * (((x : ℚ) + y) / (5 * (x - y))) ^ 2 + 125 * ((x + y) / (5 * (x - y))) ^ 4 := by
    field_simp
    linear_combination 125 * h.quintic_sym_rat
  obtain ⟨he, hU, hV, hr, hwr⟩ :=
    Quintic.quartic_to_ec (div_ne_zero hS (mul_ne_zero (by norm_num) hD)) (by norm_num) hw
  refine ⟨_, _, (E1_nonsingular_iff _ _).mpr ?_, hU, hV, hr, ?_⟩
  · norm_num at he ⊢
    exact he
  · rw [hr]
    norm_num at hwr ⊢
    exact hwr

/-- Consequence of the rank-zero part of Lemma 7.1. -/
theorem no_twisted_square (hE1 : ∀ P : E1.Point, P = 0 ∨ P = E1_T)
    {x y z : ℤ} (h : IsSolution 5 x y z 1 2) : False := by
  obtain ⟨U, V, he, hU, _⟩ := h.to_E1
  rcases hE1 (WeierstrassCurve.Affine.Point.some U V he) with h0|hT
  · cases h0
  · unfold E1_T at hT
    cases hT
    exact hU rfl


/-- The primitive pair obtained by reducing the numerator and denominator of r. -/
lemma Quintic.primitive_pair {r : ℚ} {x y : ℤ}
    (hx : x = (r.den + r.num : ℤ) / (Int.gcd (r.den + r.num) (r.den - r.num) : ℤ))
    (hy : y = (r.den - r.num : ℤ) / (Int.gcd (r.den + r.num) (r.den - r.num) : ℤ)) :
    Int.gcd x y = 1 ∧ x + y ≠ 0 ∧ (x : ℚ) - y = (x + y) * r := by
  let a := r.num
  let b : ℤ := r.den
  let g : ℕ := Int.gcd (b + a) (b - a)
  have hb : 0 < b := by dsimp [b]; exact_mod_cast r.den_pos
  have hg : 0 < g := by
    apply Int.gcd_pos_iff.mpr
    omega
  have h1 : (g : ℤ) * x = b + a := by
    rw [hx]
    exact Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)
  have h2 : (g : ℤ) * y = b - a := by
    rw [hy]
    exact Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)
  refine ⟨?_, ?_, ?_⟩
  · rw [hx, hy, Int.gcd_ediv (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _)]
    exact Nat.div_self hg
  · intro h
    have ht : (g : ℤ) * (x + y) = 2 * b := by rw [mul_add, h1, h2]; ring
    rw [h, mul_zero] at ht
    omega
  · have hcross : (x - y) * b = (x + y) * a := by
      apply mul_left_cancel₀ (show (g : ℤ) ≠ 0 by omega)
      linear_combination (b - a) * h1 - (b + a) * h2
    have hrat : r = (a : ℚ) / b := by simpa [a, b] using r.num_div_den.symm
    rw [hrat, ← mul_div_assoc, eq_div_iff (by positivity)]
    exact_mod_cast hcross

lemma QuinticSquareOfPoint.basic {U V : ℚ} {x y z : ℤ} (h : QuinticSquareOfPoint U V x y z)
    (hns : E0.Nonsingular U V) :
    Int.gcd x y = 1 ∧ x + y ≠ 0 ∧ F 5 x y = z ^ 2 := by
  obtain ⟨hV, hx, hy, hz⟩ := h
  obtain ⟨hcop, hS, hD⟩ := Quintic.primitive_pair (r := U / V) hx hy
  refine ⟨hcop, hS, ?_⟩
  have hq := Quintic.ec_to_quartic (A := 10) (B := 5) (U := U) hV (by
    norm_num
    exact (E0_nonsingular_iff _ _).mp hns)
  dsimp only at hq
  norm_num at hq
  have hzz := congrArg (fun t : ℚ ↦ t ^ 2) hz
  rw [sq_abs, mul_pow, sq_abs, hq.2.1] at hzz
  have he : (16 : ℚ) * (z : ℚ) ^ 2 =
      ((x : ℚ) + y) ^ 4 + 10 * (x + y) ^ 2 * (x - y) ^ 2 + 5 * (x - y) ^ 4 := by
    rw [hD, hzz]
    ring
  have hei : 16 * z ^ 2 =
      (x + y) ^ 4 + 10 * (x + y) ^ 2 * (x - y) ^ 2 + 5 * (x - y) ^ 4 := by
    exact_mod_cast he
  linarith [quintic_sym x y]

theorem IsExceptionalSquare.basic {x y z : ℤ} (h : IsExceptionalSquare x y z) :
    Int.gcd x y = 1 ∧ x + y ≠ 0 ∧ F 5 x y = z ^ 2 := by
  obtain ⟨m, U, V, hns, a, b, c, _, _, hp, horb⟩ := h
  obtain ⟨hcop, hS, he⟩ := hp.basic hns
  rw [F_five] at he
  rw [F_five]
  rcases horb with ⟨(⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩), rfl|rfl⟩ <;>
    refine ⟨by simpa [Int.gcd_comm] using hcop, by omega, ?_⟩ <;> linear_combination he

theorem IsExceptionalSquare.equation {x y z : ℤ} (h : IsExceptionalSquare x y z) :
    F 5 x y = z ^ 2 := h.basic.2.2

theorem IsExceptionalSquare.isSolution {x y z : ℤ} (h : IsExceptionalSquare x y z)
    (hxy : x * y ≠ 0) : IsSolution 5 x y z 0 2 :=
  ⟨by decide, by decide, h.basic.1, mul_ne_zero hxy h.basic.2.1,
   Or.inl rfl, by decide, by simpa only [pow_zero, one_mul] using h.equation⟩


open WeierstrassCurve.Affine

/-- For the four points with r = ±1, doubling gives ±2P. -/
lemma Quintic.double_of_ratio_sq_one {U V : ℚ} (hns : E0.Nonsingular U V)
    (hV : V ≠ 0) (hr : (U / V) ^ 2 = 1) :
    (2 : ℕ) • Point.some U V hns = (2 : ℕ) • E0_P ∨
    (2 : ℕ) • Point.some U V hns = -((2 : ℕ) • E0_P) := by
  rw [div_pow, div_eq_iff (pow_ne_zero 2 hV), one_mul] at hr
  have he := (E0_nonsingular_iff _ _).mp hns
  have hU : U ≠ 0 := by
    intro h
    exact (pow_ne_zero 2 hV) (hr.symm.trans (by rw [h]; norm_num))
  have hx : (U - 1) * (U - 5) = 0 := by
    apply mul_left_cancel₀ hU
    linear_combination -he - hr
  rcases mul_eq_zero.mp hx with h1|h5
  · have hs : Point.some U V hns = E0_P + E0_T ∨ Point.some U V hns = -(E0_P + E0_T) := by
      rw [E0_P, E0_T, Point.add_of_X_ne (by norm_num : (5 : ℚ) ≠ 0)]
      apply Point.X_eq_iff.mp
      norm_num [slope, addX, E0]
      linarith
    have hT : (2 : ℕ) • E0_T = 0 := by
      rw [two_nsmul, E0_T, Point.add_self_of_Y_eq (by norm_num [E0, negY])]
    rcases hs with hs|hs <;> simp [hs, hT]
  · have hs : Point.some U V hns = E0_P ∨ Point.some U V hns = -E0_P :=
      Point.X_eq_iff.mp (sub_eq_zero.mp h5)
    rcases hs with hs|hs <;> simp [hs]

/-- The only extra arithmetic input needed in the reverse direction is that P is non-torsion. -/
theorem IsExceptionalSquare.isSolution_of_nontorsion {x y z : ℤ}
    (h : IsExceptionalSquare x y z)
    (hnt : ∀ k : ℕ, k ≠ 0 → k • E0_P ≠ 0) : IsSolution 5 x y z 0 2 := by
  apply h.isSolution
  obtain ⟨m, U, V, hns, a, b, c, hm, hmP, hp, horb⟩ := h
  obtain ⟨hV, ha, hb, _⟩ := hp
  obtain ⟨_, hS, hD⟩ := Quintic.primitive_pair (r := U / V) ha hb
  intro hxy
  have hab : a * b = 0 := by
    rcases horb.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simpa [mul_comm] using hxy
  have hr : (U / V) ^ 2 = 1 := by
    have hS' : (a : ℚ) + b ≠ 0 := by exact_mod_cast hS
    have hab' : (a : ℚ) * b = 0 := by exact_mod_cast hab
    apply mul_left_cancel₀ (pow_ne_zero 2 hS')
    rw [← mul_pow, ← hD]
    linear_combination -4 * hab'
  have hdouble := Quintic.double_of_ratio_sq_one hns hV hr
  rw [← hmP, ← mul_smul] at hdouble
  rcases hdouble with hd|hd
  · apply hnt (2 * m - 2) (by omega)
    apply add_right_cancel (b := (2 : ℕ) • E0_P)
    rw [← add_smul, Nat.sub_add_cancel (by omega), hd, zero_add]
  · apply hnt (2 * m + 2) (by omega)
    rw [add_smul, hd, neg_add_cancel]

end CyclotomicForms

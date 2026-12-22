import CyclotomicForms.Section7.DescentTests

/-! # The two negative square classes on the isogenous curve of E₁ -/

namespace CyclotomicForms.Quintic

/-- Clearing the denominator of a rational square root of -x gives
precisely the primitive quartic ruled out modulo 32. -/
theorem dualSign_square {x y : ℚ} (hx : x ≠ 0) (h : y ^ 2 = x * (x ^ 2 + 50 * x + 125))
    (hs : IsSquare (-x)) : False := by
  obtain ⟨t, ht⟩ := (isSquare_iff_exists_sq _).mp hs
  have ht0 : t ≠ 0 := by
    intro he
    simp [he] at ht
    exact hx ht
  have hw : (y / t) ^ 2 = -t ^ 4 + 50 * t ^ 2 - 125 := by
    rw [div_pow, div_eq_iff (by positivity), h, show x = -(t ^ 2) by linarith]
    ring
  let M := t.num
  let e : ℤ := t.den
  have hcop : Int.gcd M e = 1 := by
    unfold M e
    rw [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast]
    exact t.reduced
  have he : 0 < e := by dsimp [e]; exact_mod_cast t.den_pos
  have hq : t = (M : ℚ) / e := by simpa [M, e] using t.num_div_den.symm
  have hsquare : IsSquare (-M ^ 4 + 50 * M ^ 2 * e ^ 2 - 125 * e ^ 4) := by
    rw [← Rat.isSquare_intCast_iff, isSquare_iff_exists_sq]
    refine ⟨y / t * (e : ℚ) ^ 2, ?_⟩
    push_cast
    rw [mul_pow, hw, hq]
    field_simp
  obtain ⟨N, hN⟩ := (isSquare_iff_exists_sq _).mp hsquare
  exact no_negative_class hcop N hN.symm

/-- Inversion by 125 exchanges the negative classes of -1 and -5. -/
theorem dualSign {x y : ℚ} (hx : x ≠ 0) (h : y ^ 2 = x * (x ^ 2 + 50 * x + 125))
    (hs : IsSquare (-x) ∨ IsSquare (-(125 / x))) : False := by
  rcases hs with h₁ | h₂
  · exact dualSign_square hx h h₁
  · apply dualSign_square (y := 125 * y / x ^ 2) (div_ne_zero (by norm_num) hx) _ h₂
    rw [div_pow, mul_pow, h]
    field_simp
    ring

end CyclotomicForms.Quintic

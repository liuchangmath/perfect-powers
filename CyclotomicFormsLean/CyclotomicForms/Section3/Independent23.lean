import CyclotomicForms.Section3.Split23

/-!
# Independent local slopes for the square case at p = 23

The primes may divide different factors of the quartic. Its universal factor of six
and a quadratic estimate give the contradiction without a common choice of slope.
-/

namespace CyclotomicForms.Section3

private theorem six_dvd_quartic (X Y : ℤ) : 6 ∣ X * Y * (X^2 - Y^2) := by
  have h : ∀ a b : ZMod 6, a * b * (a^2 - b^2) = 0 := by decide
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).mp
  push_cast
  exact h _ _

/-- No choice of a vanishing factor at each split prime can cover all twelve primes. -/
theorem slope_failure_23 {X Y : ℤ} (hy : |Y| < X) (hy0 : Y ≠ 0) (hX : X < 2^28) :
    ∃ ℓ ∈ split23, ¬ (ℓ : ℤ) ∣ X * Y * (X^2 - Y^2) := by
  by_contra! hall
  have hx : 0 < X := lt_of_le_of_lt (abs_nonneg Y) hy
  have hd : 0 < X^2 - Y^2 := by
    rw [← sq_abs Y]
    exact sub_pos.mpr (pow_lt_pow_left₀ hy (abs_nonneg Y) (by decide))
  have hn := mul_ne_zero (mul_ne_zero hx.ne' hy0) hd.ne'
  have hc : IsCoprime (6 : ℤ) (∏ ℓ ∈ split23, (ℓ : ℤ)) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    norm_num [split23, Finset.prod_insert]
  have hl := Int.le_of_dvd (abs_pos.mpr hn)
    ((dvd_abs _ _).mpr (hc.mul_dvd (six_dvd_quartic X Y) (split23_dvd hall)))
  have hu : 2 * |X * Y * (X^2 - Y^2)| ≤ X^4 := by
    rw [abs_mul, abs_mul, abs_of_pos hx, abs_of_pos hd, ← sq_abs Y]
    rw [← sq_abs Y] at hd
    linarith only [sq_nonneg (X * |Y| - (X^2 - |Y|^2)), mul_nonneg (sq_nonneg |Y|) hd.le]
  have hp : (2^28 : ℤ)^4 < 12 * ∏ ℓ ∈ split23, (ℓ : ℤ) := by
    norm_num [split23, Finset.prod_insert]
  have ht : X^4 < (2^28 : ℤ)^4 := pow_lt_pow_left₀ hX hx.le (by decide)
  linarith only [hl, hu, hp, ht]

end CyclotomicForms.Section3

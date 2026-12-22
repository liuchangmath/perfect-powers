import CyclotomicForms.Defs

/-!
# Common divisor of the duplication polynomials

This bound for primitive pairs is uniform in the signs and applies
without requiring the pair to represent an elliptic point.
-/

namespace CyclotomicForms.Fourth

/-- Removing at most one factor of 5 leaves a number prime to 5. -/
lemma remove_five {a b : ℤ} (hc : IsCoprime a b) :
    ∃ t : ℤ, t ∣ a ^ 2 - 5 * b ^ 2 ∧ a ^ 2 - 5 * b ^ 2 ∣ 5 * t ∧ IsCoprime t 5 := by
  by_cases ha : 5 ∣ a
  · have hb : IsCoprime 5 b := hc.of_isCoprime_of_dvd_left ha
    obtain ⟨k, rfl⟩ := ha
    refine ⟨5 * k ^ 2 - b ^ 2, ⟨5, by ring⟩, ⟨1, by ring⟩, ?_⟩
    have hb2 : IsCoprime 5 (b ^ 2) := hb.pow_right
    rw [sub_eq_neg_add]
    exact (hb2.neg_right.add_mul_left_right (k ^ 2)).symm
  · have hp : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    have ha2 : IsCoprime 5 (a ^ 2) := (hp.coprime_iff_not_dvd.mpr ha).pow_right
    refine ⟨a ^ 2 - 5 * b ^ 2, dvd_refl _, dvd_mul_left _ _, ?_⟩
    rw [sub_eq_add_neg, ← mul_neg]
    exact (ha2.add_mul_left_right (-(b ^ 2))).symm

/-- Modulo t, the factors a², (a - 2b)(a + 2b) and a² - 5ab + 5b²
reduce to 5b², b² and -5b(a - 2b), respectively. -/
lemma double_coprime {a b t : ℤ} (hc : IsCoprime a b)
    (ht : t ∣ a ^ 2 - 5 * b ^ 2) (hf : IsCoprime t 5) :
    IsCoprime t (a * b * (a ^ 2 - 5 * a * b + 5 * b ^ 2)) := by
  have hb : IsCoprime t b := by
    apply IsCoprime.of_isCoprime_of_dvd_left _ ht
    have ha2 : IsCoprime (a ^ 2) b := hc.pow_left
    rw [show a ^ 2 - 5 * b ^ 2 = a ^ 2 + b * (-5 * b) by ring]
    exact ha2.add_mul_left_left _
  obtain ⟨k, hk⟩ := ht
  have hb2 : IsCoprime t (b ^ 2) := hb.pow_right
  have ha : IsCoprime t a := by
    have h : IsCoprime t (a ^ 2) := by
      rw [show a ^ 2 = 5 * b ^ 2 + t * k by linarith]
      exact (hf.mul_right hb2).add_mul_left_right k
    exact h.of_isCoprime_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0))
  have hd : IsCoprime t (a - 2 * b) := by
    have h : IsCoprime t ((a - 2 * b) * (a + 2 * b)) := by
      rw [show (a - 2 * b) * (a + 2 * b) = b ^ 2 + t * k by linear_combination hk]
      exact hb2.add_mul_left_right k
    exact h.of_mul_right_left
  apply (ha.mul_right hb).mul_right
  rw [show a ^ 2 - 5 * a * b + 5 * b ^ 2 =
      -(5 * b * (a - 2 * b)) + t * k by linear_combination hk]
  exact ((hf.mul_right hb).mul_right hd).neg_right.add_mul_left_right k

/-- The exact gcd bound used in the height estimate of Lemma 7.1. -/
theorem double_gcd {a b : ℤ} (hc : Int.gcd a b = 1) :
    Int.gcd ((a ^ 2 - 5 * b ^ 2) ^ 2) (4 * a * b * (a ^ 2 - 5 * a * b + 5 * b ^ 2)) ∣ 100 := by
  have hc' := Int.isCoprime_iff_gcd_eq_one.mpr hc
  obtain ⟨t, ht, h5, hf⟩ := remove_five hc'
  let q := a * b * (a ^ 2 - 5 * a * b + 5 * b ^ 2)
  have hcop : IsCoprime (t ^ 2) q := (double_coprime hc' ht hf).pow_left
  let d : ℤ := Int.gcd ((a ^ 2 - 5 * b ^ 2) ^ 2) (4 * a * b * (a ^ 2 - 5 * a * b + 5 * b ^ 2))
  have hd₁ : d ∣ (5 * t) ^ 2 := (Int.gcd_dvd_left _ _).trans (pow_dvd_pow_of_dvd h5 2)
  have hd₂ : d ∣ 4 * q := by
    unfold q
    rw [← mul_assoc, ← mul_assoc]
    exact Int.gcd_dvd_right _ _
  obtain ⟨u, v, huv⟩ := hcop
  apply Int.ofNat_dvd.mp
  change d ∣ (100 : ℤ)
  rw [show (100 : ℤ) = (5 * t) ^ 2 * (4 * u) + 4 * q * (25 * v) by linear_combination -100 * huv]
  exact dvd_add (dvd_mul_of_dvd_left hd₁ _) (dvd_mul_of_dvd_left hd₂ _)

end CyclotomicForms.Fourth

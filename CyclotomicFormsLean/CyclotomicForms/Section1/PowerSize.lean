import CyclotomicForms.Section1.Size

/-! The upper estimate for the perfect power, with both signs of z retained. -/
namespace CyclotomicForms
open Real

variable {p q ε : ℕ} {x y z : ℤ}

theorem IsSolution.log_power_upper (h : IsSolution p x y z ε q)
    (hp : 5 ≤ p) (hn : |x| ≠ |y|) :
    (q : ℝ) * log (|z| : ℤ) <
      log p + ((p : ℝ) - 1) * log (max |x| |y| : ℤ) := by
  have hx := lt_of_lt_of_le (abs_pos.mpr h.x_ne_zero) (le_max_left |x| |y|)
  have hr : (0 : ℝ) < (max |x| |y| : ℤ) := by exact_mod_cast hx
  have hz : (0 : ℝ) < (|z| : ℤ) := by exact_mod_cast abs_pos.mpr h.z_ne_zero
  have hp' : (0 : ℝ) < p := by exact_mod_cast h.hp.pos
  have hf : 0 < F p x y := lt_trans (by omega : (0 : ℤ) < p) (h.index_lt_F hp hn)
  have hu := (h.size_bounds hn).2
  rw [← abs_of_pos hf, h.heq, abs_mul, abs_pow, abs_pow,
    abs_of_nonneg (Int.natCast_nonneg p)] at hu
  have hpp : 1 ≤ (p : ℤ)^ε := one_le_pow₀ (by omega)
  have hz' := (le_mul_of_one_le_left (pow_nonneg (abs_nonneg z) q) hpp).trans_lt hu
  have hu' : ((|z| : ℤ) : ℝ)^q < (p : ℝ) * ((max |x| |y| : ℤ) : ℝ)^(p-1) := by
    exact_mod_cast hz'
  have hl := log_lt_log (pow_pos hz _) hu'
  rw [log_pow, log_mul hp'.ne' (by positivity), log_pow, Nat.cast_sub h.hp.one_lt.le,
    Nat.cast_one] at hl
  exact hl

theorem log_lower_at
    {Q : ℕ} {Z : ℤ} {L : ℝ} (hq : Q ≤ q) (hZ : 0 < Z) (hz : Z ≤ |z|)
    (hl : 0 ≤ L) (hL : L ≤ log Z) : (Q : ℝ) * L ≤ (q : ℝ) * log (|z| : ℤ) :=
  mul_le_mul (by exact_mod_cast hq)
    (hL.trans (log_le_log (by exact_mod_cast hZ) (by exact_mod_cast hz))) hl (Nat.cast_nonneg _)

end CyclotomicForms

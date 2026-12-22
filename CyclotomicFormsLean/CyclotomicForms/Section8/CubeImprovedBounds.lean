import CyclotomicForms.Section8.SevenCubeHeight
import Mathlib.Data.Nat.Squarefree

/-!
# Height consequences for the seventh form at exponent three

The weighted bound controls every square divisor of the base. Its least
possible prime divisor is 29, giving a uniform squarefree range.
-/
namespace CyclotomicForms.Section8.CubeSplit

open Real

variable {x y z : ℤ} {ε : ℕ}

/-- The twisted search fits in a box of side radius 6 × 10²⁰. -/
theorem twist_bound (hs : IsSolution 7 x y z 1 3) (hn : |x| ≠ |y|) :
    max |x| |y| ≤ 600000000000000000000 := by
  by_contra! hm
  have hl : (47.8 : ℝ) ≤ log 600000000000000000000 ∧ log 600000000000000000000 ≤ 48 :=
    Section9.log_interval 21 1 20 0 0 0 (by norm_num) (by norm_num) (by norm_num)
  have hx := hl.1.trans (log_le_log (by norm_num)
    (by exact_mod_cast hm.le : (600000000000000000000:ℝ) ≤ (↑(max |x| |y|:ℤ):ℝ)))
  have hu := (SevenCube.height hs hn).1
  rw [Nat.cast_one] at hu
  linarith only [hx,hu]

/-- Beyond the smaller box any solution has squarefree base, including either sign of z. -/
theorem squarefree_of_large (hs : IsSolution 7 x y z ε 3) (hn : |x| ≠ |y|)
    (hh : 185000000000000000 < max |x| |y|) : Squarefree z := by
  rw [Int.squarefree_iff_prime_sq_not_dvd]
  intro p hp hd
  have hm : p % 14 = 1 :=
    hs.prime_factor_modEq_one hp ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hd)
  have hp29 : 29 ≤ p := by
    have h15 : p ≠ 15 := by intro he; rw [he] at hp; exact (by decide : ¬ Nat.Prime 15) hp
    have := hp.two_le
    omega
  have hl : (39.758 : ℝ) ≤ log 185000000000000000 ∧ log 185000000000000000 ≤ 40 :=
    Section9.log_interval 17 24 1 0 0 0 (by norm_num) (by norm_num) (by norm_num)
  have hx := hl.1.trans (log_le_log (by norm_num)
    (by exact_mod_cast hh.le : (185000000000000000:ℝ) ≤ (↑(max |x| |y|:ℤ):ℝ)))
  have hb : (3.366 : ℝ) ≤ log 29 ∧ log 29 ≤ 4 :=
    Section9.log_interval 1 1 1 0 0 0 (by norm_num) (by norm_num) (by norm_num)
  have hp' := hb.1.trans (log_le_log (by norm_num) (by exact_mod_cast hp29 : (29:ℝ) ≤ p))
  have hu := (SevenCube.weighted_height hs hn hd).1
  rw [abs_of_nonneg (Int.natCast_nonneg _), Int.cast_natCast] at hu
  linarith only [hx,hp',hu,Nat.cast_nonneg (α := ℝ) ε]

end CyclotomicForms.Section8.CubeSplit

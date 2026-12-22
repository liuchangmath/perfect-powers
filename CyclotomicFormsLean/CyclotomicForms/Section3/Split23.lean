import CyclotomicForms.Section3.Cutoff

/-!
# The final divisibility contradiction at p = 23

The common slope condition is an explicit hypothesis. The class group,
unit group and slope computations needed to obtain it are separate.
-/

namespace CyclotomicForms.Section3

open Real

def split23 : Finset ℕ := {47, 139, 277, 461, 599, 691, 829, 967, 1013, 1151, 1289, 1381}

theorem split23_primes (ℓ : ℕ) (h : ℓ ∈ split23) :
    ℓ.Prime ∧ 46 ∣ ℓ - 1 := by
  simp only [split23, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num

theorem split23_product : (10 : ℤ)^20 < ∏ ℓ ∈ split23, (ℓ : ℤ) := by
  norm_num [split23, Finset.prod_insert]

theorem split23_dvd {a : ℤ} (h : ∀ ℓ ∈ split23, (ℓ : ℤ) ∣ a) :
    (∏ ℓ ∈ split23, (ℓ : ℤ)) ∣ a := by
  refine Finset.prod_dvd_of_coprime ?_ h
  intro ℓ hℓ r hr hne
  have hc := (Nat.coprime_primes (split23_primes ℓ hℓ).1 (split23_primes r hr).1).mpr hne
  change IsCoprime (ℓ : ℤ) (r : ℤ)
  rw [Int.isCoprime_iff_gcd_eq_one]
  simpa [Int.gcd] using hc.gcd_eq_one

theorem square_23_size {X : ℤ} (hx : 2 ≤ X) (h : SquareBound 23 X) : X^2 < 10^20 := by
  have h10 : log 10 = log 2 + log 5 := by
    rw [← log_mul (by norm_num) (by norm_num)]
    norm_num
  have hx' : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hb : (X : ℝ)^2 < 10^20 := by
    rw [← log_lt_log_iff (by positivity) (by positivity), log_pow, log_pow, h10]
    push_cast
    linarith only [square_23_cutoff h, log_two_gt_d9, log_five_gt_d9]
  exact_mod_cast hb

private theorem not_split23_dvd {a : ℤ} (ha : a ≠ 0) (hb : |a| < 10^20)
    (h : ∀ ℓ ∈ split23, (ℓ : ℤ) ∣ a) : False := by
  have hv := Int.le_of_dvd (abs_pos.mpr ha) ((dvd_abs _ a).mpr (split23_dvd h))
  exact (not_lt_of_ge hv) (hb.trans split23_product)

/-- Each alternative holds simultaneously at all twelve primes.
This proof uses a single alternative. Independent23 treats varying
alternatives with a sharper height cutoff and a different product. -/
def CommonSlope23 (x y : ℤ) : Prop :=
  (∀ ℓ ∈ split23, (ℓ : ℤ) ∣ x * y) ∨
  (∀ ℓ ∈ split23, (ℓ : ℤ) ∣ x - y) ∨
  (∀ ℓ ∈ split23, (ℓ : ℤ) ∣ x + y)

theorem square_23_exclusion {ε : ℕ} {x y z : ℤ}
    (hs : IsSolution 23 x y z ε 2) (hn : |x| ≠ |y|)
    (h : SquareBound 23 (max |x| |y|)) (hc : CommonSlope23 x y) : False := by
  obtain ⟨_, _, _, _, hX, _, _, h2, _⟩ := hs.normalization hn
  rw [hX] at h2
  have hsize := square_23_size h2 h
  have hu : |x| + |y| < 10^20 := by
    have hv := mul_le_mul_of_nonneg_right h2 (le_trans (by decide : (0 : ℤ) ≤ 2) h2)
    rw [← sq] at hv
    have hxy : |x| + |y| ≤ 2 * max |x| |y| := by
      rw [two_mul]
      exact add_le_add (le_max_left ..) (le_max_right ..)
    exact (hxy.trans hv).trans_lt hsize
  rcases hc with hxy | hxy | hxy
  · apply not_split23_dvd (mul_ne_zero hs.x_ne_zero hs.y_ne_zero) _ hxy
    rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_mul (le_max_left |x| |y|) (le_max_right |x| |y|)
      (abs_nonneg y) (le_trans (by decide : (0 : ℤ) ≤ 2) h2)) (by rwa [sq] at hsize)
  · have hne : x - y ≠ 0 := sub_ne_zero.mpr (fun he => hn (congrArg abs he))
    exact not_split23_dvd hne ((abs_sub x y).trans_lt hu) hxy
  · exact not_split23_dvd hs.add_ne_zero ((abs_add_le x y).trans_lt hu) hxy

end CyclotomicForms.Section3

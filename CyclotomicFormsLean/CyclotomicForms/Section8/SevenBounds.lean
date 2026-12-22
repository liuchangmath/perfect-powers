import CyclotomicForms.Section5.Bounds
import CyclotomicForms.Section1.PowerSize
import CyclotomicForms.Section9.Logs

/-! The p = 7 search ranges for the split-prime certificates of §8. -/
namespace CyclotomicForms.Section8
open Real Section5 Section9

variable {x y z : ℤ} {q ε : ℕ}

theorem seven_base (hs : IsSolution 7 x y z ε q) (hn : |x| ≠ |y|) :
    29 ≤ |z| := by
  have h := hs.abs_z_lower_bound (by decide) hn
  have hm := hs.natAbs_modEq_one
  change z.natAbs % 14 = 1 at hm
  rw [← Int.natCast_natAbs] at h ⊢
  norm_num only [Nat.cast_ofNat, Nat.cast_mul, Int.reduceMul, Int.reduceAdd] at h
  by_contra! hsmall
  have he : z.natAbs = 15 := by omega
  have hd : (↑(3 : ℕ) : ℤ) ∣ z := Int.natCast_dvd.mpr (by rw [he]; decide)
  have bad := hs.prime_factor_modEq_one (by decide : Nat.Prime 3) hd
  exact (by decide : ¬ 3 ≡ 1 [MOD 2 * 7]) bad

private theorem height_to_box (h : x ≠ 0) {N : ℕ} {C : ℝ}
    (hx : log (max |(x : ℝ)| |(y : ℝ)|) < C)
    (hc : C ≤ N * (0.6931471803 + 1.6094379123 : ℝ)) :
    max |x| |y| < 10^N := by
  have hx0 := lt_of_lt_of_le (abs_pos.mpr h) (le_max_left |x| |y|)
  have hr : (0 : ℝ) < (max |x| |y| : ℤ) := by exact_mod_cast hx0
  have hr' : log (max |x| |y| : ℤ) < log ((10 : ℝ)^N) := by
    rw [log_pow, log_ten]
    have hx' : log (max |x| |y| : ℤ) < C := by push_cast; exact hx
    exact hx'.trans_le (hc.trans (mul_le_mul_of_nonneg_left
      (add_le_add log_two_gt_d9.le log_five_gt_d9.le) (Nat.cast_nonneg N)))
  exact_mod_cast (log_lt_log_iff hr (by positivity)).mp hr'

/-- This sharper integral cutoff is contained in the manuscript's range q ≤ 113. -/
theorem seven_box (c : ComparisonSeven) (hq : q.Prime) (h5 : 5 ≤ q)
    (hs : IsSolution 7 x y z ε q) (hn : |x| ≠ |y|) :
    (q = 5 ∧ max |x| |y| < 10^50) ∨
    (7 ≤ q ∧ q ≤ 110 ∧ max |x| |y| < 10^27) := by
  by_cases he : q = 5
  · subst q
    exact .inl ⟨rfl, height_to_box hs.x_ne_zero (seven_five c hs hn) (by norm_num)⟩
  have h7 : 7 ≤ q := by
    have h6 : q ≠ 6 := by rintro rfl; exact (by decide : ¬ Nat.Prime 6) hq
    omega
  have hx := seven_large c hq h7 hs hn
  refine .inr ⟨h7, ?_, height_to_box hs.x_ne_zero hx (by norm_num)⟩
  by_contra! h
  have hb : (3.365 : ℝ) ≤ log 29 ∧ log 29 ≤ 4 :=
    log_interval 1 1 1 0 0 0 (by norm_num) (by norm_num) (by norm_num)
  have hlow := log_lower_at (show 111 ≤ q by omega) (by norm_num) (seven_base hs hn)
    (by norm_num : (0 : ℝ) ≤ 3.365) (by simpa only [Int.cast_ofNat] using hb.1)
  have hu := hs.log_power_upper (by decide) hn
  push_cast at hu hlow
  linarith only [hlow, hu, hx, log_seven_upper]

end CyclotomicForms.Section8

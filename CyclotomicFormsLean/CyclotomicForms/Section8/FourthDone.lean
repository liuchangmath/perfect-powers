import CyclotomicForms.Section8.FourthBlocks
import CyclotomicForms.Section8.FourthLocal
import CyclotomicForms.Section8.SevenRational

/-! For the quartic, conjugate pairs impose conditions on the projective
ratio y/(x+2y). The three exceptional directions give x + y = 0, x = 0
or x = y. The other directions are eliminated inside the height box. -/
namespace CyclotomicForms.Section8
open Real Section9 Section5

theorem trivial_seven_four {x y z : ℤ} {ε : ℕ} (hs : IsSolution 7 x y z ε 4) :
    IsTrivialSolution x y z ε 4 := by
  apply hs.trivial_of_abs_eq
  by_contra hn
  have hlog : (17:ℝ) < log 25000000 := by
    rw [show (25000000:ℝ) = 2^6 * 5^8 by norm_num, log_mul (by positivity) (by positivity),
      log_pow, log_pow]
    norm_num
    linarith only [log_two_gt_d9, log_five_gt_d9]
  have hx := (abs_pos.mpr hs.x_ne_zero).trans_le (le_max_left |x| |y|)
  have hm : max |x| |y| < 25000000 := by
    have h := (log_lt_log_iff (by exact_mod_cast hx : (0:ℝ) < (max |x| |y| : ℤ))
      (by positivity)).mp ((seven_rational_fourth hs hn).trans hlog)
    exact_mod_cast h
  have ha : |x+2*y| ≤ 75000000 := by
    refine (abs_add_le x (2*y)).trans ?_
    rw [abs_mul, abs_of_pos (by decide : (0:ℤ) < 2)]
    omega
  have hb : |y| ≤ 25000000 := by omega
  have h₁ : x+2*y ≠ y := by have := hs.add_ne_zero; omega
  have h₂ : x+2*y ≠ 2*y := by have := hs.x_ne_zero; omega
  have h₃ : x+2*y ≠ 3*y := by
    intro h
    exact hn (congrArg abs (by omega : x = y))
  rcases hs.hε with h|h <;> subst ε
  · exact Fourth.eliminate Fourth.zeroClear (by decide +kernel) (by decide +kernel)
      (by decide +kernel) hs.y_ne_zero h₁ h₂ h₃ ha hb (Fourth.pass hs)
  · exact Fourth.eliminate Fourth.oneClear (by decide +kernel) (by decide +kernel)
      (by decide +kernel) hs.y_ne_zero h₁ h₂ h₃ ha hb (Fourth.pass hs)

end CyclotomicForms.Section8

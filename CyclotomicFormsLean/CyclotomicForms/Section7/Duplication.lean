import CyclotomicForms.Section7.HeightLimit
import CyclotomicForms.Section7.DoubleGCD
import CyclotomicForms.Section7.DoubleBounds
import CyclotomicForms.Section7.NonTorsion
import CyclotomicForms.Section7.RankOne

/-!
# Explicit height comparison for E₀

The constants 1600 and 44 are obtained before taking the quadratic height.
The point at infinity and the affine point of order two are treated separately.
-/
namespace CyclotomicForms.Fourth
open WeierstrassCurve.Affine

private lemma cancel_bound {u : ℚ} {n d : ℤ} (hd : d ≠ 0) (hu : u = n / (d : ℚ))
    (hg : Int.gcd n d ∣ 100) : max |n| |d| ≤ 100 * (ratHeight u : ℤ) := by
  rw [← Rat.divInt_eq_div] at hu
  obtain ⟨c,hc,hc'⟩ := Rat.num_den_mk hd hu
  have hl : c.natAbs ∣ Int.gcd n d := by
    rw [Int.gcd_eq_natAbs]
    exact Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr ⟨_,hc⟩) (Int.natAbs_dvd_natAbs.mpr ⟨_,hc'⟩)
  have hc100 : |c| ≤ 100 := by
    have := Nat.le_of_dvd (by decide : 0 < 100) (hl.trans hg)
    rw [← Int.natCast_natAbs]; exact_mod_cast this
  rw [hc, hc', abs_mul, abs_mul, ← mul_max_of_nonneg _ _ (abs_nonneg _)]
  unfold ratHeight
  rw [Nat.cast_max, Int.natCast_natAbs, abs_of_nonneg (Int.natCast_nonneg _)]
  exact mul_le_mul_of_nonneg_right hc100 ((abs_nonneg _).trans (le_max_left ..))

private lemma naive_coords (Q : E0.Point) : (coords Q).1 = Quintic.xCoord Q := by
  cases Q <;> rfl

private lemma finite_duplication {x y : ℚ} (h : E0.Nonsingular x y) (hy : y ≠ 0) :
    let u := (coords ((2:ℕ) • Point.some x y h)).1
    (ratHeight x : ℤ)^4 ≤ 1600 * (ratHeight u : ℤ) ∧
    (ratHeight u : ℤ) ≤ 44 * (ratHeight x : ℤ)^4 := by
  intro u
  have he := (E0_nonsingular_iff _ _).mp h
  have hx : 0 ≤ x := by
    by_contra! hh
    have hl := mul_neg_of_neg_of_pos hh (show 0 < x^2-5*x+5 by nlinarith)
    nlinarith [sq_nonneg y]
  let a := x.num
  let b : ℤ := x.den
  have hb : 0 < b := by unfold b; exact_mod_cast x.den_pos
  have hq : (a:ℚ) = x * b := by simp [a,b]
  have ha : 0 ≤ a := by
    have : (0:ℚ) ≤ a := by rw [hq]; positivity
    exact_mod_cast this
  let n := (a^2-5*b^2)^2
  let d := 4*a*b*(a^2-5*a*b+5*b^2)
  have hdq : (d:ℚ) = 4 * y^2 * (b:ℚ)^4 := by
    dsimp [d]
    push_cast
    rw [hq,he]
    ring
  have hd : d ≠ 0 := by
    have hne : (d:ℚ) ≠ 0 := by rw [hdq]; positivity
    exact_mod_cast hne
  have hu : u = n / (d : ℚ) := by
    rw [eq_div_iff (by exact_mod_cast hd : (d:ℚ) ≠ 0)]
    dsimp only [u,n,d]
    push_cast
    rw [hq,naive_coords]
    linear_combination (b:ℚ)^4 * Quintic.double_formula h hy
  have hg := double_gcd (a := a) (b := b) (Int.isCoprime_iff_gcd_eq_one.mp x.isCoprime_num_den)
  have hl : (max |a| |b|)^4 ≤ 16 * max |n| |d| ∧ max |n| |d| ≤ 44 * (max |a| |b|)^4 :=
    double_bounds ha hb.le
  have hh : (ratHeight x:ℤ) = max |a| |b| := by
    rw [abs_of_pos hb]; simp [ratHeight,a,b]
  rw [hh]
  exact ⟨hl.1.trans (by linarith [cancel_bound hd hu hg]), (height_of_fraction hd hu).trans hl.2⟩

private lemma torsion_abscissa {x y : ℚ} (h : E0.Nonsingular x y) (hy : y = 0) : x = 0 := by
  have he := (E0_nonsingular_iff _ _).mp h
  subst y
  have hh : x * (x^2-5*x+5) = 0 := by linarith
  rcases mul_eq_zero.mp hh with h0|h0
  · exact h0
  have hs : IsSquare (5:ℤ) := by
    rw [← Rat.isSquare_intCast_iff]
    exact ⟨2*x-5, by push_cast; linarith⟩
  exact absurd hs (by decide +kernel)

theorem naive_duplication (Q : E0.Point) :
    4 * naive Q - Real.log 1600 ≤ naive ((2:ℕ) • Q) ∧
    naive ((2:ℕ) • Q) ≤ 4 * naive Q + Real.log 44 := by
  have hz : naive 0 = 0 := by norm_num [naive, logRatHeight, ratHeight, coords]
  have ht : naive E0_T = 0 := by norm_num [naive, logRatHeight, ratHeight, coords, E0_T]
  have hL : 0 ≤ Real.log 1600 := Real.log_nonneg (by norm_num)
  have hU : 0 ≤ Real.log 44 := Real.log_nonneg (by norm_num)
  cases Q with
  | zero =>
    change 4 * naive 0 - _ ≤ naive ((2:ℕ) • (0:E0.Point)) ∧ naive ((2:ℕ) • (0:E0.Point)) ≤ 4 * naive 0 + _
    simp [hz, hL, hU]
  | some x y h =>
    by_cases hy : y = 0
    · have hx := torsion_abscissa h hy
      subst x y
      change 4 * naive E0_T - _ ≤ naive ((2:ℕ) • E0_T) ∧ naive ((2:ℕ) • E0_T) ≤ 4 * naive E0_T + _
      rw [two_nsmul, T_double, ht, hz]
      constructor <;> linarith
    let u := (coords ((2:ℕ) • Point.some x y h)).1
    obtain ⟨hl,hu⟩ := finite_duplication h hy
    have hl' : (ratHeight x : ℝ)^4 ≤ 1600 * (ratHeight u : ℝ) := by exact_mod_cast hl
    have hu' : (ratHeight u : ℝ) ≤ 44 * (ratHeight x : ℝ)^4 := by exact_mod_cast hu
    have hp : 0 < (ratHeight x : ℝ) := by exact_mod_cast ratHeight_pos _
    have hp' : 0 < (ratHeight u : ℝ) := by exact_mod_cast ratHeight_pos _
    have h₁ := Real.log_le_log (by positivity) hl'
    have h₂ := Real.log_le_log hp' hu'
    rw [Real.log_mul (by norm_num) hp'.ne', Real.log_pow] at h₁
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h₂
    norm_num at h₁ h₂
    change 4 * Real.log (ratHeight x) - _ ≤ Real.log (ratHeight u) ∧
      Real.log (ratHeight u) ≤ 4 * Real.log (ratHeight x) + _
    constructor <;> linarith

theorem height_exists : ∃ H : E0.Point → ℝ, HeightComparison H :=
  height_from_duplication naive_duplication

end CyclotomicForms.Fourth

import CyclotomicForms.Section7.Fourth
import CyclotomicForms.Section7.QuinticSquare

/-!
# The elliptic orbit and the rational quartic parameter

The total functions below assign ratio 0 to O and T. Their quartic
identity also holds there, with ordinate -1. This makes the exceptional
cases in the orbit argument explicit.
-/
namespace CyclotomicForms.Fourth
open WeierstrassCurve.Affine

def ratio (Q : E0.Point) : ℚ := (coords Q).1 / (coords Q).2

lemma quartic (Q : E0.Point) :
    ordinate (coords Q) ^ 2 = 1 + 10 * ratio Q ^ 2 + 5 * ratio Q ^ 4 := by
  cases Q with
  | zero => norm_num [coords, ordinate, ratio]
  | some x y h =>
    by_cases hy : y = 0
    · simp [coords, ordinate, ratio, hy]
    have he := (E0_nonsingular_iff x y).mp h
    have t := Quintic.ec_to_quartic (A := 10) (B := 5) hy (U := x) (by
      norm_num
      exact he)
    dsimp only at t
    norm_num at t
    exact t.2.1

lemma ratio_neg (Q : E0.Point) : ratio (-Q) = -ratio Q := by
  cases Q with
  | zero => change ratio (0 : E0.Point) = -ratio 0; norm_num [ratio, coords, Point.zero_def]
  | some x y h =>
    rw [Point.neg_some]
    simp [ratio, coords, negY, E0, div_neg]

theorem coords_add_T {x y : ℚ} (h : E0.Nonsingular x y) (hx : x ≠ 0) :
    coords (Point.some x y h + E0_T) = (5 / x, -5 * y / x ^ 2) := by
  have he := (E0_nonsingular_iff x y).mp h
  rw [add_comm, E0_T, Point.add_of_X_ne (Ne.symm hx)]
  simp only [coords, addY, negAddY, addX, negY, slope_of_X_ne (Ne.symm hx)]
  have hh : (y / x) ^ 2 + 5 - x = 5 / x := by
    field_simp
    linear_combination he
  apply Prod.ext
  · simpa [E0] using hh
  · simp [E0]
    rw [hh]
    ring

lemma ratio_add_T (Q : E0.Point) : ratio (Q + E0_T) = -ratio Q := by
  cases Q with
  | zero =>
    change ratio (0 + E0_T) = -ratio 0
    rw [zero_add]
    change (0 : ℚ) / 0 = -(0 / 0)
    norm_num
  | some x y h =>
    by_cases hx : x = 0
    · subst x
      have he := (E0_nonsingular_iff 0 y).mp h
      have hy : y = 0 := by nlinarith
      subst y
      rw [E0_T, Point.add_self_of_Y_eq (by norm_num [negY, E0])]
      change (0 : ℚ) / 0 = -(0 / 0)
      norm_num
    · unfold ratio
      rw [coords_add_T h hx]
      change 5 / x / (-5 * y / x ^ 2) = -(x / y)
      by_cases hy : y = 0
      · simp [hy]
      field_simp

/-- Orbit under negation and translation by the point of order two. -/
def Related (Q R : E0.Point) : Prop :=
  Q = R ∨ Q = -R ∨ Q = R + E0_T ∨ Q = -R + E0_T

theorem Related.ratio_abs {Q R : E0.Point} (h : Related Q R) : |ratio Q| = |ratio R| := by
  rcases h with rfl | rfl | rfl | rfl <;> simp [ratio_neg, ratio_add_T]

theorem Related.ordinate_abs {Q R : E0.Point} (h : Related Q R) :
    |ordinate (coords Q)| = |ordinate (coords R)| := by
  rw [← sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _), sq_abs, sq_abs]
  rw [quartic, quartic]
  rcases abs_eq_abs.mp h.ratio_abs with h | h <;> rw [h]
  ring

theorem Related.index_ge_two {Q : E0.Point} {m : ℕ} (h : Related Q (m • E0_P))
    (h0 : ratio Q ≠ 0) (h1 : |ratio Q| ≠ 1) : 2 ≤ m := by
  have hr := h.ratio_abs
  by_contra! hm
  interval_cases m
  · rw [zero_nsmul] at hr
    change |ratio Q| = |(0 : ℚ) / 0| at hr
    simp [h0] at hr
  · rw [one_nsmul] at hr
    exact h1 (by simpa [ratio, E0_P, coords] using hr)

/-- Given the finite index bound, the group-law calculation also excludes both
signs and translation by T. -/
theorem Related.obstruction {Q : E0.Point} {m : ℕ} (h : Related Q (m • E0_P))
    (hl : 2 ≤ m) (hh : m ≤ 55) (r : ℚ) : ordinate (coords Q) ≠ r ^ 2 := by
  intro he
  have hw := h.ordinate_abs.symm
  rw [he] at hw
  exact (abs_eq_abs.mp hw).elim (no_signed_square m hl hh r).1 (no_signed_square m hl hh r).2

end CyclotomicForms.Fourth

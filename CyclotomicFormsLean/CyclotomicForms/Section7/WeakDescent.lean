import CyclotomicForms.Section7.RankOne
import CyclotomicForms.Section7.HalveLarge

/-!
# A weak descent on E₀

Modulo the point T of order two, every point lies in either the class
of the origin or the class of P modulo doubles. For square abscissas
on the small real component the translation by P + T preserves the
square class and moves the point to an abscissa greater than 5/2.
-/
namespace CyclotomicForms.Fourth
open WeierstrassCurve.Affine

private def Covered (Q : E0.Point) : Prop :=
  (∃ R : E0.Point, Related Q ((2 : ℕ) • R)) ∨
  (∃ R : E0.Point, Related (Q + E0_P) ((2 : ℕ) • R))

private lemma unflip {Q R : E0.Point} (h : Related (Q + E0_T) R) : Related Q R := by
  simpa only [add_assoc, T_double, add_zero] using h.add_T_left

private lemma Covered.unflip {Q : E0.Point} (h : Covered (Q + E0_T)) : Covered Q := by
  rcases h with ⟨R, h⟩ | ⟨R, h⟩
  · exact Or.inl ⟨R, Fourth.unflip h⟩
  · rw [add_right_comm] at h
    exact Or.inr ⟨R, Fourth.unflip h⟩

private lemma P_add_T :
    ∃ h : E0.Nonsingular 1 (-1), E0_P + E0_T = Point.some 1 (-1) h := by
  refine ⟨(E0_nonsingular_iff _ _).mpr (by norm_num), ?_⟩
  rw [E0_P, E0_T, Point.add_of_X_ne (by norm_num : (5 : ℚ) ≠ 0), Point.some.injEq]
  norm_num [WeierstrassCurve.Affine.slope, addX, addY, negAddY, negY, E0]

private lemma covered_at_one {y : ℚ} (h : E0.Nonsingular 1 y) :
    Covered (Point.some 1 y h) := by
  obtain ⟨_, he⟩ := P_add_T
  have hp : Point.some 1 y h = E0_P + E0_T ∨ Point.some 1 y h = -(E0_P + E0_T) := by
    rw [he]
    exact Point.X_eq_iff.mp rfl
  right
  rcases hp with h₁ | h₂
  · refine ⟨E0_P, Or.inr (Or.inr (Or.inl ?_))⟩
    rw [h₁, two_nsmul, add_right_comm]
  · refine ⟨0, Or.inr (Or.inr (Or.inl ?_))⟩
    rw [h₂, neg_add, T_neg, add_right_comm, neg_add_cancel, nsmul_zero]

private lemma small_shift {x y : ℚ} (h : E0.Nonsingular x y) (hx : 0 < x)
    (ht : x ≤ 5 / 2) (hn : x ≠ 1) (hs : IsSquare x) :
    ∃ u v : ℚ, ∃ h' : E0.Nonsingular u v,
      Point.some x y h + (E0_P + E0_T) = Point.some u v h' ∧
      5 / 2 < u ∧ IsSquare u := by
  have he := (E0_nonsingular_iff _ _).mp h
  have hq : 0 ≤ x ^ 2 - 5 * x + 5 := by
    apply nonneg_of_mul_nonneg_right _ hx
    rw [show x * (x ^ 2 - 5 * x + 5) = y ^ 2 by rw [he]; ring]
    exact sq_nonneg _
  have hsmall : x < 3 / 2 := by
    by_contra! hg
    nlinarith [mul_nonneg (sub_nonneg.mpr hg) (sub_nonneg.mpr ht)]
  obtain ⟨_, hPT⟩ := P_add_T
  rw [hPT, Point.add_of_X_ne hn]
  refine ⟨_, _, _, rfl, ?_, ?_⟩
  · simp only [addX, slope_of_X_ne hn, E0]
    linarith [sq_nonneg ((y - -1) / (x - 1))]
  · obtain ⟨s, hsq⟩ := hs
    have hs0 : s ≠ 0 := by
      intro hs
      rw [hs, zero_mul] at hsq
      exact hx.ne hsq.symm
    rw [isSquare_iff_exists_sq]
    refine ⟨(x + y) / (s * (x - 1)), ?_⟩
    rw [div_pow, mul_pow, sq s, ← hsq, addX, slope_of_X_ne hn]
    simp [E0]
    have hd := sub_ne_zero.mpr hn
    field_simp
    linear_combination (x - 1) * he

private lemma square_descent
    {x y : ℚ} (h : E0.Nonsingular x y) (hx : 0 < x) (hs : IsSquare x) :
    Covered (Point.some x y h) := by
  by_cases hu : 5 / 2 < x
  · obtain ⟨R, hR⟩ := halve_large h hu hs
    exact Or.inl ⟨R, Or.inl hR⟩
  by_cases hn : x = 1
  · subst x
    exact covered_at_one h
  obtain ⟨u, v, h', he, ht, hsq⟩ := small_shift h hx (le_of_not_gt hu) hn hs
  obtain ⟨R, hR⟩ := halve_large h' ht hsq
  right
  rw [← add_assoc] at he
  exact ⟨R, unflip (Or.inl (he.trans hR))⟩

/-- A representative in one of the four cosets O, T, P, P+T modulo doubling. -/
theorem weak_descent (Q : E0.Point) :
    (∃ R : E0.Point, Related Q ((2 : ℕ) • R)) ∨
    (∃ R : E0.Point, Related (Q + E0_P) ((2 : ℕ) • R)) := by
  change Covered Q
  cases Q with
  | zero => exact Or.inl ⟨0, Or.inl (nsmul_zero _).symm⟩
  | some x y h =>
    have he := (E0_nonsingular_iff _ _).mp h
    by_cases hx : x = 0
    · subst x
      have hy : y = 0 := by nlinarith
      subst y
      exact Or.inl ⟨0, Or.inr (Or.inr (Or.inl (by rw [nsmul_zero, zero_add]; rfl)))⟩
    have hp : 0 < x := by
      by_contra! hxn
      have hn := lt_of_le_of_ne hxn hx
      have hc : x ^ 3 < 0 := by
        rw [pow_succ]
        exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hx) hn
      nlinarith only [he, hn, hc, sq_nonneg x, sq_nonneg y]
    rcases Quintic.class5 (c := -5) (y := y) hx (by rw [he]; push_cast; ring) with h₁|h₂|h₃|h₄
    · exact square_descent h hp h₁
    · have hf := coords_add_T h hx
      apply Covered.unflip
      cases hQ : Point.some x y h + E0_T with
      | zero => exact Or.inl ⟨0, Or.inl (nsmul_zero _).symm⟩
      | some u v h' =>
        rw [hQ] at hf
        have hu : u = 5 / x := congrArg Prod.fst hf
        subst u
        exact square_descent h' (by positivity) h₂
    · linarith [h₃.nonneg]
    · linarith [h₄.nonneg, show (0 : ℚ) < 5 / x by positivity]

end CyclotomicForms.Fourth

import CyclotomicForms.Section1.Reductions
import CyclotomicForms.Section1.Exponent

/-!
# Normalization and size estimates (Section 1)

The strict upper bound and the lower bounds are expressed over the integers.
The exclusion of |z| = 1 uses p ≥ 5, keeping the exceptional p = 3 case separate.
-/

namespace CyclotomicForms

open Finset

variable {p n ε : ℕ} {x y z : ℤ}

/-- A non-diagonal solution admits the normalization used in the height arguments.
Only (x,y) is changed, so the sign of z is preserved for every exponent. -/
theorem IsSolution.normalization (h : IsSolution p x y z ε n) (hnt : |x| ≠ |y|) :
    ∃ X Y : ℤ, IsSolution p X Y z ε n ∧ SameOrbit x y z X Y z ∧
      X = max |x| |y| ∧ 0 < |Y| ∧ |Y| < X ∧ 2 ≤ X ∧ 0 < X + Y := by
  obtain ⟨X, Y, hsol, horb, hX, hY⟩ : ∃ X Y : ℤ, IsSolution p X Y z ε n ∧
      SameOrbit x y z X Y z ∧ X = max |x| |y| ∧ |Y| < X := by
    rcases lt_or_gt_of_ne hnt with hlt | hgt
    · rw [max_eq_right hlt.le]
      rcases le_or_gt 0 y with hy | hy
      · rw [abs_of_nonneg hy] at hlt ⊢
        exact ⟨y, x, h.swap, ⟨.inr (.inl ⟨rfl, rfl⟩), .inl rfl⟩, rfl, hlt⟩
      · rw [abs_of_neg hy] at hlt ⊢
        exact ⟨-y, -x, h.swap.neg_neg,
          ⟨.inr (.inr (.inr ⟨(_root_.neg_neg x).symm, (_root_.neg_neg y).symm⟩)), .inl rfl⟩,
          rfl, by rwa [abs_neg]⟩
    · rw [max_eq_left hgt.le]
      rcases le_or_gt 0 x with hx | hx
      · rw [abs_of_nonneg hx] at hgt ⊢
        exact ⟨x, y, h, ⟨.inl ⟨rfl, rfl⟩, .inl rfl⟩, rfl, hgt⟩
      · rw [abs_of_neg hx] at hgt ⊢
        exact ⟨-x, -y, h.neg_neg,
          ⟨.inr (.inr (.inl ⟨(_root_.neg_neg x).symm, (_root_.neg_neg y).symm⟩)), .inl rfl⟩,
          rfl, by rwa [abs_neg]⟩
  have hpos := abs_pos.mpr hsol.y_ne_zero
  exact ⟨X, Y, hsol, horb, hX, hpos, hY, by omega, by linarith [neg_le_abs Y]⟩

/-- Sign y > 0. Multiplication by 2 avoids a truncated division. -/
lemma F_lower_pos (ho : Odd p) (hy : 0 < y) (hlt : y < x) :
    x ^ (p - 1) ≤ 2 * F p x y := by
  have hx := hy.trans hlt
  have hp : 1 ≤ p := by obtain ⟨k, rfl⟩ := ho; omega
  have hpw : x ^ (p - 1) * x = x ^ p := by
    rw [← pow_succ, Nat.sub_add_cancel hp]
  apply le_of_mul_le_mul_left _ (show 0 < x + y by omega)
  calc
    (x + y) * x ^ (p - 1) ≤ (x + x) * x ^ (p - 1) :=
      mul_le_mul_of_nonneg_right (by omega) (pow_nonneg hx.le _)
    _ = 2 * (x ^ (p - 1) * x) := by ring
    _ ≤ 2 * (x ^ p + y ^ p) := by rw [hpw]; linarith [pow_pos hy p]
    _ = _ := by rw [← add_mul_F ho]; ring

/-- Sign y < 0. Retain the term indexed by p-1 in a sum of nonnegative terms. -/
lemma F_lower_neg (hp : 0 < p) (hx : 0 ≤ x) (hy : y < 0) :
    x ^ (p - 1) ≤ F p x y := by
  rw [F_eq_geom_sum]
  have h : ∀ i ∈ range p, 0 ≤ x ^ i * (-y) ^ (p - 1 - i) := by
    intro i _
    exact mul_nonneg (pow_nonneg hx _) (pow_nonneg (neg_nonneg.mpr hy.le) _)
  simpa using single_le_sum h (show p - 1 ∈ range p from mem_range.mpr (by omega))

/-- All terms are bounded above by x^(p-1), with strict inequality at i = 0. -/
lemma F_upper_strict (hp : 1 < p) (hlt : |y| < x) :
    F p x y < (p : ℤ) * x ^ (p - 1) := by
  have hx := (abs_nonneg y).trans hlt.le
  rw [F_eq_geom_sum]
  calc
    _ < ∑ _i ∈ range p, x ^ (p - 1) := by
      apply sum_lt_sum
      · intro i hi
        have hi' : i < p := mem_range.mp hi
        have ht (k : ℕ) : (-y) ^ k ≤ x ^ k := by
          refine (le_abs_self _).trans ?_
          rw [abs_pow, abs_neg]
          exact pow_le_pow_left₀ (abs_nonneg y) hlt.le _
        have hm := mul_le_mul_of_nonneg_left (ht (p - 1 - i)) (pow_nonneg hx i)
        rwa [← pow_add, Nat.add_sub_of_le (by omega : i ≤ p - 1)] at hm
      · refine ⟨0, mem_range.mpr (by omega), ?_⟩
        rw [pow_zero, one_mul, Nat.sub_zero]
        apply lt_of_le_of_lt (le_abs_self _)
        rw [abs_pow, abs_neg]
        exact pow_lt_pow_left₀ hlt (abs_nonneg y) (by omega)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

/-- Both size estimates in the original coordinates, without orientation choices. -/
theorem IsSolution.size_bounds (h : IsSolution p x y z ε n) (hnt : |x| ≠ |y|) :
    (max |x| |y|) ^ (p - 1) ≤ 2 * F p x y ∧
    F p x y < (p : ℤ) * (max |x| |y|) ^ (p - 1) := by
  obtain ⟨X, Y, hsol, _, hX, _, hY, hx, _⟩ := h.normalization hnt
  have hf := h.heq.trans hsol.heq.symm
  rw [← hX, hf]
  refine ⟨?_, F_upper_strict h.hp.one_lt hY⟩
  rcases lt_or_gt_of_ne hsol.y_ne_zero with hy | hy
  · have hx0 : 0 ≤ X := by omega
    linarith [F_lower_neg h.hp.pos hx0 hy, pow_nonneg hx0 (p - 1)]
  · exact F_lower_pos h.hodd hy ((le_abs_self Y).trans_lt hY)

/-- The numerical inequality used to separate the branch |z| = 1. -/
lemma index_lt_two_pow_sub_two (hp : 5 ≤ p) : (p : ℤ) < 2 ^ (p - 2) := by
  induction p, hp using Nat.le_induction with
  | base => norm_num
  | succ p hp ih =>
    rw [show p + 1 - 2 = (p - 2) + 1 by omega, pow_succ, Nat.cast_add, Nat.cast_one]
    omega

/-- A non-diagonal solution for p ≥ 5 has F strictly larger than p. -/
theorem IsSolution.index_lt_F (h : IsSolution p x y z ε n) (hp : 5 ≤ p)
    (hnt : |x| ≠ |y|) : (p : ℤ) < F p x y := by
  obtain ⟨X, _, _, _, hX, _, _, hx, _⟩ := h.normalization hnt
  have hlow := (h.size_bounds hnt).1
  rw [← hX] at hlow
  have hgt : (p : ℤ) < X ^ (p - 2) :=
    (index_lt_two_pow_sub_two hp).trans_le (pow_le_pow_left₀ (by decide) hx _)
  have hpow : X ^ (p - 1) = X ^ (p - 2) * X := by
    rw [← pow_succ, show p - 2 + 1 = p - 1 by omega]
  have hstep := mul_le_mul_of_nonneg_left hx (pow_nonneg (by omega : 0 ≤ X) (p - 2))
  rw [hpow] at hlow
  linarith

/-- This exclusion requires p ≥ 5. It would be false at p = 3. -/
theorem IsSolution.one_lt_abs_z (h : IsSolution p x y z ε n) (hp : 5 ≤ p)
    (hnt : |x| ≠ |y|) : 1 < |z| := by
  have hlt := h.index_lt_F hp hnt
  by_contra! hle
  have he : |z| = 1 := by have := abs_pos.mpr h.z_ne_zero; omega
  have hbound : (p : ℤ) ^ ε ≤ p := by
    rcases h.hε with he | he
    · rw [he, pow_zero]
      omega
    · rw [he, pow_one]
  have hF : |F p x y| = (p : ℤ) ^ ε := by
    rw [h.heq, abs_mul, abs_pow, abs_pow, he, one_pow, mul_one, abs_of_nonneg (Int.natCast_nonneg p)]
  linarith [le_abs_self (F p x y)]

/-- The absolute lower bound in (3) now needs only nontriviality when p ≥ 5. -/
theorem IsSolution.abs_z_lower_bound (h : IsSolution p x y z ε n) (hp : 5 ≤ p)
    (hnt : |x| ≠ |y|) : 2 * (p : ℤ) + 1 ≤ |z| := by
  have hz := h.one_lt_abs_z hp hnt
  rw [← Int.natCast_natAbs] at hz ⊢
  have hn : 1 < z.natAbs := by exact_mod_cast hz
  exact_mod_cast h.natAbs_lower_bound hn

theorem IsSolution.trivial_of_abs_z_one (h : IsSolution p x y z ε n)
    (hp : 5 ≤ p) (hz : |z| = 1) : IsTrivialSolution x y z ε n := by
  apply h.trivial_of_abs_eq
  by_contra hnt
  exact (h.one_lt_abs_z hp hnt).ne hz.symm

end CyclotomicForms

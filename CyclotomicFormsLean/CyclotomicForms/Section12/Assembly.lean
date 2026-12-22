import CyclotomicForms.Section12.Main
import CyclotomicForms.Section2.Applications
import CyclotomicForms.Section3.SquareBounds
import CyclotomicForms.Section3.Split23
import CyclotomicForms.Section8.SevenOnly
import CyclotomicForms.Section8.Seven
import CyclotomicForms.Section3.Eleven
import CyclotomicForms.Section10.Reduction
import CyclotomicForms.Section11.Reduction
import CyclotomicForms.Section9.Range

/-!
# Where the missing inputs enter Theorem 1.1

The input types do not contain a global spectral inequality. Its proof is
imported via Section2.Applications. The local applications, arithmetic
certificates and remaining rational-point computations are separate.
-/
namespace CyclotomicForms
open Section3 Section9

variable {p q ε : ℕ} {x y z : ℤ}

theorem IsSolution.power_filter (hs : IsSolution p x y z ε q)
    (hp : 5 ≤ p) (hy : |y| < x) :
    (2 * (p : ℤ) + 1)^q ≤ F p x y ∧ F p x y < (p : ℤ) * x^(p-1) := by
  have hn := (hy.trans_le (le_abs_self x)).ne'
  have hp' : 0 < F p x y := by have := hs.index_lt_F hp hn; omega
  have hx : max |x| |y| = x := by
    rw [abs_of_pos ((abs_nonneg y).trans_lt hy), max_eq_left hy.le]
  refine ⟨?_, by simpa only [hx] using (hs.size_bounds hn).2⟩
  apply (pow_le_pow_left₀ (by positivity) (hs.abs_z_lower_bound hp hn) q).trans
  rw [← abs_of_pos hp', hs.heq, abs_mul, abs_pow, abs_pow,
    abs_of_nonneg (Int.natCast_nonneg p)]
  exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by omega))

/-- The arithmetic work remaining in the rational covers of §3. -/
structure RationalCases : Prop where
  split23 : ∀ {ε : ℕ} {X y z : ℤ}, IsSolution 23 X y z ε 2 → |y| < X →
    Real.log X < 20 → CommonSlope23 X y

private theorem norm_max (h : |y| < x) : max |x| |y| = x := by
  rw [abs_of_pos ((abs_nonneg y).trans_lt h), max_eq_left h.le]

theorem RationalCases.squares (r : RationalCases) (hp : 23 ≤ p)
    (hs : IsSolution p x y z ε 2) : IsTrivialSolution x y z ε 2 := by
  by_cases hn : |x| = |y|
  · exact hs.trivial_of_abs_eq hn
  obtain ⟨X,Y,h,_,_,_,hy,_,_⟩ := hs.normalization hn
  have hn' := (hy.trans_le (le_abs_self X)).ne'
  exfalso
  by_cases he : p = 23
  · subst p
    have hB := square_23_bound h hy
    have hc := square_23_cutoff hB
    rw [norm_max hy] at hc
    exact square_23_exclusion h hn' hB (r.split23 h hy hc)
  have h29 : 29 ≤ p := by
    have hh := h.hp
    by_contra! hlt
    interval_cases p <;> first | exact absurd hh (by decide) | exact he rfl
  exact hn' (trivial_ge29 h h29).abs_eq

theorem remaining_odds (hp : 11 ≤ p) (hq : q.Prime) (ho : Odd q)
    (hs : IsSolution p x y z ε q) : IsTrivialSolution x y z ε q :=
  trivial_ge11_three hs hp (by have := hq.two_le; have := Nat.odd_iff.mp ho; omega)

structure QuinticCases : Prop where
  cover : ∀ {q ε : ℕ} {X y z : ℤ}, q.Prime → 5 ≤ q →
    IsSolution 5 X y z ε q → |y| < X → QuinticCover q X z
  fifth : Section10.FifthInputs
  seventh : Section11.SeventhInputs
  checks : RemainingReconstructions

theorem QuinticCases.exclude (r : QuinticCases) (hq : q.Prime) (h5 : 5 ≤ q)
    (hs : IsSolution 5 x y z ε q) : IsTrivialSolution x y z ε q := by
  by_cases hn : |x| = |y|
  · exact hs.trivial_of_abs_eq hn
  obtain ⟨X,Y,h,_,hmax,_,hy,_,_⟩ := hs.normalization hn
  have hcomp := (r.cover hq h5 h hy).comparison h5
  rw [hmax] at hcomp
  have hb := log_height hs hn h5 hcomp
  by_cases h23 : 23 ≤ q
  · exact trivial_of_log_cap hs hq h23 hb
  exfalso
  by_cases h11 : 11 ≤ q
  · obtain ⟨_,hl,hu⟩ := power_base_bounds hs hn h11 hb
    exact r.checks.exclude h hy hq h11 (by omega) hl hu
  have he : q = 5 ∨ q = 7 := by
    interval_cases q <;> first | exact absurd hq (by decide) | decide
  rw [← hmax] at hb
  rcases he with rfl|rfl
  · exact r.fifth.exclude h hy (by simpa [logCap] using hb)
  · exact r.seventh.exclude h hy (by simpa [logCap] using hb)

/-- Outstanding tasks at the finer interfaces. This is not an axiom. -/
structure Remaining : Prop where
  ivorra : ∀ p : ℕ, p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 → RationalSquareInput p
  minus19 : Nineteen.MinusPoints
  plus19 : Nineteen.PlusPoints
  rational : RationalCases
  cubic : ∀ {p : ℕ} {x y z : ℤ} {ε : ℕ}, p = 5 ∨ p = 7 →
    IsSolution p x y z ε 3 → IsTrivialSolution x y z ε 3
  fourthComparison : Section5.ComparisonFive
  quintic : QuinticCases

theorem Remaining.toOutstanding (r : Remaining) : Outstanding where
  ivorra := r.ivorra
  minus19 := r.minus19
  plus19 := r.plus19
  largeSquares := r.rational.squares
  cubic := r.cubic
  oddFive := r.quintic.exclude
  oddSeven := fun hq hl h ↦ Section8.seven_odd_prime h hq hl
  largeOdd := remaining_odds
  smallField := Section5.smallField_of_comparison r.fourthComparison

/-- Main implication with the narrower hypotheses. -/
theorem classification_from_local_inputs (r : Remaining) : ClassificationTheorem :=
  classification_of_inputs r.toOutstanding

end CyclotomicForms

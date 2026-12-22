import CyclotomicForms.Section3.OddBounds
import CyclotomicForms.Section3.SquareJets

/-! §3.2. From the equation itself to the square height table. -/
namespace CyclotomicForms.Section3

variable {p ε n : ℕ} {x y z : ℤ}

theorem square_bounds (hs : IsSolution p x y z ε 2) (hp : 29 ≤ p) (hn : |x| ≠ |y|) :
    p < 157 ∧ max |x| |y| < squareCap p := by
  obtain ⟨X,Y,h,_,he,_,hy,_⟩ := hs.normalization hn
  have hnt := (hy.trans_le (le_abs_self X)).ne'
  have hg := square_comparison_local h hy (square_local h (by omega) hy)
  have h' := square_cutoff_of_gains h hnt hp hg
  rw [abs_of_pos ((abs_nonneg Y).trans_lt hy), max_eq_left hy.le, he] at h'
  exact h'

theorem square_23_bound (hs : IsSolution 23 x y z ε 2) (hy : |y| < x) :
    SquareBound 23 (max |x| |y|) :=
  ((square_comparison_local hs hy (square_local hs (by decide) hy)).comparison hs).bound hs

/-- All admissible n, including the case n = p, with no auxiliary inputs. -/
theorem trivial_ge157 (hs : IsSolution p x y z ε n) (hp : 157 ≤ p) :
    IsTrivialSolution x y z ε n := by
  by_cases h2 : n = 2
  · subst n
    apply hs.trivial_of_abs_eq
    by_contra hn
    exact (not_lt.mpr hp) (square_bounds hs (by omega) hn).1
  exact trivial_ge97 hs (by omega) (by have := hs.hn; omega)

end CyclotomicForms.Section3

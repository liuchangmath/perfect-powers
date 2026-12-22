import CyclotomicForms.Section12.AllHigher
import CyclotomicForms.Section1.SquareConverse
import CyclotomicForms.Section6.CubeFiveCurves
import CyclotomicForms.Section6.SevenCyclic

/-! Exact residual cases, followed by a sufficient set of point statements
matching the square inputs and the four cubic curves of Section 6. -/
namespace CyclotomicForms
open Section6

def squarePrimes : Finset ℕ := {7,11,13,17,19}

def SquarePoints : Prop := ∀ p ∈ squarePrimes, RationalSquareInput p

def CubeExclusions : Prop := ∀ {p ε : ℕ} {x y z : ℤ}, p = 5 ∨ p = 7 →
  IsSolution p x y z ε 3 → IsTrivialSolution x y z ε 3

theorem classification_iff_points_and_cubes :
    ClassificationTheorem ↔ SquarePoints ∧ CubeExclusions := by
  rw [classification_iff_seven]
  constructor
  · intro h
    constructor
    · intro p hp
      have hl : p.Prime ∧ Odd p ∧ 7 ≤ p := by
        simp [squarePrimes] at hp
        rcases hp with rfl|rfl|rfl|rfl|rfl <;> decide
      apply (square_iff_rational hl.1 hl.2.1 hl.2.2).mp
      intro x y z ε hs
      apply h _ hs
      simpa [squarePrimes,sevenPairs] using hp
    · intro p ε x y z hp hs
      apply h _ hs
      rcases hp with rfl|rfl <;> decide
  · rintro ⟨sq,cu⟩ p n ε x y z hm hs
    by_cases hn : n = 2
    · subst n
      have hp : p ∈ squarePrimes := by simpa [squarePrimes,sevenPairs] using hm
      have hl : 7 ≤ p := by simp [squarePrimes] at hp; omega
      exact (square_iff_rational hs.hp hs.hodd hl).mpr (sq p hp) hs
    · have h₃ : n = 3 := by simp [sevenPairs] at hm; omega
      subst n
      exact cu (by simpa [sevenPairs] using hm) hs

/-- Only sufficiency is claimed for these four point statements. -/
structure CubicPoints : Prop where
  noRealFifth : FiveSymmetry.RealFifthCurve
  realOne : FiveSymmetry.FermatReality
  realSeven : SevenSymmetry.SevenReality
  fixedFortyNine : SevenSymmetry.Fixed49

theorem CubicPoints.excludes (h : CubicPoints) : CubeExclusions := by
  intro p ε x y z hp hs
  rcases hp with rfl|rfl
  · exact trivial_five_cube_of_curves h.noRealFifth h.realOne hs
  · exact trivial_seven_cube_of_curves h.realSeven h.fixedFortyNine hs

theorem classification_of_curve_inputs (sq : SquarePoints) (cu : CubicPoints) :
    ClassificationTheorem :=
  classification_iff_points_and_cubes.mpr ⟨sq,cu.excludes⟩

theorem classification_from_three_of_points (cu : CubicPoints)
    {p n ε : ℕ} {x y z : ℤ} (hp : p.Prime) (ho : Odd p)
    (he : ε = 0 ∨ ε = 1) (hn : 3 ≤ n) :
    IsSolution p x y z ε n ↔ Classified p x y z ε n := by
  by_cases hm : (p,n) ∈ sevenPairs
  · have h₃ : n = 3 := by simp [sevenPairs] at hm; omega
    subst n
    have h : p = 5 ∨ p = 7 := by simpa [sevenPairs] using hm
    exact ⟨fun hs ↦ .inr (.inl ⟨by omega, cu.excludes h hs⟩),
      fun hc ↦ hc.isSolution hp ho he (by decide)⟩
  exact classification_off_seven hp ho he (by omega) hm

end CyclotomicForms

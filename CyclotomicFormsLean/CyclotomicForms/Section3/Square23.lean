import CyclotomicForms.Section3.RealObstruction23
import CyclotomicForms.Section3.Characters23

/-! The twelve character tables and all unit calculations are internal.
Only the parity of the class number is a hypothesis of the exclusion. -/
namespace CyclotomicForms.Section3
open NumberField

variable {x y z : ℤ} {ε : ℕ}

theorem no_real_factor23_normalized (hs : IsSolution 23 x y z ε 2) (hy : |y| < x) :
    ¬ RealFactor23 x y ε :=
  no_real_factor23 Characters23.slope_dvd hs hy

theorem square23_of_odd_classNumber (hc : Odd (classNumber Field23))
    (hs : IsSolution 23 x y z ε 2) : IsTrivialSolution x y z ε 2 := by
  apply hs.trivial_of_abs_eq
  by_contra hn
  obtain ⟨X,Y,hXY,_,_,_,hy,_⟩ := hs.normalization hn
  exact no_real_factor23_normalized hXY hy (real_factor_of_odd_classNumber hXY hc)

/-- A nontrivial solution forces a class group of even order. -/
theorem classNumber_even_of_square23 (hs : IsSolution 23 x y z ε 2) (hn : |x| ≠ |y|) :
    Even (classNumber Field23) := by
  rcases Nat.even_or_odd (classNumber Field23) with h|h
  · exact h
  · exact (hn (square23_of_odd_classNumber h hs).abs_eq).elim

end CyclotomicForms.Section3

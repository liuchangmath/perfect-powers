import CyclotomicForms.Section3.TwoSquares
import CyclotomicForms.Section3.AllExponents
import CyclotomicForms.Section3.SquareFinite

/-! The full classification for all prime indices at least 29. -/
namespace CyclotomicForms.Section3
variable {p n ε : ℕ} {x y z : ℤ}

theorem trivial_square_ge29 (hs : IsSolution p x y z ε 2) (hp : 29 ≤ p) :
    IsTrivialSolution x y z ε 2 := by
  by_cases hsmall : p = 29 ∨ p = 31
  · exact trivial_square_29_31 hs hsmall
  apply hs.trivial_of_abs_eq
  by_contra hn
  obtain ⟨hu,hb⟩ := square_bounds hs hp hn
  obtain ⟨X,Y,h,_,he,_,hy,_⟩ := hs.normalization hn
  rw [← he] at hb
  by_cases h41 : 41 ≤ p
  · simp only [squareCap, show ¬ 157 ≤ p by omega, h41, ↓reduceIte] at hb
    exact square_not_large h h41 hu hy (by omega)
  have h37 : p = 37 := by
    have hprime := hs.hp
    interval_cases p <;> first | exact absurd hprime (by decide) | omega
  subst p
  have hb' : X < 182 := hb
  exact square_not_37 h hy (by omega)

theorem trivial_ge29 (hs : IsSolution p x y z ε n) (hp : 29 ≤ p) :
    IsTrivialSolution x y z ε n := by
  by_cases h2 : n = 2
  · subst n
    exact trivial_square_ge29 hs hp
  exact trivial_ge13 hs (by omega) (by have := hs.hn; omega)

end CyclotomicForms.Section3

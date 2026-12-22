import CyclotomicForms.Section9.Middle25
import CyclotomicForms.Section9.Middle30
import CyclotomicForms.Section9.Middle24

/-! Prime and composite exponents in the fifth field. -/
namespace CyclotomicForms.Section9

theorem trivial_ge23 {x y z : ℤ} {ε n : ℕ} (hs : IsSolution 5 x y z ε n)
    (hl : 23 ≤ n) : IsTrivialSolution x y z ε n := by
  by_cases hp : n.Prime
  · exact trivial_prime_ge23 hs hp hl
  apply hs.trivial_of_abs_eq
  by_contra hn
  obtain ⟨hh,hz,hu⟩ := quintic_box hs hn (by omega)
  obtain ⟨X,Y,h,_,_,_,hy,_⟩ := hs.normalization hn
  have hn' : (n = 25 ∨ n = 26 ∨ n = 27) ∨
      (n = 30 ∨ n = 32 ∨ n = 33 ∨ n = 34 ∨ n = 35 ∨ n = 36 ∨ n = 38 ∨ n = 39 ∨ n = 40 ∨ n = 42 ∨ n = 44 ∨ n = 45 ∨ n = 46 ∨ n = 48 ∨ n = 49 ∨ n = 50 ∨ n = 51 ∨ n = 52 ∨ n = 54 ∨ n = 55 ∨ n = 56 ∨ n = 57 ∨ n = 58 ∨ n = 60 ∨ n = 62 ∨ n = 63 ∨ n = 64 ∨ n = 65 ∨ n = 66) ∨
      (n = 24 ∨ n = 28) := by
    interval_cases n <;> first | exact absurd hp (by decide) | decide
  rcases hn' with hu'|hu'|hu'
  · exact exclude_Middle25 h hy hz hu hu'
  · exact exclude_Middle30 h hy hz hu hu'
  · exact exclude_Middle24 h hy hz hu hu'

end CyclotomicForms.Section9

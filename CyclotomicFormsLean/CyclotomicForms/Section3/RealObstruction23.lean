import CyclotomicForms.Section3.RealDescent23
import CyclotomicForms.Section3.RealSplit23

/-! A nontrivial solution must violate a real-subfield square test,
as soon as the local character calculation has been supplied. -/
namespace CyclotomicForms.Section3
open Characters23

variable {x y z : ℤ} {ε : ℕ}

theorem no_real_factor23
    (table : ∀ {ℓ g ε : ℕ} {x y : ℤ}, (ℓ,g) ∈ pairs → (ε = 0 ∨ ε = 1) →
      RealSquares ℓ g x y ε → (ℓ : ℤ) ∣ x*y*(x^2-y^2))
    (hs : IsSolution 23 x y z ε 2) (hy : |y| < x) (h : RealFactor23 x y ε) : False := by
  apply impossible hy hs.y_ne_zero (square_23_small hs hy)
  intro ℓ g hg
  have : Fact (Nat.Prime ℓ) := ⟨(prime_root hg).1⟩
  exact table hg hs.hε (h.real_squares (prime_root hg).2)

end CyclotomicForms.Section3

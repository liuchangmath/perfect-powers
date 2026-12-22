import CyclotomicForms.Section3.Packed

/-!
# Real character tests at split primes above 23

Write t = ζ + ζ⁻¹. We test all eleven conjugates of the expression
(x² + txy + y²)(2 - t)^ε for squareness. A zero value is allowed.
The passage from a global solution to these local squares is separate.
-/

namespace CyclotomicForms.Section3.Characters23

def pairs : List (ℕ × ℕ) :=
  [(47,2), (139,6), (277,16), (461,14), (599,18), (691,20),
   (829,11), (1289,23), (1427,90), (1657,16), (1979,524), (2393,55)]

def RealSquares (ℓ g : ℕ) (x y : ℤ) (ε : ℕ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i ≤ 11 →
    let t := (g : ZMod ℓ)^i + (g : ZMod ℓ)^(23-i)
    IsSquare (((x : ZMod ℓ)^2 + t*x*y + (y : ZMod ℓ)^2) * (2-t)^ε)

end CyclotomicForms.Section3.Characters23

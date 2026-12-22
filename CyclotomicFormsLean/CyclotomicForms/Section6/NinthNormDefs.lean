import Mathlib.Algebra.Ring.Int.Defs

/-! Coordinates of the ninth power in the real quadratic norm calculation. -/
namespace CyclotomicForms.Section6.NinthNorm

def M₀ (a b : ℤ) : ℤ := a^9 + 180*a^7*b^2 + 3150*a^5*b^4 + 10500*a^3*b^6 + 5625*a*b^8
def M₁ (a b : ℤ) : ℤ := b*(9*a^8 + 420*a^6*b^2 + 3150*a^4*b^4 + 4500*a^2*b^6 + 625*b^8)

end CyclotomicForms.Section6.NinthNorm

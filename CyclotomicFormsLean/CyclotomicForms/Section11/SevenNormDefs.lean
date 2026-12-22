import Mathlib.Algebra.Ring.Int.Defs

/-! Coordinates of the seventh power of a real quadratic integer. -/

namespace CyclotomicForms.Section11.SevenNorm

def M₀ (a b : ℤ) : ℤ := a^7 + 105*a^5*b^2 + 875*a^3*b^4 + 875*a*b^6
def M₁ (a b : ℤ) : ℤ := b*(7*a^6 + 175*a^4*b^2 + 525*a^2*b^4 + 125*b^6)

end CyclotomicForms.Section11.SevenNorm

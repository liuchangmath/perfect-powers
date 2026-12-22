import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! The elliptic curve and duplication map used for the twisted seventh form. -/
namespace CyclotomicForms.Sept

def E (x : ℚ) : ℚ := x * (x + 49)^2 + 16807

def dbl (x : ℚ) : ℚ := (3*x^2 + 196*x + 2401)^2 / (4*E x) - 98 - 2*x

def depth (x : ℚ) : ℕ := padicValNat 2 x.den

end CyclotomicForms.Sept

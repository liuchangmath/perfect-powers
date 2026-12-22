import Mathlib.Algebra.Ring.Basic

/-! Explicit polynomials for the two dyadic primes above 2 at p = 17
and their first-order square-class characters. The plus prime lies over
the second quartic, and the minus prime lies over the first. -/
namespace CyclotomicForms.SquareDescent
variable {R : Type*} [CommRing R]

def qPlus (t : R) := -t^7-t^6+6*t^5+6*t^4-10*t^3-9*t^2+5*t+4
def qMinus (t : R) := 5-qPlus t
def eFirst (t : R) := t^3+t^2+t+1
def eSecond (t : R) := t+1
def kFirst (t : R) := t^3+t^2
def kSecond (t : R) := t^3+1

end CyclotomicForms.SquareDescent

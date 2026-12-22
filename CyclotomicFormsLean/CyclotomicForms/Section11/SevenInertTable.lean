import CyclotomicForms.Section11.SevenInertDefs
import CyclotomicForms.Section3.Packed

/-! Checked tables for the two quadratic character tests. -/

namespace CyclotomicForms.Section11.SevenInert

def mul (p t : ℕ) (v w : ℕ × ℕ) : ℕ × ℕ :=
  ((v.1*w.1 + p - v.2*w.2 % p) % p, (v.1*w.2+v.2*w.1+t*v.2*w.2)%p)

def power (p t : ℕ) (u : ℕ × ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (1,0)
  | n+1, m =>
    let q := power p t u n (m/2)
    let w := mul p t q q
    if m%2=0 then w else mul p t w u

def test (p t s : ℕ) : Bool := (power p t (s,1) 9 ((p+1)/7)).2 % p == 0

def checks (p : ℕ) : Bool :=
  Section3.Packed.allBelow p fun s ↦
    !(test p (traces p).1 s && test p (traces p).2 s) || (slopes p).contains s

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem checked : primes.all checks = true := by decide +kernel

end CyclotomicForms.Section11.SevenInert

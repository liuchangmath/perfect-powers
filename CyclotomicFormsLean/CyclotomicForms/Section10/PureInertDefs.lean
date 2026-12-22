import CyclotomicForms.Section11.SevenInertTable

/-! Character tables for the two quadratic components of Φ₅ at primes p ≡ −1 mod 5. -/

namespace CyclotomicForms.Section10.PureInert
open Section11.SevenInert

def primes : List ℕ := [19,29,59,79,199,239,109,499,349]

def slopes : ℕ → List ℕ
  | 79 => [3,60]
  | 199 => [0,1,63,139,198]
  | 239 => [55,77,123,138,144]
  | 109 => [8,71,81,97]
  | 499 => [0,1,75,126,173,184,185,200,205,226,252,276,339,400,498]
  | 349 => [0,1,92,145,150,162,191,201,207,235,239,321,348]
  | _ => []

def traces : ℕ → ℕ × ℕ
  | 19 => (4,14)
  | 29 => (5,23)
  | 59 => (25,33)
  | 79 => (29,49)
  | 199 => (61,137)
  | 239 => (15,223)
  | 109 => (10,98)
  | 499 => (224,274)
  | 349 => (143,205)
  | _ => (0,0)

theorem parameters {p : ℕ} (hp : p ∈ primes) :
    p.Prime ∧ p + 1 = 5 * ((p+1)/5) ∧ (p+1)/5 < 2^7 ∧
      ((traces p).1^2 + (traces p).1) % p = 1 ∧
      ((traces p).2^2 + (traces p).2) % p = 1 ∧ 2 < p := by
  simp only [primes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num,by decide⟩

def test (p t s : ℕ) : Bool := (power p t (s,1) 7 ((p+1)/5)).2 % p == 0

def checks (p : ℕ) : Bool :=
  Section3.Packed.allBelow p fun s ↦
    !(test p (traces p).1 s && test p (traces p).2 s) || (slopes p).contains s

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem checked : primes.all checks = true := by decide +kernel

end CyclotomicForms.Section10.PureInert

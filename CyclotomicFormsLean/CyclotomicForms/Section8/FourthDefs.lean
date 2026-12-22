import CyclotomicForms.Section8.FourthResidues
import Mathlib.Data.Nat.Prime.Basic

/-! Three pairs of inverse primitive seventh roots and the characters
on the associated homogeneous linear forms. -/
namespace CyclotomicForms.Section8.Fourth

def roots : ℕ → List (ℕ × ℕ)
  | 29 => [(7, 25), (16, 20), (23, 24)]
  | 113 => [(16, 106), (28, 109), (30, 49)]
  | 197 => [(36, 104), (114, 178), (164, 191)]
  | 281 => [(59, 181), (79, 249), (109, 165)]
  | 337 => [(8, 295), (52, 175), (64, 79)]
  | 421 => [(33, 370), (75, 247), (152, 385)]
  | 449 => [(18, 25), (176, 324), (359, 444)]
  | 617 => [(142, 491), (408, 555), (420, 451)]
  | 701 => [(19, 369), (167, 361), (550, 636)]
  | 757 => [(59, 77), (62, 232), (453, 630)]
  | 1429 => [(202, 1238), (756, 792), (1362, 1365)]
  | _ => []

def chi (p a : ℕ) : ℕ := (a % p)^((p-1)/4) % p

def entry (p a b t : ℕ) : ℕ := (a + (p+t-2)*b) % p

def passes (ε p a b : ℕ) : Bool :=
  (roots p).all fun z ↦
    let X := entry p a b z.1
    let Y := entry p a b z.2
    X == 0 || Y == 0 || chi p X == (chi p ((p-1)^ε) * chi p Y) % p

set_option maxRecDepth 10000 in
private theorem params {ε : ℕ} (he : ε = 0 ∨ ε = 1) :
    ∀ p ∈ primes ε, (Nat.Prime p ∧ 2 < p ∧ 28 ∣ p-1) ∧
      ∀ z ∈ roots p, z.1^7 % p = 1 ∧ z.1 % p ≠ 1 ∧ z.2^7 % p = 1 ∧
        z.2 % p ≠ 1 ∧ z.1*z.2 % p = 1 := by
  rcases he with rfl|rfl <;> decide +kernel

theorem prime_props {ε p : ℕ} (he : ε = 0 ∨ ε = 1) (hp : p ∈ primes ε) :
    p.Prime ∧ 2 < p ∧ 28 ∣ p-1 :=
  (params he p hp).1

theorem root_props {ε p : ℕ} {z : ℕ × ℕ} (he : ε = 0 ∨ ε = 1) (hp : p ∈ primes ε)
    (hz : z ∈ roots p) :
    z.1^7 % p = 1 ∧ z.1 % p ≠ 1 ∧ z.2^7 % p = 1 ∧ z.2 % p ≠ 1 ∧ z.1*z.2 % p = 1 :=
  (params he p hp).2 z hz

end CyclotomicForms.Section8.Fourth

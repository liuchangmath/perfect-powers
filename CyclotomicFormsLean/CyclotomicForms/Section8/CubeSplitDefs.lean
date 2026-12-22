import CyclotomicForms.Section8.CubeSplitResidues
import Mathlib.Data.Nat.Prime.Basic

/-! Cubic character tests at the split places. At each pair of distinct
roots the unit denominator is cleared before taking characters. -/
namespace CyclotomicForms.Section8.CubeSplit

def chi (p a : ℕ) : ℕ := (a % p)^((p-1)/3) % p

def entry (p a b t : ℕ) : ℕ := (a + (p+t-2)*b) % p

def unit (m : Mode) (p t : ℕ) : ℕ := ((p+1-t)^m.e * (1+t)^m.h) % p

def passes (m : Mode) (p a b : ℕ) : Bool :=
  (roots p).all fun t ↦
    (roots p).all fun s ↦
      let X := entry p a b t
      let Y := entry p a b s
      t == s || X == 0 || Y == 0 || chi p (X * unit m p s) == chi p (Y * unit m p t)

set_option maxRecDepth 14000 in
private theorem params (m : Mode) :
    ∀ p ∈ splitPrimes m, (Nat.Prime p ∧ 2 < p ∧ 21 ∣ p-1) ∧
      ∀ t ∈ roots p, t < p ∧ t^7 % p = 1 ∧ t % p ≠ 1 := by
  cases m <;> decide +kernel

theorem prime_props {m : Mode} {p : ℕ} (hp : p ∈ splitPrimes m) :
    p.Prime ∧ 2 < p ∧ 21 ∣ p-1 :=
  (params m p hp).1

theorem root_props {m : Mode} {p t : ℕ} (hp : p ∈ splitPrimes m) (ht : t ∈ roots p) :
    t < p ∧ t^7 % p = 1 ∧ t % p ≠ 1 :=
  (params m p hp).2 t ht

end CyclotomicForms.Section8.CubeSplit

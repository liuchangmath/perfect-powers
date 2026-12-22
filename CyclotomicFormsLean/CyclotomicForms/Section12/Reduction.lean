import CyclotomicForms.Section1.Exponent

/-!
# Reduction of the nontrivial support to the prime and square branches

Every input below is a proposition. There is no instance asserting that it holds.
The conditional proof first locates the exceptional exponent triple; it does not
use the parametrization of the exceptional family.
-/

namespace CyclotomicForms

/-- The seven literature and arithmetic exclusions used outside Section 7.
The eighth input in the previous project (log X < 400) belongs to the fourth-power proof. -/
structure PrimeCases : Prop where
  ivorra : ∀ {p : ℕ} {x y z : ℤ} {ε : ℕ},
    p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 →
    IsSolution p x y z ε 2 → IsTrivialSolution x y z ε 2
  nineteen : ∀ {x y z : ℤ} {ε : ℕ},
    IsSolution 19 x y z ε 2 → IsTrivialSolution x y z ε 2
  largeSquares : ∀ {p : ℕ} {x y z : ℤ} {ε : ℕ},
    23 ≤ p → IsSolution p x y z ε 2 → IsTrivialSolution x y z ε 2
  cubic : ∀ {p : ℕ} {x y z : ℤ} {ε : ℕ},
    p = 5 ∨ p = 7 → IsSolution p x y z ε 3 → IsTrivialSolution x y z ε 3
  oddFive : ∀ {q : ℕ} {x y z : ℤ} {ε : ℕ},
    q.Prime → 5 ≤ q → IsSolution 5 x y z ε q → IsTrivialSolution x y z ε q
  oddSeven : ∀ {q : ℕ} {x y z : ℤ} {ε : ℕ},
    q.Prime → 5 ≤ q → IsSolution 7 x y z ε q → IsTrivialSolution x y z ε q
  largeOdd : ∀ {p q : ℕ} {x y z : ℤ} {ε : ℕ},
    11 ≤ p → q.Prime → Odd q → IsSolution p x y z ε q → IsTrivialSolution x y z ε q

def NoTwistedSquare : Prop := ∀ {x y z : ℤ}, IsSolution 5 x y z 1 2 → False

def NoFourth : Prop :=
  ∀ {x y z : ℤ}, IsSolution 5 x y z 0 4 → |x| ≠ |y| → False

variable {p q n ε : ℕ} {x y z : ℤ}

private theorem primes_from_five (hp : p.Prime) (h5 : 5 ≤ p) :
    p = 5 ∨ p = 7 ∨ 11 ≤ p := by
  by_cases h : 11 ≤ p
  · exact .inr (.inr h)
  interval_cases p <;> first | omega | exact absurd hp (by decide)

theorem PrimeCases.oddPrime (H : PrimeCases) (h5 : 5 ≤ p) (hq : q.Prime) (ho : Odd q)
    (h : IsSolution p x y z ε q) : IsTrivialSolution x y z ε q := by
  have hq' : q = 3 ∨ 5 ≤ q := by
    have := hq.two_le
    rw [Nat.odd_iff] at ho
    omega
  rcases primes_from_five h.hp h5 with rfl | rfl | h11
  · rcases hq' with rfl | hq5
    · exact H.cubic (.inl rfl) h
    · exact H.oddFive hq hq5 h
  · rcases hq' with rfl | hq5
    · exact H.cubic (.inr rfl) h
    · exact H.oddSeven hq hq5 h
  · exact H.largeOdd h11 hq ho h

theorem PrimeCases.square (H : PrimeCases) (h7 : 7 ≤ p) (h : IsSolution p x y z ε 2) :
    IsTrivialSolution x y z ε 2 := by
  by_cases h23 : 23 ≤ p
  · exact H.largeSquares h23 h
  have hs : p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 := by
    have hp := h.hp
    interval_cases p <;> first | omega | exact absurd hp (by decide)
  by_cases h19 : p = 19
  · subst p
    exact H.nineteen h
  exact H.ivorra (by omega) h

/-- A nontrivial even power at p ≥ 5 is necessarily an untwisted fifth-form power. -/
theorem PrimeCases.evenSupport (H : PrimeCases) (ht : NoTwistedSquare)
    (h5 : 5 ≤ p) (h : IsSolution p x y z ε n) (hne : |x| ≠ |y|) (he : 2 ∣ n) :
    p = 5 ∧ ε = 0 := by
  have hs := h.reduceExponent (by decide : 1 < 2) he
  have hp : p = 5 := by
    rcases primes_from_five h.hp h5 with h' | h' | h'
    · exact h'
    · exact (hne (H.square (by omega) hs).abs_eq).elim
    · exact (hne (H.square (by omega) hs).abs_eq).elim
  subst p
  refine ⟨rfl, h.hε.resolve_right ?_⟩
  intro e
  subst ε
  exact ht hs

/-- The support assertion of Theorem 1.1(2), conditional on the displayed inputs. -/
theorem PrimeCases.support (H : PrimeCases) (ht : NoTwistedSquare) (hf : NoFourth)
    (h5 : 5 ≤ p) (h : IsSolution p x y z ε n) (hne : |x| ≠ |y|) :
    p = 5 ∧ n = 2 ∧ ε = 0 := by
  rcases exponent_cases h.hn with h2 | h4 | ⟨q, hq, ho, hd⟩
  · subst n
    obtain ⟨hp, he⟩ := H.evenSupport ht h5 h hne (dvd_refl 2)
    exact ⟨hp, rfl, he⟩
  · obtain ⟨hp, he⟩ := H.evenSupport ht h5 h hne (dvd_trans (by decide : 2 ∣ 4) h4)
    subst p ε
    exact (hf (h.reduceExponent (by decide : 1 < 4) h4) hne).elim
  · exact (hne (H.oddPrime h5 hq ho (h.reduceExponent hq.one_lt hd)).abs_eq).elim

end CyclotomicForms

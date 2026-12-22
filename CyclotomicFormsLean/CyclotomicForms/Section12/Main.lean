import CyclotomicForms.Section1.Size
import CyclotomicForms.Section1.SquareTransfer
import CyclotomicForms.Section4.Quotient
import CyclotomicForms.Section7.Three
import CyclotomicForms.Section7.Five

/-!
# Theorem 1.1: precise statement and conditional assembly

The main theorem here takes an Outstanding argument. No declaration of that
type is assumed globally. The reverse implication and the infinitude result
do not use that argument.
-/
namespace CyclotomicForms
open Fourth

/-- The outstanding inputs at the interface to the current proof. -/
structure Outstanding : Prop where
  ivorra : ∀ p : ℕ, p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 → RationalSquareInput p
  minus19 : Nineteen.MinusPoints
  plus19 : Nineteen.PlusPoints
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
  smallField : SmallFieldBound

theorem Outstanding.primeCases (o : Outstanding) : PrimeCases where
  ivorra := fun hp h ↦ h.trivial_of_rational_square (o.ivorra _ hp)
  nineteen := Nineteen.trivial_of_quotients o.minus19 o.plus19
  largeSquares := o.largeSquares
  cubic := o.cubic
  oddFive := o.oddFive
  oddSeven := o.oddSeven
  largeOdd := o.largeOdd

/-- Literal disjunction of the three cases, with the domain restrictions on
the parameters retained inside the predicates from Defs. -/
def Classified (p : ℕ) (x y z : ℤ) (ε n : ℕ) : Prop :=
  (p = 3 ∧ IsEisensteinParam x y z ε n) ∨
  (5 ≤ p ∧ IsTrivialSolution x y z ε n) ∨
  (p = 5 ∧ n = 2 ∧ ε = 0 ∧ IsExceptionalSquare x y z)

variable {p n ε : ℕ} {x y z : ℤ}

/-- All three listed families really do give solutions. -/
theorem Classified.isSolution (hc : Classified p x y z ε n)
    (hp : p.Prime) (ho : Odd p) (he : ε = 0 ∨ ε = 1) (hn : 1 < n) :
    IsSolution p x y z ε n := by
  rcases hc with ⟨rfl, h⟩ | ⟨_, h⟩ | ⟨rfl, rfl, rfl, h⟩
  · exact h.isSolution he hn
  · exact h.isSolution hp ho hn
  · exact h.to_solution

theorem IsSolution.classified_of_inputs (h : IsSolution p x y z ε n) (o : Outstanding) :
    Classified p x y z ε n := by
  by_cases h3 : p = 3
  · subst p
    exact Or.inl ⟨rfl, (three_iff h.hε h.hn).mp h⟩
  have hp : 5 ≤ p := by
    have := h.hp.two_le
    have := Nat.odd_iff.mp h.hodd
    omega
  by_cases hd : |x| = |y|
  · exact .inr (.inl ⟨hp, h.trivial_of_abs_eq hd⟩)
  have hf : NoFourth := fun h' hd' ↦ noFourth_of_smallField o.smallField h' hd'
  obtain ⟨hp5, hn2, he0⟩ := o.primeCases.support noTwistedSquare_five hf hp h hd
  subst p n ε
  exact .inr (.inr ⟨rfl, rfl, rfl, exceptional_iff.mpr ⟨h,hd⟩⟩)

/-- The target has no hypotheses beyond the domain in the manuscript. -/
def ClassificationTheorem : Prop :=
  (∀ (p : ℕ) (x y z : ℤ) (ε n : ℕ), p.Prime → Odd p → (ε = 0 ∨ ε = 1) → 1 < n →
    (IsSolution p x y z ε n ↔ Classified p x y z ε n)) ∧
  QuinticFamilyTotal ∧ PositivePairs.Infinite

/-- Conditional assembly. Constructing Outstanding remains a separate obligation. -/
theorem classification_of_inputs (o : Outstanding) : ClassificationTheorem := by
  refine ⟨?_, quinticFamily_total, positivePairs_infinite⟩
  intro p x y z ε n hp ho he hn
  exact ⟨fun h ↦ h.classified_of_inputs o, fun h ↦ h.isSolution hp ho he hn⟩

end CyclotomicForms

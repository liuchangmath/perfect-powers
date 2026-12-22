import CyclotomicForms.Section12.Main
import CyclotomicForms.Section3.Eleven
import CyclotomicForms.Section8.Seven
import CyclotomicForms.Section9.Range

/-! Intermediate reduction used by Section12.Progress. This interface allows
all odd primes at index five. Progress proves a sharper finite reduction. -/
namespace CyclotomicForms
open Section3
variable {p n ε : ℕ} {x y z : ℤ}

/-- The solution direction of the full theorem on the proved ranges. -/
theorem classified_proved_ranges (hs : IsSolution p x y z ε n)
    (range : p = 3 ∨ (p = 5 ∧ n = 2) ∨ 29 ≤ p ∨
      (11 ≤ p ∧ 3 ≤ n) ∨ (p = 7 ∧ (n = 5 ∨ n = 7 ∨ 10 ≤ n))) : Classified p x y z ε n := by
  rcases range with rfl|⟨rfl,rfl⟩|hp|⟨hp,hn⟩|⟨rfl,hn⟩
  · exact .inl ⟨rfl,(three_iff hs.hε hs.hn).mp hs⟩
  · by_cases he : |x| = |y|
    · exact .inr (.inl ⟨by decide,hs.trivial_of_abs_eq he⟩)
    have h0 : ε = 0 := hs.hε.resolve_right (by
      intro h1; subst ε; exact noTwistedSquare_five hs)
    subst ε
    exact .inr (.inr ⟨rfl,rfl,rfl,exceptional_iff.mpr ⟨hs,he⟩⟩)
  · exact .inr (.inl ⟨by omega,trivial_ge29 hs hp⟩)
  · exact .inr (.inl ⟨by omega,trivial_ge11_three hs hp hn⟩)
  · exact .inr (.inl ⟨by decide,Section8.seven_proved hs hn⟩)

/-- The diagonal in the exponent parameters has one outstanding index. -/
theorem classification_equal_except_five (hp : p.Prime) (ho : Odd p) (hne : p ≠ 5)
    (he : ε = 0 ∨ ε = 1) :
    IsSolution p x y z ε p ↔ Classified p x y z ε p := by
  refine ⟨fun h ↦ classified_proved_ranges h ?_, fun h ↦ h.isSolution hp ho he hp.one_lt⟩
  by_cases h11 : 11 ≤ p
  · exact .inr (.inr (.inr (.inl ⟨h11,by omega⟩)))
  have hsmall : p = 3 ∨ p = 7 := by
    have := Nat.odd_iff.mp ho
    interval_cases p <;> first | exact absurd hp (by decide) | omega
  rcases hsmall with rfl|rfl <;> decide

/-- The prime exponents at least 23 at index five need only be
considered beyond the height range already certified in Section 9. -/
def OutsideQuinticBound (q : ℕ) (x y : ℤ) : Prop :=
  23 ≤ q → Section9.logCap q ≤ Real.log (max |x| |y| : ℤ)

/-- A short statement of the remaining mathematics, independent of the
choice of intermediate lemmas used by the manuscript. -/
structure ResidualCases : Prop where
  squares : ∀ {p ε : ℕ} {x y z : ℤ}, p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 →
    IsSolution p x y z ε 2 → IsTrivialSolution x y z ε 2
  cube7 : ∀ {x y z : ℤ} {ε : ℕ}, IsSolution 7 x y z ε 3 →
    Real.log (max |x| |y| : ℤ) < 60 → IsTrivialSolution x y z ε 3
  fourth5 : ∀ {x y z : ℤ}, IsSolution 5 x y z 0 4 →
    400 ≤ Real.log (max |(x : ℝ)| |(y : ℝ)|) → IsTrivialSolution x y z 0 4
  oddFive : ∀ {q ε : ℕ} {x y z : ℤ}, q.Prime → Odd q →
    IsSolution 5 x y z ε q → OutsideQuinticBound q x y → IsTrivialSolution x y z ε q

theorem ResidualCases.five (r : ResidualCases) {q : ℕ} (hq : q.Prime) (ho : Odd q)
    (hs : IsSolution 5 x y z ε q) : IsTrivialSolution x y z ε q := by
  by_cases h : OutsideQuinticBound q x y
  · exact r.oddFive hq ho hs h
  unfold OutsideQuinticBound at h
  by_cases h23 : 23 ≤ q
  · exact Section9.trivial_of_log_cap hs hq h23 (lt_of_not_ge (fun hb ↦ h (fun _ ↦ hb)))
  exact (h (fun hq ↦ (h23 hq).elim)).elim

theorem ResidualCases.toPrimeCases (r : ResidualCases) : PrimeCases where
  ivorra := by
    intro p x y z ε hp h
    exact r.squares (by omega) h
  nineteen := fun h ↦ r.squares (by decide) h
  largeSquares := by
    intro p x y z ε hp h
    by_cases h29 : 29 ≤ p
    · exact trivial_ge29 h h29
    have he : p = 23 := by
      have := h.hp
      interval_cases p <;> first | rfl | exact absurd this (by decide)
    exact r.squares (by omega) h
  cubic := by
    intro p x y z ε hp h
    rcases hp with rfl|rfl
    · exact r.five (by decide) (by decide) h
    by_cases hn : |x| = |y|
    · exact h.trivial_of_abs_eq hn
    exact r.cube7 h (Section8.seven_rational_cube h hn)
  oddFive := fun hq hl h ↦ r.five hq (hq.odd_of_ne_two (by omega)) h
  oddSeven := fun hq hl h ↦ Section8.seven_odd_prime h hq hl
  largeOdd := by
    intro p q x y z ε hp hq ho h
    exact trivial_ge11_three h hp (by have := hq.two_le; have := Nat.odd_iff.mp ho; omega)

theorem ResidualCases.classify (r : ResidualCases) : ClassificationTheorem := by
  refine ⟨?_,quinticFamily_total,positivePairs_infinite⟩
  intro p x y z ε n hp ho he hn
  refine ⟨fun hs ↦ ?_, fun h ↦ h.isSolution hp ho he hn⟩
  by_cases h3 : p = 3
  · exact classified_proved_ranges hs (.inl h3)
  have h5 : 5 ≤ p := by have := hp.two_le; have := Nat.odd_iff.mp ho; omega
  by_cases hd : |x| = |y|
  · exact .inr (.inl ⟨h5,hs.trivial_of_abs_eq hd⟩)
  have hf : NoFourth := by
    intro a b c h hne
    rcases lt_or_ge (Real.log (max |(a : ℝ)| |(b : ℝ)|)) 400 with hs|hs
    · exact hne (four_dvd_bounded_five (by decide) h hs).abs_eq
    exact hne (r.fourth5 h hs).abs_eq
  obtain ⟨h5',h2,h0⟩ := r.toPrimeCases.support noTwistedSquare_five hf h5 hs hd
  subst p n ε
  exact .inr (.inr ⟨rfl,rfl,rfl,exceptional_iff.mpr ⟨hs,hd⟩⟩)

private theorem trivial_of_full (h : ClassificationTheorem) (hs : IsSolution p x y z ε n)
    (hp : 5 ≤ p) (hn : p ≠ 5 ∨ n ≠ 2) : IsTrivialSolution x y z ε n := by
  rcases (h.1 p x y z ε n hs.hp hs.hodd hs.hε hs.hn).mp hs with
    ⟨h3,_⟩ | ⟨_,ht⟩ | ⟨h5,h2,_⟩
  · omega
  · exact ht
  · omega

theorem classification_iff_residual : ClassificationTheorem ↔ ResidualCases := by
  refine ⟨fun h ↦ ?_, ResidualCases.classify⟩
  constructor
  · intro p ε x y z hp hs
    exact trivial_of_full h hs (by omega) (by omega)
  · intro x y z ε hs _
    exact trivial_of_full h hs (by decide) (by decide)
  · intro x y z hs _
    exact trivial_of_full h hs (by decide) (by decide)
  · intro q ε x y z hq ho hs _
    exact trivial_of_full h hs (by decide) (by have := Nat.odd_iff.mp ho; omega)

end CyclotomicForms

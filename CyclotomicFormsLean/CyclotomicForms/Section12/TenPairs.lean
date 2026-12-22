import CyclotomicForms.Section12.ElevenPairs
import CyclotomicForms.Section9.ElevenDone

/-! Classification for every exponent at least eleven. The remaining
equivalence is stated directly for the original integers and both twists. -/
namespace CyclotomicForms

variable {p n ε : ℕ} {x y z : ℤ}

theorem five_from_eleven (hs : IsSolution 5 x y z ε n) (hl : 11 ≤ n) :
    IsTrivialSolution x y z ε n := by
  rcases hl.eq_or_lt with rfl | h
  · exact Section9.trivial_five_eleven hs
  · exact five_from_twelve hs h

theorem classification_from_eleven (hp : p.Prime) (ho : Odd p)
    (he : ε = 0 ∨ ε = 1) (hn : 11 ≤ n) :
    IsSolution p x y z ε n ↔ Classified p x y z ε n := by
  by_cases h5 : p = 5
  · subst p
    exact ⟨fun hs ↦ .inr (.inl ⟨by decide, five_from_eleven hs hn⟩),
      fun hc ↦ hc.isSolution hp ho he (by omega)⟩
  apply classification_covered hp ho he (by omega)
  by_cases h11 : 11 ≤ p
  · exact .inr (.inr (.inr (.inl ⟨h11, by omega⟩)))
  have hu := Nat.odd_iff.mp ho
  have h : p = 3 ∨ p = 7 := by
    interval_cases p <;> first | exact absurd hp (by decide) | omega
  unfold Covered
  omega

def tenPairs : Finset (ℕ × ℕ) :=
  {(7,2), (11,2), (13,2), (17,2), (19,2), (23,2), (5,3), (7,3), (5,5), (5,7)}

theorem tenPairs_card : tenPairs.card = 10 := by decide

def TenExclusions : Prop :=
  ∀ {p n ε : ℕ} {x y z : ℤ}, (p,n) ∈ tenPairs →
    IsSolution p x y z ε n → IsTrivialSolution x y z ε n

theorem classification_iff_ten : ClassificationTheorem ↔ TenExclusions := by
  rw [classification_iff_eleven]
  have he : testPairs = insert (5,11) tenPairs := by decide
  constructor
  · intro h p n ε x y z hm hs
    exact h (by rw [he]; exact Finset.mem_insert_of_mem hm) hs
  · intro h p n ε x y z hm hs
    rw [he,Finset.mem_insert,Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | hm
    · exact Section9.trivial_five_eleven hs
    · exact h hm hs

def fourteenPairs : Finset (ℕ × ℕ) :=
  {(5,6), (5,9), (5,10), (7,4)} ∪ tenPairs

theorem fourteenPairs_card : fourteenPairs.card = 14 := by decide

theorem classification_off_fourteen (hp : p.Prime) (ho : Odd p)
    (he : ε = 0 ∨ ε = 1) (hn : 1 < n) (hm : (p,n) ∉ fourteenPairs) :
    IsSolution p x y z ε n ↔ Classified p x y z ε n := by
  by_cases hc : Covered p n
  · exact classification_covered hp ho he hn hc
  have h := (mem_outsideCovered_iff hp ho hn).mpr hc
  rw [show outsideCovered = insert (5,11) fourteenPairs by decide,
    Finset.mem_insert,Prod.mk.injEq] at h
  exact classification_from_eleven hp ho he (h.resolve_right hm).2.ge

end CyclotomicForms

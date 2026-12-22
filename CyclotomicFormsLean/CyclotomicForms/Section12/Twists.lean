import CyclotomicForms.Section12.CompleteRanges

/-! Parameter triples after lowering exponents and removing the ramified fifth powers. -/
namespace CyclotomicForms

def remainingTriples : Finset ((ℕ × ℕ) × ℕ) :=
  (tenPairs ×ˢ ({0,1} : Finset ℕ)).erase ((5,5),1)

theorem remainingTriples_card : remainingTriples.card = 19 := by decide

def TripleExclusions : Prop :=
  ∀ {p n ε : ℕ} {x y z : ℤ}, ((p,n),ε) ∈ remainingTriples →
    IsSolution p x y z ε n → IsTrivialSolution x y z ε n

theorem classification_iff_nineteen : ClassificationTheorem ↔ TripleExclusions := by
  rw [classification_iff_ten]
  constructor
  · intro h p n ε x y z hm hs
    exact h (Finset.mem_product.mp (Finset.mem_of_mem_erase hm)).1 hs
  · intro h p n ε x y z hm hs
    by_cases h5 : ((p,n),ε) = ((5,5),1)
    · simp only [Prod.mk.injEq] at h5
      rcases h5 with ⟨⟨rfl,rfl⟩,rfl⟩
      exact (Section10.fifth_no_twist hs).elim
    apply h _ hs
    exact Finset.mem_erase.mpr ⟨h5, Finset.mem_product.mpr ⟨hm, by simpa using hs.hε⟩⟩

end CyclotomicForms

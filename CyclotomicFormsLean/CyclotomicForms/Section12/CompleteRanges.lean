import CyclotomicForms.Section12.Restricted
import CyclotomicForms.Section7.EvenMore

/-! Unconditional ranges, for arbitrary integer coordinates and both twists. -/
namespace CyclotomicForms

variable {p n ε : ℕ} {x y z : ℤ}

/-- The two additional composite exponents reduce to cases in tenPairs. -/
def twelvePairs : Finset (ℕ × ℕ) := {(5,9), (7,4)} ∪ tenPairs

theorem twelvePairs_card : twelvePairs.card = 12 := by decide

theorem classification_off_twelve (hp : p.Prime) (ho : Odd p)
    (he : ε = 0 ∨ ε = 1) (hn : 1 < n) (hm : (p,n) ∉ twelvePairs) :
    IsSolution p x y z ε n ↔ Classified p x y z ε n := by
  by_cases h : (p,n) ∈ fourteenPairs
  · rw [show fourteenPairs = insert (5,6) (insert (5,10) twelvePairs) by decide] at h
    simp only [Finset.mem_insert, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | hc
    · exact ⟨fun hs ↦ .inr (.inl ⟨by decide, trivial_five_six hs⟩),
        fun hc ↦ hc.isSolution hp ho he hn⟩
    · exact ⟨fun hs ↦ .inr (.inl ⟨by decide, trivial_five_ten hs⟩),
        fun hc ↦ hc.isSolution hp ho he hn⟩
    · exact (hm hc).elim
  exact classification_off_fourteen hp ho he hn h

theorem classification_from_ten (hp : p.Prime) (ho : Odd p)
    (he : ε = 0 ∨ ε = 1) (hn : 10 ≤ n) :
    IsSolution p x y z ε n ↔ Classified p x y z ε n := by
  apply classification_off_twelve hp ho he (by omega)
  simp [twelvePairs, tenPairs]
  omega

theorem classification_five_even (he : ε = 0 ∨ ε = 1) (hn : 1 < n) (hev : Even n) :
    IsSolution 5 x y z ε n ↔ Classified 5 x y z ε n := by
  apply classification_off_twelve (by decide) (by decide) he hn
  have h := Nat.even_iff.mp hev
  simp [twelvePairs, tenPairs]
  omega

end CyclotomicForms

import CyclotomicForms.Section12.OtherEight
import CyclotomicForms.Section3.Complete23
import CyclotomicForms.Section11.SevenDone

/-! The remaining eight prime-exponent pairs, without a class-number
or finite-check premise. Both reductions retain the original coordinates. -/
namespace CyclotomicForms
variable {p n ε : ℕ} {x y z : ℤ}

theorem classification_iff_eight : ClassificationTheorem ↔ EightExclusions := by
  rw [classification_iff_ten]
  have hset : tenPairs = insert (23,2) (insert (5,7) otherEight) := by decide
  constructor
  · intro h p n ε x y z hm hs
    exact h (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)) hs
  · intro h p n ε x y z hm hs
    rw [hset] at hm
    simp only [Finset.mem_insert, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | hm
    · exact Section3.trivial_square23 hs
    · exact Section11.trivial_five_seven hs
    · exact h hm hs

theorem eight_explicit : otherEight =
    {(7,2), (11,2), (13,2), (17,2), (19,2), (5,3), (7,3), (5,5)} := by decide

def fifteenTriples : Finset ((ℕ × ℕ) × ℕ) :=
  (otherEight ×ˢ ({0,1} : Finset ℕ)).erase ((5,5),1)

theorem fifteenTriples_card : fifteenTriples.card = 15 := by decide

def FifteenExclusions : Prop :=
  ∀ {p n ε : ℕ} {x y z : ℤ}, ((p,n),ε) ∈ fifteenTriples →
    IsSolution p x y z ε n → IsTrivialSolution x y z ε n

theorem classification_iff_fifteen : ClassificationTheorem ↔ FifteenExclusions := by
  rw [classification_iff_eight]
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

/-- Raw pairs, before reducing n = 9 and n = 4 to prime exponents. -/
def tenRaw : Finset (ℕ × ℕ) := {(5,9), (7,4)} ∪ otherEight

theorem tenRaw_card : tenRaw.card = 10 := by decide

theorem classification_off_tenRaw (hp : p.Prime) (ho : Odd p)
    (he : ε = 0 ∨ ε = 1) (hn : 1 < n) (hm : (p,n) ∉ tenRaw) :
    IsSolution p x y z ε n ↔ Classified p x y z ε n := by
  by_cases h : (p,n) ∈ twelvePairs
  · rw [show twelvePairs = insert (23,2) (insert (5,7) tenRaw) by decide] at h
    simp only [Finset.mem_insert, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | hc
    · exact ⟨fun hs ↦ .inr (.inl ⟨by decide, Section3.trivial_square23 hs⟩),
        fun hc ↦ hc.isSolution hp ho he hn⟩
    · exact ⟨fun hs ↦ .inr (.inl ⟨by decide, Section11.trivial_five_seven hs⟩),
        fun hc ↦ hc.isSolution hp ho he hn⟩
    · exact (hm hc).elim
  exact classification_off_twelve hp ho he hn h

theorem classification_from_twenty_three (hp : p.Prime) (ho : Odd p)
    (he : ε = 0 ∨ ε = 1) (hn : 1 < n) (hl : 23 ≤ p) :
    IsSolution p x y z ε n ↔ Classified p x y z ε n := by
  apply classification_off_tenRaw hp ho he hn
  simp [tenRaw,eight_explicit]
  omega

theorem classification_five_from_six_except_nine (he : ε = 0 ∨ ε = 1)
    (hn : 6 ≤ n) (hne : n ≠ 9) :
    IsSolution 5 x y z ε n ↔ Classified 5 x y z ε n := by
  apply classification_off_tenRaw (by decide) (by decide) he (by omega)
  simp [tenRaw,eight_explicit]
  omega

theorem classification_seventh (hp : p.Prime) (ho : Odd p) (he : ε = 0 ∨ ε = 1) :
    IsSolution p x y z ε 7 ↔ Classified p x y z ε 7 := by
  apply classification_off_tenRaw hp ho he (by decide)
  simp [tenRaw,eight_explicit]

end CyclotomicForms

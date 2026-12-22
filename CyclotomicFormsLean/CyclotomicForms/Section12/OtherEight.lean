import CyclotomicForms.Section12.Twists
import CyclotomicForms.Section3.Square23
import CyclotomicForms.Section11.CRTBox

/-! A conditional reduction with the two extra hypotheses displayed explicitly.
Use classification_iff_ten or classification_iff_nineteen for unconditional statements. -/
namespace CyclotomicForms

def otherEight : Finset (ℕ × ℕ) := (tenPairs.erase (23,2)).erase (5,7)

theorem otherEight_card : otherEight.card = 8 := by decide

def EightExclusions : Prop :=
  ∀ {p n ε : ℕ} {x y z : ℤ}, (p,n) ∈ otherEight →
    IsSolution p x y z ε n → IsTrivialSolution x y z ε n

theorem classification_iff_eight_given
    (hc : Odd (NumberField.classNumber Section3.Field23))
    (hv : Section11.CRTBox.Verified) : ClassificationTheorem ↔ EightExclusions := by
  rw [classification_iff_ten]
  have hset : tenPairs = insert (23,2) (insert (5,7) otherEight) := by decide
  constructor
  · intro h p n ε x y z hm hs
    exact h (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)) hs
  · intro h p n ε x y z hm hs
    rw [hset] at hm
    simp only [Finset.mem_insert, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | hm
    · exact Section3.square23_of_odd_classNumber hc hs
    · exact Section11.seventh_of_crt hv hs
    · exact h hm hs

end CyclotomicForms

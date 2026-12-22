import CyclotomicForms.Section8.FieldData
import CyclotomicForms.Section6.Eleven

/-!
# Unit and finite certificate inputs without any class number assumption

The class groups for both fields in Section 8 are trivial by Section 6.
The remaining inputs specify unit representatives and split-prime certificates.
-/

namespace CyclotomicForms.Section8

open NumberField

def UnitData (p q X : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : NeZero p)
    (_ : IsCyclotomicExtension {p} ℚ K) (ζ : K) (hζ : IsPrimitiveRoot ζ p)
    (allowed : (ℕ → ℕ) → ℕ → Prop),
    SplitUnitCoverage p q hζ.toInteger allowed ∧
    ∀ d j, allowed d j → SplitCertificate p q X d j

theorem UnitData.toFieldData {p q X : ℕ} (data : UnitData p q X)
    (hp : p = 7 ∨ p = 11) : FieldData p q X := by
  obtain ⟨K, hK, hN, h0, hcycl, ζ, hζ, allowed, hunits, hcert⟩ := data
  refine ⟨K, hK, hN, h0, hcycl, inferInstance, ζ, hζ, allowed, ?_, hunits, hcert⟩
  change q.Coprime (classNumber K)
  rcases hp with rfl | rfl
  · rw [classNumber_seven K]
    exact Nat.coprime_one_right _
  · rw [classNumber_eleven K]
    exact Nat.coprime_one_right _

structure UnitInputs : Prop where
  seven5 : UnitData 7 5 (10^50)
  sevenLarge : ∀ q : ℕ, q.Prime → 7 ≤ q → q ≤ 110 → UnitData 7 q (10^27)
  eleven3 : UnitData 11 3 (10^24)

theorem UnitInputs.toSplitInputs (h : UnitInputs) : SplitInputs where
  seven5 := h.seven5.toFieldData (.inl rfl)
  sevenLarge q hq hlo hhi := (h.sevenLarge q hq hlo hhi).toFieldData (.inl rfl)
  eleven3 := h.eleven3.toFieldData (.inr rfl)

end CyclotomicForms.Section8

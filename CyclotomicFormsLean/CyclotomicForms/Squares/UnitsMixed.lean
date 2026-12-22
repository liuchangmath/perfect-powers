import CyclotomicForms.Squares.UnitsMixedCert

/-! The two mixed dyadic square classes at conductor 17. -/

namespace CyclotomicForms.Squares.Units
open NumberField SquareField SquareDescent
local notation "R" => 𝓞 (K 17)
local notation "T" => t 17 (by decide)
local notation "α" => alpha17 T
local notation "β" => beta17 T

theorem mixed_first {u v : Rˣ}
    (hu : SquareAt (qMinus T) (u:R))
    (hw : SquareAt (qPlus T) ((u:R)*((1+2*α)*(1+2*β))))
    (hs : ∀ σ : R →+* ℝ, σ (v:R)<0 ↔ σ (u:R)<0 ∧ σ ((4*α^2-1)-(4*β^2-1))<0) :
    Witness (qMinus T) (qPlus T * (v:R)) (eFirst T) ∧
    Witness (qMinus T) ((4*α^2-1)*(α^2-β^2)) (kFirst T) := by
  have h := coeff17 T SquareField.relation17
  have hU := mark151.replace (ref_unit_square ((mul_comm _ _).trans dyadic_product)
    cop_dyadic (h.unit_l.mul h.unit_r) mark151.1.unit hu hw
    (by rw [IsUnit.unit_spec]; exact sq151 T SquareField.relation17)
    (by rw [IsUnit.unit_spec]; exact sq151x T SquareField.relation17))
  have hV : Signs sample17 (v:R) 208 := by
    intro i
    rw [hs,hU i,sign_diff i]
    exact (show ∀ j : Fin 8,
      (215:ℕ).testBit j = true ∧ (240:ℕ).testBit j = true ↔ (208:ℕ).testBit j = true
      by decide +kernel) i
  have hn := nonunit_of_norm norm_qMinus
  exact ⟨mark149.transfer hV (certV1 T SquareField.relation17 hn),
    certK1 T SquareField.relation17 hn⟩

theorem mixed_second {u v : Rˣ}
    (hu : SquareAt (qPlus T) (u:R))
    (hw : SquareAt (qMinus T) ((u:R)*((1+2*α)*(1+2*β))))
    (hs : ∀ σ : R →+* ℝ, σ (v:R)<0 ↔ σ (u:R)<0 ∧ σ ((4*α^2-1)-(4*β^2-1))<0) :
    Witness (qPlus T) (qMinus T * (v:R)) (eSecond T) ∧
    Witness (qPlus T) ((4*α^2-1)*(α^2-β^2)) (kSecond T) := by
  have h := coeff17 T SquareField.relation17
  have hU := mark53.replace (ref_unit_square dyadic_product
    cop_dyadic.symm (h.unit_l.mul h.unit_r) mark53.1.unit hu hw
    (by rw [IsUnit.unit_spec]; exact sq53 T SquareField.relation17)
    (by rw [IsUnit.unit_spec]; exact sq53x T SquareField.relation17))
  have hV : Signs sample17 (v:R) 224 := by
    intro i
    rw [hs,hU i,sign_diff i]
    exact (show ∀ j : Fin 8,
      (232:ℕ).testBit j = true ∧ (240:ℕ).testBit j = true ↔ (224:ℕ).testBit j = true
      by decide +kernel) i
  have hn := nonunit_of_norm norm_qPlus
  exact ⟨mark247.transfer hV (certV2 T SquareField.relation17 hn),
    certK2 T SquareField.relation17 hn⟩

end CyclotomicForms.Squares.Units

import CyclotomicForms.Section3.RealOrbit23Count
import CyclotomicForms.Section3.RealOrbit23Norm
import CyclotomicForms.Section3.RealSize23

/-!
# §3. Parity of the class number of the maximal real subfield at 23

In a Galois extension of degree eleven, a nontrivial two-torsion subgroup
has at least 1024 elements. Thus an upper bound below this threshold gives
odd class number, without determining the class number itself.
-/

open NumberField

namespace CyclotomicForms.Section3

theorem classNumber_ge_1024_of_even (F : Type) [Field F] [NumberField F] [IsGalois ℚ F]
    (hd : Module.finrank ℚ F = 11) (he : Even (classNumber F)) :
    1024 ≤ classNumber F := by
  rw [classNumber, ← Nat.card_eq_fintype_card] at he ⊢
  exact RealOrbit23.lower_bound (RealOrbit23.act F) (RealOrbit23.act_one F)
    (RealOrbit23.act_mul F) ((RealOrbit23.card_aut F).trans hd) (RealOrbit23.prod_action F) he

theorem classNumber_real23_odd (hu : classNumber (maximalRealSubfield Field23) < 1024) :
    Odd (classNumber (maximalRealSubfield Field23)) := by
  have : IsCyclotomicExtension {23} ℚ Field23 := CyclotomicField.isCyclotomicExtension 23 ℚ
  have : IsAbelianGalois ℚ Field23 := IsCyclotomicExtension.isAbelianGalois {23} ℚ Field23
  have : IsAbelianGalois ℚ (maximalRealSubfield Field23) :=
    IsAbelianGalois.tower_bot ℚ (maximalRealSubfield Field23) Field23
  exact (Nat.even_or_odd _).resolve_left fun h ↦
    hu.not_ge (classNumber_ge_1024_of_even _ RealSize23.degree h)

end CyclotomicForms.Section3

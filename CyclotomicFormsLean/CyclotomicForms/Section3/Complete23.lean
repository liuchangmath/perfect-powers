import CyclotomicForms.Section3.RealCount23
import CyclotomicForms.Section3.RealOrbit23
import CyclotomicForms.Section3.RealUnits23
import CyclotomicForms.Section3.RealNorm23

/-! The two square equations of index 23. All hypotheses of the real-field
descent follow from the smaller class-number bound and the signs of units. -/
namespace CyclotomicForms.Section3
open NumberField

theorem real_classNumber_odd23 : Odd (classNumber (maximalRealSubfield Field23)) :=
  classNumber_real23_odd RealSize23.class_bound

theorem trivial_square23 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 23 x y z ε 2) :
    IsTrivialSolution x y z ε 2 :=
  square23_of_real_classNumber real_classNumber_odd23 (fun hu ↦ square_of_positive23 hu) hs

end CyclotomicForms.Section3

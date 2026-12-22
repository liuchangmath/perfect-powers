import CyclotomicForms.Section6.Sept49Real
import CyclotomicForms.Section6.Sept49General
import CyclotomicForms.Section6.SeptReality
import CyclotomicForms.Section6.SevenCyclic

/-! Both curve inputs required in the cubic case of the seventh form. -/
namespace CyclotomicForms.Section6

theorem fixed_forty_nine : SevenSymmetry.Fixed49 :=
  Sept49General.of_two Sept49.real_fixed Sept49.anti_fixed

theorem trivial_seven_cube {x y z : ℤ} {ε : ℕ} (hs : IsSolution 7 x y z ε 3) :
    IsTrivialSolution x y z ε 3 :=
  trivial_seven_cube_of_curves seven_reality fixed_forty_nine hs

end CyclotomicForms.Section6

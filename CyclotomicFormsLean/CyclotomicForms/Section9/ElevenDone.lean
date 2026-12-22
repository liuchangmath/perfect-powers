import CyclotomicForms.Section9.ElevenTable
import CyclotomicForms.Section9.ResidualBases

/-! Complete the range for the eleventh power at prime index five. -/
namespace CyclotomicForms.Section9

theorem clear_eleven : MidTable.Clear 11 1 2175000 := clear11.join rest11

theorem trivial_five_eleven {x y z : ℤ} {ε : ℕ} (hs : IsSolution 5 x y z ε 11) :
    IsTrivialSolution x y z ε 11 := by
  apply hs.trivial_of_abs_eq
  by_contra hn
  have hu := below_twistCap hs hn (.inr (.inr rfl))
  have hl : 11 ≤ |z| := by simpa using hs.abs_z_lower_bound (by decide) hn
  apply clear_eleven.exclude hs hn hl
  rcases hs.hε with rfl | rfl <;> norm_num [twistCap] at hu ⊢ <;> omega

end CyclotomicForms.Section9

import CyclotomicForms.Section9.Mid13
import CyclotomicForms.Section9.Mid14
import CyclotomicForms.Section9.Mid15
import CyclotomicForms.Section9.MidBounds
import CyclotomicForms.Section9.Through17

/-! The fifth-index classification for all exponents at least thirteen. -/
namespace CyclotomicForms.Section9

theorem trivial_ge13 {x y z : ℤ} {ε n : ℕ} (hs : IsSolution 5 x y z ε n)
    (hl : 13 ≤ n) : IsTrivialSolution x y z ε n := by
  by_cases h17 : 17 ≤ n
  · exact trivial_ge17 hs h17
  apply hs.trivial_of_abs_eq
  by_contra hn
  obtain ⟨_,hz,hu⟩ := quintic_box hs hn (by omega)
  interval_cases n
  · exact clear13.exclude hs hn hz (by norm_num [zCap] at hu ⊢; exact hu)
  · exact clear14.exclude hs hn hz (by norm_num; exact base14 hs hn)
  · exact clear15.exclude hs hn hz (by norm_num; exact base15 hs hn)
  · exact hn (Section5.trivial_four_dvd hs (by decide)).abs_eq

end CyclotomicForms.Section9

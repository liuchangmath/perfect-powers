import CyclotomicForms.Section9.Fast17
import CyclotomicForms.Section9.Fast18
import CyclotomicForms.Section9.Fast19
import CyclotomicForms.Section9.Fast21
import CyclotomicForms.Section9.Fast22
import CyclotomicForms.Section9.TwoFactor
import CyclotomicForms.Section9.AllLarge
import CyclotomicForms.Section5.FourthComplete

/-! The five short-vector tables and their remaining two-factor checks
complete the range from 17 through 22. At 20 use fourth powers. -/
namespace CyclotomicForms.Section9

theorem trivial_ge17 {x y z : ℤ} {ε n : ℕ} (hs : IsSolution 5 x y z ε n)
    (hl : 17 ≤ n) : IsTrivialSolution x y z ε n := by
  by_cases h : 23 ≤ n
  · exact trivial_ge23 hs h
  apply hs.trivial_of_abs_eq
  by_contra hn
  obtain ⟨_,hz,hu⟩ := quintic_box hs hn (by omega)
  obtain ⟨X,Y,hs',_,_,_,hy,_⟩ := hs.normalization hn
  interval_cases n
  · exact troublesome17 hs' hy (short_list17 hs hn hz (by simpa [zCap] using hu))
  · exact troublesome18 hs' hy (short_list18 hs hn hz (by simpa [zCap] using hu))
  · exact troublesome19 hs' hy (short_list19 hs hn hz (by simpa [zCap] using hu))
  · exact hn (Section5.trivial_four_dvd hs (by decide)).abs_eq
  · exact troublesome21 hs' hy (short_list21 hs hn hz (by simpa [zCap] using hu))
  · exact troublesome22 hs' hy (short_list22 hs hn hz (by simpa [zCap] using hu))

end CyclotomicForms.Section9
